import Sylvanite.Spec.Tokens.Desk
/-!
The ideal token client. It keeps its settings, a `Mem` and its open objects. **Each step of an object shows one bit** (`bit`): of `Mem`, or
whether another object of the client wrote the record. A start shows the side of a boundary on which the clock is, and a token its
cell and the key of its period. The simulator writes tokens and plays refills. It gets settings, cell, object and start, not the name.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind
open Visits (heads Head)

/-- The step under way: in a visit, in forgetting, and in a refill, in their order. -/
inductive Phase
  | idle | look | take | bar | read | clear
  | marks | list | peek | hold | unbar | mark | key | fetch | keep | count | raise | post | shelf | barred | add | tally | refund | release
  deriving DecidableEq

/-- The marks of cells tried, the lease, the bar after forgetting, and a shelf of the wallet. -/
inductive Rec | marks | lease | bar | wallet
  deriving DecidableEq

/-- An object. `used`: a visit has looked for a token, or another operation has started. `began` is the clock without its
lead. `fresh` has the records that nobody has written since the object read them. -/
structure Job where
  owner : ℕ
  op : U8
  site : Cl.V
  used : Bool := false
  phase : Phase := .idle
  (began shelf : ℕ := 0)
  cell : Fin 16 := 0
  fresh : Rec → Bool := fun _ => false

structure Ideal (Λ : Keys.Lists) where
  clients : ℕ → Option (accept.Config × Mem) := fun _ => none
  jobs : ℕ → Option Job := fun _ => none
  now : ℕ × Λ.H
  issued : Issued := fun _ => none
  newest : Option Bytes := none

variable {Λ : Keys.Lists} (F : Feed Λ) (l : Limits) (D P : ℕ) (k : Kind)

/-- Time passes from `t` to `t'`. -/
def Mem.later (m : Mem) (t t' : ℕ) : Mem :=
  let m := { m with lease := .ofNat _ (m.lease.val - (t' - t)) }
  if era P t' = era P t then m else
  { m with tried := fun _ => false, purse := fun b i => if b = false ∧ era P t' = era P t + 1 then m.purse true i else 0 }

/-- Whether the purse `b` lies on the shelf of the object. -/
def Job.on (j : Job) (t : ℕ) (b : Bool) : Prop := (era P t + b.toNat) % 3 = j.shelf
instance (j : Job) (t b) : Decidable (j.on P t b) := inferInstanceAs (Decidable (_ = _))

/-- **The bit that a step shows.** -/
def bit (m : Mem) (j : Job) (t jitter : ℕ) : Bool :=
  match j.phase with
  | .look => ∃ b, j.on P t b ∧ m.purse b j.cell ≠ 0
  | .take | .clear | .add => j.fresh .wallet
  | .marks => m.tried j.cell
  | .peek => jitter < m.lease
  | .hold => j.fresh .lease
  | .mark => j.fresh .marks
  | .key => m.kept
  | .barred => !j.fresh .bar
  | _ => false

def Phase.reads : Phase → Option Rec
  | .look | .read | .shelf => some .wallet | .marks => some .marks | .peek => some .lease | .unbar => some .bar | _ => none
def Phase.writes : Phase → Option Rec
  | .take | .clear | .add => some .wallet | .mark => some .marks | .hold | .release => some .lease | .bar => some .bar | _ => none
/-- A write that needs the record to be as read. -/
def Phase.swaps : Phase → Bool | .take | .clear | .add | .hold | .mark => true | _ => false
/-- Whether the bit lets the operation go on. -/
def Phase.wants : Phase → Bool → Bool | .marks, b | .peek, b | .barred, b => !b | .look, b => b | p, b => b || !p.swaps

/-- What a write does. `batch` is the number of tokens in a refill. -/
def Mem.write (m : Mem) (j : Job) (t batch : ℕ) : Mem :=
  match j.phase with
  | .take => { m with purse := fun b i => if j.on P t b ∧ i = j.cell then .ofNat _ ((m.purse b i).val - 1) else m.purse b i }
  | .clear => { m with purse := fun b i => if j.on P t b then 0 else m.purse b i }
  | .add => { m with purse := fun b i => if b ∧ i = j.cell then .ofNat _ batch else m.purse b i }
  | .mark => { m with tried := Function.update m.tried j.cell true }
  | .keep => { m with kept := true }
  | .hold => { m with lease := .ofNat _ (j.began + 3901 - t) }
  | .release => { m with lease := 0 }
  | _ => m

/-- A refill goes forward. It skips nothing up to its mark or before it adds tokens, and gets there only if all went well. -/
def Phase.Next (p p' : Phase) (good : Prop) : Prop :=
  p' = .idle ∨ p.ctorIdx < p'.ctorIdx ∧ (p' = .release → Phase.hold.ctorIdx < p.ctorIdx) ∧
    (p.ctorIdx ≤ Phase.mark.ctorIdx ∧ p' ≠ .release ∨ p' = .barred ∨ p' = .add → good ∧ p'.ctorIdx = p.ctorIdx + 1)

/-- A list read in period `m` selects the key at its start, and the key lasts through the next period. -/
def Selects (h : Λ.H) (m : ℕ) (ref : Bytes) : Prop := ∃ d n e, ∃ a : U64, Λ.Read h d n ∧ n / P = m ∧ a.val = m * P ∧
  Keys.picks d (typ k) a = .ok (some e) ∧ (m + 2) * P ≤ e.not_after.val ∧ ref = vV e.key

open Classical in
/-- One key for the tokens of the next period. A new key is stored by nobody. -/
noncomputable def Ideal.issue (s : Ideal Λ) (ref : Bytes) : Ideal Λ :=
  let m := era P s.now.1
  if Selects P k s.now.2 m ref ∧ s.issued (m + 1) = none then
    { s with issued := Function.update s.issued (m + 1) ref, newest := ref
             clients := fun n => (s.clients n).map fun c => (c.1, { c.2 with kept := c.2.kept ∧ s.newest = ref }) }
  else s

/-- The step of object `h` takes effect on the records, unless the store fails before. -/
noncomputable def Ideal.effect (s : Ideal Λ) (h : ℕ) (j : Job) (c : accept.Config × Mem) (fault : Option Bool) (b : Bool) (p' : Phase) : Ideal Λ :=
  let wrote := fault ≠ some false ∧ (j.phase.swaps → b)
  let stale (x : Job) : Job := { x with fresh := fun r => x.fresh r ∧
    ¬ (wrote ∧ x.owner = j.owner ∧ j.phase.writes = some r ∧ (r = .wallet → x.shelf = j.shelf)) }
  { s with
    clients := Function.update s.clients j.owner (some (c.1,
      if wrote then c.2.write P j s.now.1 (k.outputs * (cfgV (completed c.1)).count) else c.2))
    jobs := Function.update (fun x => (s.jobs x).map stale) h
      (some { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r }) }

/-- The start at the reading `n` of the clock; `u` is `n` without the lead. Only the shelf and the test whether a refill is due
depend on `n`. -/
noncomputable def Job.start (j : Job) (c : accept.Config) (field : Str) (u n : ℕ) : Out × Job :=
  let x := ((bv field).headD 0).toNat
  let j' := { j with used := true, began := u, fresh := fun _ => false }
  if j.op = 0#u8 then
    match Client.choose (cfgV (completed c)) (L.readOffers (bv field)) (vV j.site) with
    | .error e => (.fail e, { j with phase := .idle })
    | .ok i => if j.used then (.fail .empty, { j with phase := .idle })
        else (.read 2, { j' with phase := .look, shelf := n / P % 3, cell := .ofNat _ i })
  else if j.used then (.count 0, j) else
  if j.op = 3#u8 then (if field.length = 1 ∧ x < 3 then (.put 5, { j' with phase := .bar, shelf := x }) else (.count 0, j))
  else if ¬ (3600 ≤ n % P ∧ n % P < P - 7200) then (.count 0, j) else
  if field.length = 1 ∧ x < c.cells.length then (.read 0, { j' with phase := .marks, shelf := (n / P + 1) % 3, cell := .ofNat _ x })
  else (.fail .malformed, j')

variable {Q : Type} {R : Q → Type}

/-- `admits` says whether settings are valid. `refill` gets the object's number, the settings, cell, phase and start, the
reply, the bit and the time. It returns the next step and phase, and after a list the key. -/
structure Simulation (M : Model Q R) (G : Type) (RG : G → Type) where
  σ : Type
  init : σ
  admits : accept.Config → σ → Bool × σ
  header : Head → Bytes → σ → M.Adv G RG (Bytes × σ)
  refill : ℕ → accept.Config → Fin 16 × Phase × ℕ → Reply → Bool → ℕ → σ → M.Adv G RG (Out × Phase × Option Bytes × σ)

open Classical in
noncomputable def ideal {M : Model Q R} {G RG} (Y : Simulation M G RG) :
    ∀ q : Query Λ, Ideal Λ × Y.σ → M.Adv G RG (q.Ans × Ideal Λ × Y.σ)
  | .setup n c lead, (s, σ) => pure <| if s.clients n = none ∧ lead.val ≤ D then
      let y := Y.admits c σ
      (y.1, if y.1 then { s with clients := Function.update s.clients n (some (c, { lead })) } else s, y.2) else (false, s, σ)
  | .make n h op site, (s, σ) => pure <| if s.jobs h = none ∧ (s.clients n).isSome ∧ op ∈ [0#u8, 1#u8, 3#u8] then
      (true, { s with jobs := Function.update s.jobs h (some { owner := n, op, site }) }, σ) else (false, s, σ)
  | .start h field jit, (s, σ) => pure <| match (s.jobs h).bind fun j => (s.clients j.owner).map (j, ·) with
    | some (j, c) => if jit ≤ 300 ∧ Within l D s.now.1 ∧ (j.phase = .idle ∨ j.op = 0#u8) then
        let y := j.start P c.1 field (s.now.1 + jit) (s.now.1 + c.2.lead + jit)
        (some y.1, { s with jobs := Function.update s.jobs h (some y.2) }, σ) else (none, s, σ)
    | none => (none, s, σ)
  | .go h x, (s, σ) => match (s.jobs h).bind fun j => (s.clients j.owner).map (j, ·) with
    | some (j, c) =>
      let t := s.now.1
      let b := bit P c.2 j t x.jitter
      let good := (x.fault = none ∨ j.phase = .list) ∧ j.phase.wants b
      let then' (p : Phase) := s.effect P k h j c x.fault b p
      let local' (o : Out) (p : Phase) (e : Client.Err) : M.Adv G RG (Option Out × Ideal Λ × Y.σ) :=
        pure (if good then (some o, then' p, σ) else (some (.fail e), then' .idle, σ))
      if j.phase = .idle ∨ 300 < x.jitter ∨ j.phase = .list ∧ ¬ F.Admits s.now x then pure (none, s, σ) else
      if j.began + (if j.op = 1#u8 then 3600 else 300) < t + x.jitter then
        pure (some (.fail .store), { s with jobs := Function.update s.jobs h (some { j with phase := .idle }) }, σ) else
      match j.phase with
      | .look => local' (.swap 2) .take (if x.fault = none then .empty else .store)
      | .take => if good then (fun o => (some (.header o.1), then' .idle, o.2)) <$>
            Y.header ((heads c.1).getD j.cell ([], [])) ((s.issued (era P t + if j.on P t false then 0 else 1)).getD []) σ
          else pure (some (.fail .store), then' .idle, σ)
      | .bar => local' (.read 2) .read .store
      | .read => local' (.swap 2) .clear .store
      | .clear => local' (.count 0) .idle .store
      | p => (fun (o, p', key, σ) =>
          let s' := then' (if p.Next p' (good ∧ (p = .mark → (s.issued (era P t + 1)).isSome)) then p' else .idle)
          (some o, if p = .list then key.elim s' (s'.issue P k) else s', σ)) <$> Y.refill h c.1 (j.cell, p, j.began) x b t σ
    | none => pure (none, s, σ)
  | .ask x, (s, σ) => let p := F.pass x s.now
    pure ((p, s.issued), { s with now := p, clients := fun n => (s.clients n).map fun c => (c.1, c.2.later P s.now.1 p.1) }, σ)
  | .look n, (s, σ) => pure (s.clients n, s, σ)

noncomputable def Simulation.play {M : Model Q R} {G RG α} (Y : Simulation M G RG) (A : M.Adv (Query Λ) Query.Ans α) :
    M.Adv G RG α := Prod.fst <$> wrap (ideal F l D P k Y) A ({ now := (0, Λ.init) }, Y.init)

end Sylvanite.Tok.Desk
