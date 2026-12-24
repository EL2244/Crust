import RobustTables.Statement.Batches.Program
import RobustTables.Statement.Claims
import MoulinTables.Statement.Engine.Translator

/-! # Robust Frazil on the engine: the honest holders around batches with tallies, locks and openings

Batches run by `RobustTools/Statement/Batches`. A member forms its Commits and its root in the act of its lock, on the points of its own run. All later steps are the code
of `Parties` on the points and values that a party got when it was ready. `Parties` computes a point from the value and the named points of a set. At a member of the set this is
its named point, whatever the value. So the same code, with `{j}` for `C⁺` and the points of `j` as named points, reads no value and no key of another owner.

**What stays ideal.** A dealer makes the key. The run for `u` is ideal: `e_u` is formed from the points of the honest preparers that are ready, once these are `f + 1`, and all that
pass hold one set `K`. The mask `r`, the noise keys and the term keys lie outside the streams of a batch. The hidden piece of `r` and these keys are drawn, and the adversary names
the other pieces and the points of `C⁺`. Accounts show nothing beyond their constants, and have no move. Signatures and pair keys are those of `Parties`.

**More for the adversary.** `e_u` shows, and a party may pass, once `f + 1` honest preparers are ready. The file proofs/frazil-robust.md, *the text* from here
on, needs `2f + 1 - |C|` senders for the first and all preparers for
the second. An opening shows all sources, also those that no place reads. A run goes on after a restart before the lock. A preparer on no panel sends a root over no leaf. The
masked values of key generation show.

**Departures.** The adversary names all known streams once, before the first salt, but for the pieces `υ_U`. These are uniform, and it reads them by name and
set of `T` or more preparers, after it has named the rest and the key stands.
An item is named by the name of its batch, its preparers and its index, where the text takes the last digest. The adversary says when a party takes the result of a batch. A
restart drops no salt and no run of the engine. A dead batch shows what `RobustTools/Statement/Batches` lists, and its disputes have no move. The mask `r`, the keys and `υ_U` are drawn
for each name and set of preparers, where the text reads the name alone, which differs only at a collision of names. The points of `C⁺` on `r` and on the keys are named with the
streams. Holders refuse Commit past a cap of `N` attempts in all (`p.N` is the number of holders). The count of joined attempts at each holder, and the step from it to `N`, are not modelled. -/
noncomputable section
namespace RobustTables.Batch
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds)
open RobustTools (Extra)
open Firm
variable {p : Profile}

/-- The data of `Firm` beside the rings, with the names of batches and of items. -/
structure Yard (F : Frame p) where
  (Λ : Type) [field : Field Λ] [fin : Fintype Λ] (emb : Fq →+* Λ)
  (batch : Item → Name) (items : Name → List Item) (crew : Name → Finset p.Party) (digits : ℕ)
  (lot : F.Dg → Finset p.Party → Name) (name : F.Dg → Finset p.Party → F.Index → Name)
attribute [instance] Yard.field Yard.fin
variable {F : Frame p} (Y : Yard F)
@[reducible] def Yard.firm : Firm p := { R := F.R, F := Y.Λ, emb := Y.emb, batch := Y.batch, items := Y.items, crew := Y.crew, digits := Y.digits }
/-- The item has the index `a` under the name `rid` and the preparers `S`. -/
def Yard.At (rid : F.Dg) (S : Finset p.Party) (a : F.Index) (y : Item) : Prop :=
  y = .attempt (Y.name rid S a) ∨ y = .kit (Y.name rid S a) ∨ y = .coin (Y.name rid S a)
/-- Names are distinct, and a name with enough preparers gives a batch of these preparers with three items for each index. -/
structure Yard.Ok : Prop where
  names : ∀ rid S a rid' S' a', Y.name rid S a = Y.name rid' S' a' → rid = rid' ∧ S = S' ∧ a = a'
  lots : ∀ rid S, p.T ≤ #S → Y.crew (Y.lot rid S) = S ∧ ∀ y, y ∈ Y.items (Y.lot rid S) ↔ ∃ a, Y.At rid S a y
variable {Y} {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- The items that a request makes. -/
def Request.Makes (o : Request F) (Y : Yard F) (rid : F.Dg) (y : Item) : Prop := ∃ a : F.Index, Y.At rid o.crew a y ∧
  a.val < match y with | .attempt _ => o.nonces | .kit _ => o.kits | .coin _ => o.coins
/-- The attempts of a request for which `j` has a leaf. -/
def Request.leaves (o : Request F) (Y : Yard F) (rid : F.Dg) (j : p.Party) : List Name :=
  (((List.finRange F.most).filter fun a => decide (a.val < o.nonces)).map (Y.name rid o.crew)).filter fun a => decide (j ∈ members a)

/-! ## Own points -/
/-- The points and values of a party for an item at the index `a`, from its result. The points of `û` come with the run for `u`. -/
def owned (out : (F.setting C C').Result) (a : F.Index) : Item → Named F.R :=
  let pt (k : Sort' p) (o : F.Made k) : (F.kind k).P := ((out.held k o).map (·.point)).getD 0
  let own (k : Sort' p) (o : F.Made k) : (F.kind k).P := ((out.held k o).bind (·.value)).getD 0
  fun
  | .attempt _ => {
      slot := F.nonceSlot a, x₁ := fun i _ => F.down₁ (pt (.ring 16) (a, .inl i)), x₂ := fun i _ => F.down₂ (pt (.ring 15) (a, .inr i))
      μ₀ := fun _ i => pt .zero (a, i), μ := fun _ i => ∑ s, pt (.lane s) (a, i) }
  | .kit _ => {
      slot := F.kitSlot a, mask := fun _ => pt .wide (a, none), bit := fun b _ => F.embE (pt .bit (a, b))
      seed := fun l => ((own .key (a, l, false), own .key (a, l, true)), fun _ => (pt .key (a, l, false), pt .key (a, l, true)))
      guard := fun l => (own .guard (a, l, false), fun _ => (pt .guard (a, l, false), pt .guard (a, l, true))) }
  | .coin _ => {
      toss := fun _ => (pt .toss (a, .inl false), pt .toss (a, .inl true))
      gate := fun l => (own .toss (a, .inr (l, 0)), fun _ => (pt .toss (a, .inr (l, 0)), pt .toss (a, .inr (l, 1)), pt .toss (a, .inr (l, 2)))) }
/-- What a party holds: for the key (`none`) and for each item. -/
abbrev Mine (F : Frame p) := Option Item → Named F.R
def learn (Y : Yard F) (m : Mine F) (rid : F.Dg) (S : Finset p.Party) (out : (F.setting C C').Result) : Mine F
  | none => m none
  | some y => if h : ∃ a, Y.At rid S a y then owned out h.choose y else m (some y)
/-- The known pieces of each mask `r`, and the points of `C⁺` of noise keys and term keys. -/
abbrev Beside (Y : Yard F) := (Name → Sets p.Party p.f → Fin 256 → Short) × (Name → p.Party → Y.firm.Keys)
/-- The point of `j` of `û`, from the pieces of `r` and from `e_u`. -/
def lifted (r : Sets p.Party p.f → Fin 256 → Short) (e : Fin 256 → Short) (c : Fin 256) (j : p.Party) : F.R.L :=
  F.R.ptsL.point 0 (fun U => F.R.up (up (r U c))) j + F.R.up (up (e c))

/-! ## Moves -/
variable (E : Extra (F.setting C C'))
/-- The replies of the coordinator in a batch, and the acts on a dead one. -/
inductive Post
  | root (ρ : F.Dg) | list (l : p.Party → E.tallies.Entry × E.Salt) | reply (e : F.Str) | ready (pre : p.Party → E.Seed) | «open» | pads (r : ℕ) | entry
variable {E} in
def Post.ask (j : p.Party) (n : ℕ) : Post E → E.Ask
  | root ρ => .root j n ρ | list l => .list j n l | reply e => .reply j n e | ready pre => .ready j n pre | «open» => .open j n | pads r => .pads j n r
  | entry => .entry j n
variable (Y) in
/-- The moves of the adversary beside `H`: the hashes of batches, the key with the points of `C⁺`, the known streams, the pieces `υ_U`, a salt, a start, a reply in a run, the taking
of a result, a look at `e_u`, and the moves of `Parties`. A run is named by its party and the number of its salt. -/
inductive Turn
  | hash (z : (F.setting C C').Hash ⊕ E.Hash) | key (named : Option Public → Named F.R)
  | fix (known : (F.setting C C').Table) (marks : E.Marks) (beside : Beside Y) | read (rid : F.Dg) (S : Finset p.Party)
  | draw (j : p.Party) | start (j : p.Party) (s : Bytes) | post (j : p.Party) (n : ℕ) (z : Post E) | collect (j : p.Party) (n : ℕ)
  | cover (a : Name) | move (x : Y.firm.Move)
variable {E} in
/-- A lock comes with the root. -/
abbrev Turn.Reply : Turn Y E → Type
  | hash z => Extra.Call.Ans E (.inl z) | key _ => Option Public | fix .. => Unit | read .. => Option F.Rounds | draw _ | start .. => E.Answer
  | post .. => E.Answer × Option Dig | collect .. => Prop | cover _ => Option (Fin 256 → Short) | move x => Option x.Reply
variable (Y) in
abbrev Player := Prog (Bytes ⊕ Turn Y E) (Two (fun _ => Out) Turn.Reply)
/-- The moves of `Parties` that stay. `name`, `spoil`, `shown`, `lock`, `ready` and the calls that make items give way to the batch. `judge` tells a corrupt prover what it can compute and
clears an honest one (`PairsShut`), and `probe` is no step of proofs/frazil-robust.md. -/
def Stays {X : Firm p} : X.Move → Prop
  | .name .. | .spoil _ | .shown _ | .lock .. | .ready .. | .judge .. | .late (.probe ..) | .late (.judge ..) => False
  | .late (.call x _) => Frame.Late x
  | _ => True
/-- The party whose points a move reads. -/
def actor {X : Firm p} : X.Step → Option p.Party
  | .call (.list j _) _ | .call (.step j ..) _ | .show j .. | .dispute j .. | .lanes j .. | .places j .. => some j | _ => none
variable (Y) in
/-- The memory: the records of `Parties` (their named points are not used), the table of `H₊`, what the adversary has named, the runs, what each party holds, the honest
parties that have taken the result of a batch, the run in which a party has locked, and, where leaves are set late, the leaves and the values set over the oracle. -/
structure Home where
  front : Y.firm.Front := {}
  held : Y.firm.Held := { desk := { book := { made := Set.univ } } }
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
  fixed : Option (Beside Y) := none
  salts : p.Party → ℕ := 0
  runs : p.Party → ℕ → Option (F.Dg × Request F) := fun _ _ => none
  mine : p.Party → Mine F := fun _ _ => {}
  has : p.Party → Set Item := fun _ => ∅
  takers : Name → Finset p.Party := fun _ => ∅
  under : p.Party → Name → ℕ := 0
  leaf : p.Party → Name → Dig := 0
  set : (z : Y.firm.Early) → Option z.Val := fun _ => none
/-- How honest code reaches the batches. `peek` gives the points of a run before it is ready. -/
structure Ports (Q : Type) (A : Q → Type) where
  ask : (c : E.Call) → Prog Q A (Extra.Call.Ans E c)
  peek : p.Party → ℕ → Prog Q A (Option (F.setting C C').Result)
variable (Y) in
/-- The oracles of `Parties` with `H`, and the hidden pieces of the masks `r`. -/
abbrev Inner := (((Bytes ⊕ Table F.R) ⊕ Y.firm.After) ⊕ Y.firm.Ahead) ⊕ Name
abbrev Inner.Val : Inner Y → Type := Two (Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val) fun _ => Fin 256 → Short
def Inner.law (ν : Shares → PMF Pair) : (z : Inner Y) → PMF z.Val
  | .inl (.inl (.inl (.inl _))) => unif Out | .inl (.inl (.inl (.inr z))) => z.law | .inl (.inl (.inr z)) => z.law | .inl (.inr z) => z.law ν | .inr _ => unif _
variable (Y) in
abbrev Code (Q : Type) (A : Q → Type) := Prog (Q ⊕ Inner Y) (Two A Inner.Val)

section Turns
variable {E} {Q : Type} {A : Q → Type} {α : Type} (X : Rules F C C') (N : ℕ) (late : Bool) (W : Ports E Q A) (key : Key)
/-- Code of `Parties`. -/
def party (x : Y.firm.Whole α) : Code Y Q A α := x.via fun z => own (V := Inner.Val) (.inl z)
def hashed (z : Bytes) : Code Y Q A Out := own (V := Inner.Val) (.inl (.inl (.inl (.inl z))))
/-- The values of (A1) of a member, from its own points and its keys. -/
def claims (m : Mine F) (a : Name) (j : p.Party) : Y.firm.Whole Y.firm.Claimed := (claimed {j} (m (some (.attempt a))) a 0 0 · j) <$> keysOf a
/-- Salt and Commit for each of the listed attempts. -/
def forming (m : Mine F) (j : p.Party) (l : List Name) : Y.firm.Whole (List (Name × Salt × Sent)) := l.mapM fun a => do
  let c ← remake early key.1.2 a j (← claims m a j); pure (a, ← sample (unif Salt), c)
def Home.forms (s : Home Y) (j : p.Party) (rows : List (Name × Salt × Sent)) : Home Y :=
  { s with front := { s.front with formed := update s.front.formed j (rows.foldl (fun g x => update g x.1 x.2) (s.front.formed j)) } }
/-- If leaves are set late, a leaf is set when its message leaves. -/
def Home.opens (s : Home Y) (j : p.Party) (a : Name) : Home Y := if late then
  { s with set := update s.set (.leaf a j (s.front.formed j a).1 (s.front.formed j a).2) (some (s.leaf j a)) } else s
/-- The root, in the act of the lock. If `late` holds, the leaves are uniform, and no point is read. -/
def rooted (s : Home Y) (j : p.Party) (n : ℕ) (rid : F.Dg) (o : Request F) : Code Y Q A (Dig × Home Y) := do
  let b := Y.lot rid o.crew; let l := o.leaves Y rid j
  let (leaves, s) : List Dig × Home Y ← if late then
      (fun d : List (Name × Dig) => (d.map (·.2), { s with leaf := update s.leaf j (d.foldl (fun g x => update g x.1 x.2) (s.leaf j)) })) <$>
        l.mapM fun a => (a, ·) <$> sample (unif Dig)
    else do
      let out ← lift (W.peek j n)
      let rows ← party (forming key (out.elim (s.mine j) (learn Y (s.mine j) rid o.crew)) j l)
      (·, s.forms j rows) <$> party (rows.mapM fun x => early (.leaf x.1 j x.2.1 x.2.2))
  let r : Dig ← party (early (.root b j leaves))
  pure (r, { s with front := s.front.move j b .locked, under := update s.under j (update (s.under j) b n) })
/-- The honest preparers that are ready hold the attempt, and they are `f + 1` or more. -/
def Home.Covers (s : Home Y) (a : Name) : Prop := let R := s.takers (Y.batch (.attempt a)); p.f < #R ∧ ∀ l ∈ R, .attempt a ∈ s.has l
/-- The pieces of `r` and the value `e_u`, from the points of these preparers. -/
def covered (s : Home Y) (a : Name) : Code Y Q A ((Sets p.Party p.f → Fin 256 → Short) × (Fin 256 → Short)) := do
  let R := s.takers (Y.batch (.attempt a)); let m (l : p.Party) := s.mine l (some (.attempt a))
  let x : Pair := (fun i => (F.R.pr₁ (∑ l ∈ R, F.R.pts₁.weight (F.R.slot₁ (m l).slot) R l * (m l).x₁ i l)).val,
    fun i => (F.R.pr₂ (∑ l ∈ R, F.R.pts₂.weight (F.R.slot₂ (m l).slot) R l * (m l).x₂ i l)).val)
  let h : Fin 256 → Short ← own (V := Inner.Val) (.inr a)
  let r := update ((s.fixed.getD 0).1 a) C' h
  pure (r, (fun c => (product x key.2 c : Short)) - ∑ U, r U)
/-- A move after the message, on the points of the party that acts. -/
def stepped (x : Y.firm.Step) (s : Home Y) : Code Y Q A (x.Reply × Home Y) :=
  let named : Option Item → Option (Named F.R) := fun y => (actor x).map (s.mine · y)
  (fun r => (r.1, { s with held := { r.2.1 with desk := { r.2.1.desk with named := fun _ => none } }, shifts := r.2.2.shifts })) <$>
    party (lift (step C (actor x).toFinset N (key.1, 0) x ({ s.held with desk := { s.held.desk with named := named } }, { shifts := s.shifts })))
/-- The points of `j` of the keys `k` of an attempt. -/
def Home.keyPoints (s : Home Y) (a : Name) (k : Y.firm.Keys) (j : p.Party) : Y.firm.Keys := Firm.keyPoints C'.1 ((s.fixed.getD 0).2 a) a k j
/-- The moves of `Parties` that stay. -/
def moved : (x : Y.firm.Move) → Home Y → Code Y Q A (Option x.Reply × Home Y)
  | .ask z, s => (fun y => (some y, s)) <$> (s.set z).elim (party (early z)) pure
  | .keys a, s => (fun k => (some fun o => if o.Known C then k o else 0, s)) <$> party (keysOf a)
  | .pass j b K, s => let G := s.front.note ∅ (.pass j b K)
    if s.front.stage j b = .ready ∧ G.stage j b = .passed ∧ p.f < #(s.takers b) ∧ ∀ a ∈ K, .attempt a ∈ s.has j then do
      let m ← ((Y.firm.attempts b).filter fun a => decide (.attempt a ∈ s.has j)).foldlM (fun (m : Mine F) a => do
        let r ← covered (C' := C') key s a
        pure (update m (some (.attempt a)) { m (some (.attempt a)) with second := fun c _ => lifted r.1 r.2 c j })) (s.mine j)
      pure (some (), { s with front := G, mine := update s.mine j m })
    else pure (some (), s)
  | .hold j y, s => if s.front.MayHold j y ∧ y ∈ s.has j then (fun r => (some (), r.2)) <$> stepped (C := C) N key (.call (.hold j y) fun _ => {}) s
    else pure (some (), s)
  | .commit j a, s => let D := s.held.desk; let B := D.book
    pure (if s.front.MayHold j (.attempt a) ∧ D.Waits j a ∧ (a ∈ B.committed ∨ B.tries < N) then
      let B := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      let s := { s with held := { s.held with desk := { D with book := B, committed := insert (j, a) D.committed } } }
      if j ∈ members a then (some (some (some (s.front.formed j a))), s.opens late j a) else (some (some none), s)
    else (some none, s))
  | .audit j a, s => if s.front.Audits j a ∧ j ∈ members a then
      (fun c => (some (some ((s.front.formed j a).1, c)), s.opens late j a)) <$> party (claims (s.mine j) a j) else pure (some none, s)
  | .sums j a t, s => if s.front.Audits j a ∧ (j, a) ∉ s.front.summed then do
      let k ← party (keysOf a); let w : Y.firm.Blend ← party (early (.blend a ((s.front.chosen (Y.batch (.attempt a))).getD ∅) t))
      pure (some (some (sums {j} (s.mine j (some (.attempt a))) (fun _ => s.keyPoints (C' := C') a k j) a 0 0 0 w j)),
        { s with front := { s.front with summed := insert (j, a) s.front.summed } })
    else pure (some none, s)
  | .single j a, s => if s.front.Audits j a then (fun k => (some (some (s.keyPoints (C' := C') a k j)), s)) <$> party (keysOf a) else pure (some none, s)
  | .dismiss j b, s => pure (some (), { s with front := s.front.note ∅ (.dismiss j b) })
  | .late x, s => (fun r => (some r.1, { r.2 with front := s.front.note ∅ (.late x) })) <$> stepped (C := C) N key x s
  | _, s => pure (none, s)
/-- One move under a key, with the pieces `υ` under all names. At most `N` attempts are committed. -/
def turn (υ : F.Dg → Finset p.Party → F.Rounds) : (x : Turn Y E) → Home Y → Code Y Q A (x.Reply × Home Y)
  | .hash z, s => (·, s) <$> lift (W.ask (.inl z))
  | .key named, s => let D := s.held.desk
    pure (if D.book.keyed then (D.book.key, s) else
      let k := if KeyTest key.2 then some key.pub else none
      (k, { s with
        held := { s.held with desk := { D with book := { D.book with key := k, keyed := True } } }
        mine := fun j => update (s.mine j) none {
          s₁ := fun t _ l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) ((named k).s₁ t · l) j
          gram := fun i _ => F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) ((named k).gram i) j } }))
  | .fix k marks beside, s => if s.fixed.isSome then pure ((), s) else (fun _ => ((), { s with fixed := some beside })) <$>
      lift (W.ask (.inr (.fix (fun P => { k with src := fun rid => withRounds (k.src rid) (υ rid P.preparers) }) marks)))
  | .read rid S, s => pure (if s.fixed.isSome ∧ s.held.desk.book.key ≠ none ∧ p.T ≤ #S then some (υ rid S) else none, s)
  | .draw j, s => if s.held.desk.book.key = none then pure (.refused, s) else
      (fun g : E.Answer => (g, match g with | .salt (some _) => { s with salts := update s.salts j (s.salts j + 1) } | _ => s)) <$> lift (W.ask (.inr (.draw j)))
  | .start j t, s => if s.fixed.isSome ∧ s.held.desk.book.key ≠ none then (fun g : E.Answer => (g, match g, X.request t with
      | .started rid _, some o => { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (rid, o))) }
      | _, _ => s)) <$> lift (W.ask (.inr (.start j (.inr t) ()))) else pure (.refused, s)
  | .post j n z, s => do
    let g : E.Answer ← lift (W.ask (.inr (z.ask j n)))
    match g, s.runs j n with
    | .locked y, some (rid, o) =>
      if s.front.stage j (Y.lot rid o.crew) = .fresh then (fun r => ((.locked y, some r.1), r.2)) <$> rooted late W key s j n rid o
      else pure ((.locked y, none), s)
    | g, _ => pure ((g, none), s)
  | .collect j n, s => (s.runs j n).elim (pure (False, s)) fun (rid, o) => let b := Y.lot rid o.crew
    if s.front.stage j b = .locked ∧ s.under j b = n then do
      let g : E.Answer ← lift (W.ask (.inr (.result j n)))
      match g with
      | .result (some out) => do
        let m := learn Y (s.mine j) rid o.crew out
        let s ← if late then s.forms j <$> party (forming key m j (o.leaves Y rid j)) else pure s
        pure (True, { s with
          front := s.front.move j b .ready, mine := update s.mine j m, has := update s.has j (s.has j ∪ {y | o.Makes Y rid y})
          takers := update s.takers b (insert j (s.takers b)) })
      | _ => pure (False, s)
    else pure (False, s)
  | .cover a, s => if s.Covers a then (fun r => (some r.2, s)) <$> covered (C' := C') key s a else pure (none, s)
  | .move x, s => if Stays x then moved (C := C) (C' := C') N late key x s else pure (none, s)
end Turns

/-! ## The games -/
/-- The parties of `RobustTools.Extra.real`, where honest code may also read the points of a run. -/
def withPeeks {G : SeedEngine.Setting} [G.Chosen] (E : Extra G) (X : G.Profile) {α : Type}
    (P : Prog (E.Call ⊕ G.H × ℕ) (Two (Extra.Call.Ans E) fun _ => Option G.Result) α) : PMF α :=
  let hash (z : G.Hash) := call (R := Two (Setting.Hash.Ans G) fun _ : E.Hash => G.Dg) (.inl z)
  (unif (G.Table × E.Marks)).bind fun t => (E.beside G.oracle).law <| Prod.fst <$> P.serve (σ := E.Mem × E.Held) (fun
    | .inl c, s => Extra.front X hash (fun z => call (R := Two (Setting.Hash.Ans G) fun _ => G.Dg) (.inr z)) (Extra.parties X hash) False c s
    | .inr (j, n), s => pure ((s.2.runs j n).map fun L => L.result (s.2.table L.req.prog) j, s))
    (.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩)
section Games
variable {E} {Q : Type} {A : Q → Type} (X : Rules F C C') (N : ℕ) (ν : Shares → PMF Pair)
/-- The game, as a program that calls the batches alone. -/
def play (late : Bool) (W : Ports E Q A) (P : KeyShown → Player Y E (Bytes × Sig)) : Prog Q A Prop := aside (Inner.law ν) do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let (y, s) ← (P w).serve (σ := Home Y) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn X N late W key υ x s) {}
  (forged key s.held.desk.book y).via hashed
/-- The chance of a forgery with batches, roots, Commit, audits and all steps after the message on messages. -/
def onMessages (P : KeyShown → Player Y E (Bytes × Sig)) : ℝ :=
  (withPeeks E X.profile (play X N ν false ⟨fun c => lift (call c), fun j n => own (V := fun _ => Option (F.setting C C').Result) (j, n)⟩ P) True).toReal
/-- The game in which leaves are set late. It reads no point before a party is ready. -/
def lately (P : KeyShown → Player Y E (Bytes × Sig)) : Prog E.Call (Extra.Call.Ans E) Prop := play X N ν true ⟨call, fun _ _ => pure none⟩ P
end Games

end RobustTables.Batch
