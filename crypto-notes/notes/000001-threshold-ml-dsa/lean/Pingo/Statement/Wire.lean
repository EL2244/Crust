import Pingo.Statement.Inner

/-! # Pingo: the outer layer of the reduction

`wire` runs the adversary once. It takes the public steps of the honest signers as the protocol prints them, keeps the tables
of the protocol's oracles, and answers the vault's calls from the inner game. A digest whose input holds a secret is drawn
first, and its input is set when the secret opens. Each call on such an input is passed on as a guess. At the first opening of a
toss, it reads the cheaters' leaves from its tables and sets their strings under the label twist. -/
noncomputable section
namespace Pingo
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α : Type}

/-- The state: the table with the list of its new calls, the desks and the runs that have begun, the record of the coins, the
digests and cells of honest signers, the first openings, and the calls that were made once. -/
structure Book (Γ : Family) where
  table : Tab (Ora.Ans (Γ := Γ)) := fun _ => none
  calls : List (Other Γ) := []
  desk : Party Γ → Desk Γ := fun _ => ⟨fun _ => none, fun _ => none⟩
  begun : Party Γ → ℕ → Prop := fun _ _ => False
  started : Dig → Layout Γ → Party Γ → Prop := fun _ _ _ => False
  passed : Dig → Layout Γ → Party Γ → Option Dig := fun _ _ _ => none
  leaf : Dig → Serial → Serial → Place Γ → Dig := fun _ _ _ _ => 0
  cm : Dig → Serial → Place Γ → Dig := 0
  padded : Dig → Serial → Place Γ → Cells := 0
  /-- An honest signer was ready, or a first opening took place. -/
  late : Dig → Prop := fun _ => False
  /-- The true `tr` of a live name. -/
  live : Dig → Option Dig := fun _ => none
  (listed entered viewed : Dig → Prop := fun _ => False)
  (bound replied opened : Dig → Place Γ → Prop := fun _ _ => False)
  gated : Dig → Place Γ → Place Γ → Prop := fun _ _ _ => False
abbrev Keeping (Γ : Family) := StateT (Book Γ) (Outer Γ)
def inner (x : Inner Γ) : Keeping Γ x.Ans := liftM (call (R := Two _ Inner.Ans) (.inr x) : Outer Γ _)
def draw {β : Type} (p : PMF β) : Keeping Γ β := liftM (sample p : Outer Γ _)
/-- Sets the value of an oracle at `z`. -/
def program (z : Other Γ) (a : z.Ans) : Keeping Γ Unit := modify fun s => { s with table := update s.table (.other z) (some a) }
/-- Passes a call on as a guess. A right guess at the key of a released view gives its lock. -/
def guess : (z : Other Γ) → Keeping Γ (Option z.Ans)
  | .digest (.leaf pid b k i salt _) => do inner (.tryLeaf pid b k i salt); pure none
  | .digest (.commit pid b i sd) | .pad pid b i sd _ => do inner (.trySd pid b i sd); pure none
  | .digest (.turn lst _ _ a) => do inner (.tryTurn lst a); pure none
  | .cover ct j i g => do inner (.tryGate ct j i g); pure none
  | .lock vw i x => inner (.tryKey vw i x)
  | _ => pure none
/-- Passes on again the earlier calls that `P` marks, once their secret exists, and drops them from the list. -/
def again (P : Other Γ → Prop) : Keeping Γ Unit := do
  let l := (← get).calls
  modify fun s => { s with calls := l.filter fun z => !decide (P z) }
  (l.filter fun z => decide (P z)).forM fun z => do let _ ← guess z
/-- The answer to a new call. -/
def fresh : (z : Ora Γ) → Keeping Γ z.Ans
  | .other y => do modify fun s => { s with calls := y :: s.calls }; (← guess y).elim (draw y.law) pure
  | z => draw (Folding.answers (unif Dig) (unif F) Other.law z)
/-- The oracles. -/
def oracle : (z : Ora Γ) → Keeping Γ z.Ans
  | .other (.fips y) => liftM (call (R := Two _ Inner.Ans) (.inl y) : Outer Γ _)
  | z => do ((← get).table z).elim (do
      let a ← fresh z; modify fun s => { s with table := update s.table z (some a) }; pure a) pure
/-- An input that gave the digest `d`. -/
def Book.source (s : Book Γ) (d : Dig) : Option (Point Γ) :=
  if e : ∃ p, s.table (.other (.digest p)) = some d then some e.choose else none
/-- The masked leaf that the table holds under the node `g` at the height `d`, on the way to the position `p` at height 0. -/
def Book.descend (s : Book Γ) (pid : Dig) (b k : Serial) (i : Party Γ) (p : ℕ) : ℕ → Dig → Option (Leaf → ℤ)
  | 0, g => match s.source g with
    | some (.leaf pid' b' k' i' _ v) => if (pid', b', k', i') = (pid, b, k, i) then some v else none
    | _ => none
  | d + 1, g => match s.source g with
    | some (.node pid' b' i' n x y) => if (pid', b', i', n) = (pid, b, i, p / 2 ^ (d + 1)) then
        descend s pid b k i p d (if p / 2 ^ d % 2 = 0 then x else y) else none
    | _ => none

section Acts
variable (C : Finset (Party Γ)) (L : Layout Γ) (j : Place Γ)
def other (z : Other Γ) : Keeping Γ z.Ans := oracle (.other z)
/-- The first opening of a live name, by a signer that holds the pool `x` and the list `m`: `tr` is drawn on the true
coefficients `a`, and each attempt is tossed on what the cheaters fixed. -/
def opening (x : Pool Γ) (m : Place Γ → Roots Γ) (lst : Dig) (a : Fin (Γ.row.f + 1) → F) : Keeping Γ Unit := do
  let z : Other Γ := .digest (.turn lst x.dig x.coins a)
  let tr : Dig ← ((← get).table (.other z)).elim (draw (unif Dig)) pure
  program z tr; modify fun s => { s with live := update s.live x.pid (some tr) }
  (List.finRange _).forM fun b => (List.finRange _).forM fun k => if b < L.blocks ∧ k < L.size then do
    let s ← get
    let ω ← inner (.toss x.pid b k fun p => do
      pure (← (m p).kappa (turnOf p b), ← s.descend x.pid b k (L.S p) (2 ^ L.depth + k) L.depth (← (m p).root b)))
    (List.finRange _).forM fun p => if L.S p ∈ C then program (.twist tr b k (L.S p)) (ω (L.S p)) else pure ()
  else pure ()
/-- Names the content, and binds the signer to it. -/
def enter (pid ct : Dig) (b : Serial) : Keeping Γ Unit := do
  let s ← get
  if ¬ s.entered ct then
    inner (.content ct pid b); again fun | .cover c .. => c = ct | _ => False
  if ¬ s.bound ct j then inner (.bind ct j)
  modify fun s => { s with entered := fun c => s.entered c ∨ c = ct, bound := fun c p => s.bound c p ∨ (c, p) = (ct, j) }
/-- If the opening of place `p` completes a sound content on the true `tr`: for each attempt, the opened sum less the cells of `p`. -/
def closing (pid ct : Dig) (b : Serial) (p : Place Γ) : Keeping Γ (Option Cells) := do
  let s ← get
  let some (.content tr _ _ cm g) := s.source ct | pure none
  let some (.sum pid' b' sum) := s.source g | pure none
  let sd (a : Slot Γ) : Option Sd := match s.source (cm a) with
    | some (.commit pid' b' i sd) => if (pid', b', i) = (pid, b, L.S (Γ.seat p b a)) then some sd else none
    | _ => none
  if s.live pid = some tr ∧ (pid', b') = (pid, b) ∧ (∀ l, L.S l ∉ C → s.bound ct l ∧ (Γ.Active b l → l ≠ p → s.opened ct l)) ∧
      ∀ a, Γ.seat p b a ≠ p → (sd a).isSome then
    (fun l => some fun k => l.getD k 0) <$> (List.finRange L.size).mapM fun k => do
      let k : Serial := k.castLE L.size.2.le
      let v ← (List.finRange _).mapM fun a => if Γ.seat p b a = p then pure (s.padded pid b p k) else
        other (.pad pid b (L.S (Γ.seat p b a)) ((sd a).getD 0) k)
      pure (sum k - v.sum)
  else pure none
/-- Opens the state of place `p` once it has replied and, for a keeper, all honest idle signers have sent their gates. -/
def expose (pid ct : Dig) (b : Serial) (msg : Bytes) (p : Place Γ) : Keeping Γ Unit := do
  let s ← get
  if s.replied ct p ∧ ¬ s.opened ct p ∧ (p ∈ Γ.keepers b → ∀ l, L.S l ∉ C → ¬ Γ.Active b l → s.gated ct l p) then
    let (sd, pad) ← inner (.opens ct p ((← closing C L pid ct b p).map (msg, ·)))
    program (.digest (.commit pid b (L.S p) sd)) (s.cm pid b p)
    (List.finRange _).forM fun k => if k < L.size then program (.pad pid b (L.S p) sd k) (pad k) else pure ()
    modify fun s => { s with opened := fun c l => s.opened c l ∨ (c, l) = (ct, p) }
/-- The folding of an honest prover from level `l` on, with `n` levels to go, the digest `h` and the pair `v`. -/
def folding (ct : Dig) : (n l : ℕ) → Dig → F × F → Keeping Γ (List (F × F) × F)
  | 0, _, _, _ => pure ([], 0)
  | n + 1, l, h, v => do
    let a : Dig × F ← oracle (.level l h v)
    match ← inner (.coin ct j a.2) with
    | .inl v' => (fun r => (v :: r.1, r.2)) <$> folding ct n (l + 1) a.1 v'
    | .inr x => pure ([v], x)
/-- The vault's calls in a step with the message `y` on the stage `z`, where `msg` is the approved message that `y` names. -/
def vault (y : Option (In Γ)) (z : Stage Γ) (msg : Bytes) : (x : Act Γ) → Keeping Γ x.Ans
  | .fresh => draw (unif _)
  | .start pid => do
    if ¬ ∃ M i, (← get).started pid M i then inner (.pool pid L)
    modify fun s => { s with started := fun p M i => s.started p M i ∨ (p, M, i) = (pid, L, L.S j) }
  | .result pid => do ((← get).passed pid L (L.S j)).elim (pure none) fun g => (fun d => some (d, g)) <$> inner (.coins pid)
  | .kappa pid n => inner (.kappa pid n j)
  | .leaf pid b k => do
    inner (.leaf pid b k j); again fun | .digest (.leaf p b' k' i ..) => (p, b', k', i) = (pid, b, k, L.S j) | _ => False
    let g ← draw (unif Dig)
    modify fun s => { s with leaf := fun p b' k' l => if (p, b', k', l) = (pid, b, k, j) then g else s.leaf p b' k' l }; pure g
  | .point lst => match y, z with
    | some (.toss m), .rooted x _ => do
      if ¬ (← get).listed lst then
        inner (.list lst x.pid); again fun | .digest (.turn c ..) => c = lst | _ => False
      modify fun s => { s with listed := fun c => s.listed c ∨ c = lst }
      let (v, a) ← inner (.point lst j)
      if let some a := a then
        if ¬ (← get).late x.pid then opening C L x m lst a
        modify fun s => { s with late := fun p => s.late p ∨ p = x.pid }
      pure v
    | _, _ => pure 0
  | .commit pid b => do
    inner (.commit pid b j)
    again fun | .digest (.commit p b' i _) | .pad p b' i .. => (p, b', i) = (pid, b, L.S j) | _ => False
    let g ← draw (unif Dig)
    modify fun s => { s with cm := fun p b' l => if (p, b', l) = (pid, b, j) then g else s.cm p b' l }; pure g
  | .cells pid b k w => do
    let v ← inner (.cells pid b k j w)
    modify fun s => { s with padded := fun p b' l k' => if (p, b', l, k') = (pid, b, j, k) then v else s.padded p b' l k' }; pure v
  | .gate ct i => match y, z with
    | some (.reveal _ b ..), .ready x .. => do
      enter j x.pid ct b
      if e : i ∉ C ∧ ∃ p, L.S p = i then
        let p := e.2.choose; let (g, u) ← inner (.gate ct j p)
        program (.cover ct (L.S j) i g) u; modify fun s => { s with gated := fun c l l' => s.gated c l l' ∨ (c, l, l') = (ct, j, p) }
        expose C L x.pid ct b msg p; pure g
      else inner (.read {L.S j, i} (.gate ct (L.S j) i))
    | _, _ => pure 0
  | .reply ct b => match z with
    | .ready x .. => do
      enter j x.pid ct b
      let u ← (List.finRange _).mapM fun p => if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p ∧ L.S p ∈ C then do
        other (.cover ct (L.S p) (L.S j) (← inner (.read {L.S p, L.S j} (.gate ct (L.S p) (L.S j))))) else pure 0
      let v ← inner (.reply ct j u.sum)
      modify fun s => { s with replied := fun c l => s.replied c l ∨ (c, l) = (ct, j) }
      expose C L x.pid ct b msg j; pure v
    | _ => pure 0
  | .score pid b k c => inner (.score pid b k j c)
  | .prove n y => do (← inner (.prove n.ct n.k j)).elim (pure none) fun (salt, u, v) => do
    program (.digest (.leaf n.pid n.b n.k n.i salt u)) ((← get).leaf n.pid n.b n.k j)
    let h : Dig × (Fin 37 → F) ← oracle (.first ⟨n, y.sent, u, v⟩)
    let r ← folding j n.ct 9 0 h.1 (← inner (.weights n.ct j h.2))
    pure (some ⟨salt, [], u, v, fun l => r.1.getD l 0, r.2⟩)
  | .answer vw ct b k _ γ x => do
    if ¬ (← get).viewed vw then
      inner (.view vw ⟨ct, k, γ, x⟩)
      again fun | .lock v .. => v = vw | _ => False
    modify fun s => { s with viewed := fun c => s.viewed c ∨ c = vw }
    let r ← if Γ.Active b j then some <$> inner (.respond vw j) else pure none
    let l ← (List.finRange _).mapM fun p => if Keeps p then some <$> inner (.part vw j p) else pure none
    pure (fun p => l.getD p none, r)
end Acts

section Moves
variable (C : Finset (Party Γ)) (p : Public Γ.X)
/-- A step of the honest party `i` in run `n`. -/
def stepping (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) : Keeping Γ (Option (Said Γ)) := do
  let d := (← get).desk i
  let (out, d') ← match d.step p i n x with
    | .inl d' => pure (none, d')
    | .inr (L, j, code) => do
      let z := (d.pool n).elim .ended (·.stage)
      let msg := match x with
        | .inr (.reveal m ..) => (d.approved m).elim [] fun r => format r.2
        | _ => []
      let r ← fun s => code.serve (fun | .inl c => oracle c | .inr a => vault C L j x.getRight? z msg a) s
      if let .ready y .. := r.2 then modify fun s => { s with late := fun q => s.late q ∨ q = y.pid }
      pure (r.1, d.after n L j r.2)
  modify fun s => { s with desk := update s.desk i d', begun := fun l m => s.begun l m ∨ x.isLeft ∧ (l, m) = (i, n) }
  pure out
/-- A call of the resources by the adversary, in its own name or in that of a corrupt party. -/
def resource (who : Option (Party Γ)) : (x : Ask Γ) → Keeping Γ x.Ans
  | .read G c => if ∃ i ∈ who, i ∈ G then inner (.read G c) else pure default
  | .start .. => pure ()
  | .result pid L => do
    let s ← get
    (who.bind (s.passed pid L)).elim (pure none) fun g => (fun d => some (d, g)) <$> inner (.coins pid)
  | .peek pid L => do if ∃ i, (← get).started pid L i then some <$> inner (.coins pid) else pure none
  | .pass pid L i g => modify fun s => if who = none ∧ (∀ j, L.S j ∉ C → s.started pid L (L.S j)) ∧ s.passed pid L i = none then
      { s with passed := fun q M l => if q = pid ∧ M = L ∧ l = i then some g else s.passed q M l } else s
/-- The answer to a move of the adversary. -/
def move : (x : Move (scheme Γ)) → Keeping Γ x.Reply
  | .oracle z => oracle z
  | .step i n x => do
    if i ∉ C ∧ (x.isLeft → ¬ (← get).begun i n) then (fun o => some (o, [])) <$> stepping C p i n x else pure none
  | .corrupt _ => pure none
  | .ideal who x => if ∀ i ∈ who, i ∈ C then some <$> resource C who x else pure none
end Moves

/-- The outer layer around the adversary `A`. It returns the adversary's result and its own last state. -/
def wire (C : Finset (Party Γ)) (h : Handed Γ) (A : Adversary (scheme Γ) α) (o : h.Open) (key : KeyOnly.Public) :
    Outer Γ (α × Book Γ) :=
  let p : Public Γ.X := ⟨key, h.more o⟩
  (A (p, fun i => if i ∈ C then some ⟨p, h.part o i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩ else none)).serve
    (move C p) {}
/-- The forger in the game on attempts. -/
def reduction (C : Finset (Party Γ)) (h : Handed Γ) (some' : 0 < Γ.row.active) (A : Adversary (scheme Γ) (Forgery (types Γ))) :
    (test Γ C h some').Player (Bytes × Sig) :=
  simulated C h some' fun o key => (fun r => (format r.1.msg, r.1.sig)) <$> wire C h A o key
end Pingo
