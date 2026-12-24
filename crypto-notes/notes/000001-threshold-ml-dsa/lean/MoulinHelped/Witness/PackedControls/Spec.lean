import MoulinHelped.Proof.Packed.Plan
/-! # Controls on the packed batch

Two openings under one cover leak their difference. A cover of low degree leaks more than the slots. A misplaced tie
changes the hidden value. A fixed slot challenge lets errors cancel. Without the echo before the challenges, and
without the test that a party is a signer, steps go on that the model stops. No control runs the whole game. -/
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation
open Classical Finset Function Polynomial Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} (t : Task G) (i : Party G)

/-- The number of the cover of opening j. If once is cleared, two neighbouring openings share one cover. -/
def coverOfF (once : Bool) (r : Broadcast G) (n j : ℕ) : ℕ := coverOf t r n (if once then j else j - j % 2)
/-- A copy of the covered openings, with these covers. -/
def showingF (once : Bool) (r : Broadcast G) (n : ℕ) (l : List SlotRelation) (o : PartyState G) : Vals := ofP fun j =>
  l[j]?.elim 0 fun x => onPoints (eval t i o) (x.pairs, x.l) - covers t i o (coverOfF t once r n j)
/-- Relation j of the list l, on the points that the party holds. -/
def claimAt (l : List SlotRelation) (o : PartyState G) (j : ℕ) : Fp := l[j]?.elim 0 fun x => onPoints (eval t i o) (x.pairs, x.l)
/-- Control: if two openings share a cover, the difference of their messages shows the difference of the two relations at
each point, the slots among them. -/
def Twice : Prop := (∀ (G : Setup) (t : Task G) i r n l o, showingF t i true r n l o = covered t i r n l o) ∧
  (∀ (G : Setup) (t : Task G) i r n (l : List SlotRelation) (o : PartyState G) j, j % 2 = 0 → j + 1 < l.length →
    (showingF t i false r n l o j).1 - (showingF t i false r n l o (j + 1)).1 = claimAt t i l o j - claimAt t i l o (j + 1)) ∧
  ∀ (G : Setup) (t : Task G) r n (l : List SlotRelation) (o : Party G → PartyState G) j (c : ℕ → Twin), G.Ok → t.Ok → j % 2 = 0 →
    j + 1 < l.length → (∀ i ∈ t.parties, ((claimAt t i l (o i) j - claimAt t i l (o i) (j + 1), 0) : Twin) = curve (#t.parties - 1) c (G.point i)) →
    ∀ e, through G.point t.parties (fun i => (((showingF t i false r n l (o i) j).1 - (showingF t i false r n l (o i) (j + 1)).1, 0) : Twin)) e =
      curve (#t.parties - 1) c e

/-- Control: a cover of full degree hides all of a relation but its slots, and a cover of degree at most d tells apart two
relations whose difference has a higher degree. -/
def LowCover : Prop :=
  (∀ (m : ℕ) (q q' Z : Fp[X]) (S : Finset Fp), q.natDegree < m → q'.natDegree < m → Z.natDegree < m →
    (∀ x ∈ S, q.eval x = q'.eval x) → ∃ Z' : Fp[X], Z'.natDegree < m ∧ (∀ x ∈ S, Z'.eval x = Z.eval x) ∧ q' - Z' = q - Z) ∧
  (∀ (d : ℕ) (q q' Z Z' : Fp[X]) (S : Finset Fp), d < (q' - q).natDegree → (q' - q).natDegree < #S →
    Z.natDegree ≤ d → Z'.natDegree ≤ d → ∃ x ∈ S, (q' - Z').eval x ≠ (q - Z).eval x) ∧
  ∃ a a' : Fp[X], a.natDegree ≤ 2 ∧ a'.natDegree ≤ 2 ∧ (a ^ 2).eval (slotAt 0 : Fp) = (a' ^ 2).eval (slotAt 0 : Fp) ∧
    (a ^ 2).eval (slotAt 1 : Fp) = (a' ^ 2).eval (slotAt 1 : Fp) ∧ a.eval 1 = a'.eval 1 ∧ (a' ^ 2 - a ^ 2).natDegree = 4

/-- Output r of dealing g, for the dealers' values v j g at 0. -/
def outAt (v : Party G → ℕ → Fp) (g r : ℕ) : Fp := ∑ j ∈ t.parties, (G.point j : Fp) ^ r * v j g
/-- The sum of the dealers' tied values at slot s of place n, read in the right kept dealing if line is set, and else in
the next one. -/
def tiesAt (line : Bool) (v : Party G → ℕ → Fp) (n s : ℕ) : Fp :=
  outAt t (fun j g => v j (t.slots * g + s + if line then 0 else 1)) (n / width t) (n % width t)
/-- Control: read in the right dealing the tied values sum to the kept total, and one dealing further they can differ from
it. -/
def LoseTie : Prop :=
  (∀ (G : Setup) (t : Task G) i o g s, mixing t ≤ g → g < mixing t + tied t →
    tie t i o g s = (poly t i o true 0 (t.slots * (g - mixing t) + s)).1) ∧
  (∀ (G : Setup) (t : Task G) v n s, 0 < width t → tiesAt t true v n s = outAt t v (tieAt t n s / width t) (tieAt t n s % width t)) ∧
  ∀ (G : Setup) (t : Task G) n s, G.Ok → t.Ok → 0 < width t → ∃ v,
    tiesAt t false v n s ≠ outAt t v (tieAt t n s / width t) (tieAt t n s % width t)

/-- Control: if the coin that weighs the slots were fixed at 1, a false relation would pass at each value of the other
coin. -/
def OneSigma : Prop := Each fun _ t => Sized t → ∃ (l : List SlotRelation) (V : Dealt), ¬ Met t V l [] ∧
  ∀ y : Course, y.l = l → y.l' = [] → Lists t y ∧ (∀ r, gap1 t { y with r₀ := (r, y.r₀.2), σ := 1 } V = 0) ∧
    gap1 t { y with r₀ := (1, y.r₀.2), σ := 2 } V ≠ 0

/-- A copy of the rounds of openings, where round 11 carries its echo only if echoed is set. -/
def showsF {β : Type} (echoed : Bool) (r₃ : Broadcast G) : Program Affine β → ℕ → List SlotRelation → Vals →
    PreCommit G ((ℕ → Option β) × List SlotRelation × Vals)
  | .step cl k, n, seen, u => if n < 11 then
      let less (x : ℕ → Affine) := leading t r₃ n ++ cl.zipIdx.map fun y => ⟨y.1.pairs, y.1.v - x y.2, 0⟩
      .send { body := fun o => { (if n = 4 then t.plan.audit t i o r₃ else {}) with
           covered := covered t i r₃ n (less fun j => plainValue t (start t n + j)) o
           sum := if n = 7 then o.padded t i 7 (256 * t.attempts) fun j => (crossRelations t r₃)[j]?.elim 0 (onPoints (eval t i o)) else 0 } }
        fun r _ => showsF echoed r₃ (k ((List.range cl.length).map fun j => (0, out t n j))) (n + 1) (seen ++ less (out t n))
          (if n = 7 then r.sum else u)
    else .send { echo := if echoed then echo t i else ∅, body := fun o => { covered := covered t i r₃ n (cl.map fun x => ⟨x.pairs, x.v, 0⟩) o } } fun r _ =>
      let got (s j : ℕ) : Fp × Affine := let y := (r.word (t.slots * j + s)).1
        (y, (if j < 2 * attemptGroups t then 0 else cell true (tieAt t (tiedOf t r₃ n j) s)) + y • 1)
      let ends (s : ℕ) := match k ((List.range cl.length).map (got s)) with | .done x => some x | _ => none
      if ∀ s < t.slots, (ends s).isSome then .done (ends, seen ++ cl.zipIdx.map fun y => ⟨y.1.pairs, y.1.v, fun s => (got s y.2).2⟩, u) else .fail
  | _, _, _, _ => .fail
/-- The echo on which parties commit, and then the test that the party is a signer only if keep is set. -/
def lastF (keep : Bool) (κ : PrepResult G) : PreCommit G (PrepResult G) := do
  let _ ← exchange { echo := echo t i, step := .commit }
  if keep then require (i ∈ t.holders)
  pure κ
/-- A copy of the packed engine with these two flags. -/
def engineF (echoed keep : Bool) : PreCommit G (PrepResult G) := do
  let _ ← exchange { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } }
  let (r, _) ← exchange { echo := echo t i, body := fun o =>
    { covered := covered t i {} 3 ((List.range (roots t)).map fun n => ⟨[(plainValue t n, plainValue t n)], 0, 0⟩) o, toCoordinator := t.plan.roundingMessage t i o } }
  require (#r.audited = t.audits ∧ r.audited ⊆ range t.candidates)
  let (ends, l, u) ← showsF t i echoed r (program t) 4 ((List.range (roots t)).flatMap fun n => let β := given t false 3 n
    [⟨[(plainValue t n - β, plainValue t n + β)], 0, 0⟩, ⟨[(given t false 3 (roots t + n), β)], -1, 0⟩]) 0
  check t i l ((crossRelations t r).zipIdx.map fun y => (y.1, (u y.2).1))
  let coin (τ : ℕ) := if τ < t.attempts then (ends (τ % t.slots)).bind (· (τ / t.slots)) else none
  lastF t i keep ⟨fun τ => (coin τ).map fun _ => 0, fun i o x n => match x with
    | .keyMask => (eval t i o (below 2816 (keptValue t) n), 0)
    | .nonce τ => if (coin τ).isSome ∧ n < 2816 then (eval t i o (nonceCoeffs t r τ n), (points t i o true (2816 * candidateOf t r τ + n)).2) else 0
    | .cross τ => if (coin τ).isSome ∧ n < 256 then (eval t i o (keptValue t (2816 + 256 * τ + n)) + (u (256 * τ + n)).1, 0) else 0
    | .noise τ => (eval t i o ((coin τ).getD 0 n), 0)
    | .macKeys => cut t.macCount (skip ((count t true).1 - 8 - t.macCount.1, 2816 * t.candidates) (points t i o true)) n | _ => 0⟩
/-- Control: without the echo of round 11 a run goes on whatever the tags say, and with it the run complains if an honest
party has tagged nothing on its transcript. -/
def HeldEcho : Prop := (∀ (G : Setup) (t : Task G) i, engineF t i true true = engine t i) ∧
  (∀ (G : Setup) (t : Task G) i (echoed : Bool) (r₃ : Broadcast G) (cl : List (Relation Affine)) (k : List (Fp × Affine) → Program Affine Coins)
    (n : ℕ) seen u, 11 ≤ n → ∃ m k', showsF t i echoed r₃ (.step cl k) n seen u = .send m k' ∧
      m.echo = (if echoed then echo t i else ∅) ∧ m.lists = false ∧ m.spread = false) ∧
  (∀ (G : Setup) (a : PrepRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G),
    a.wait = some k → (∃ s b, a.log.head? = some (s, b) ∧ s.echo = ∅ ∧ s.lists = false ∧ s.spread = false) →
    a.take tags apart r p = some (.inr (k r r.list))) ∧
  ∀ (G : Setup) (a : PrepRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G) (j : Party G),
    a.wait = some k → (∃ s b, a.log.head? = some (s, b) ∧ s.echo = a.transcript.task.parties ∧ s.lists = false) →
    j ∈ a.transcript.task.parties \ G.corrupt → j ≠ a.party → (∀ τ ∈ tags, τ.1 = j → τ.2.1 ≠ a.transcript) → ∃ j', a.take tags apart r p = some (.inl (.complaint j'))
def LeaverPass : Prop := ∀ (G : Setup) (t : Task G) i (κ : PrepResult G), i ∉ t.holders →
  lastF t i true κ = .send { echo := echo t i, step := .commit } (fun _ _ => .fail) ∧
  lastF t i false κ = .send { echo := echo t i, step := .commit } (fun _ _ => .done κ)

/-- All controls on the packed batch. -/
def Controls : Prop := Twice ∧ LowCover ∧ LoseTie ∧ OneSigma ∧ HeldEcho ∧ LeaverPass
end MoulinHelped.Packed.Ablation
