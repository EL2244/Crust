import RimeCapped.Levers.Statement.Any.Core
import RimeCapped.Levers.Statement.Box
/-! # Any T of N: the joint process, the box and the copy

The simulator rounds once for the sum of the h nonces of a team. The attempt that joins may be *armed*. The late box (Game 9′) draws the summed response on its coset
when this attempt responds, and shows it when the last member responds. The early box draws it first, by the joint process. All holders open and close their slots on
one pool, which starts from a copy of precision g Π. With levers, an armed attempt may respond on another vector than its arm. Then no response is drawn, and its slot closes
unchanged. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Matrix Common Levers.Row
open scoped ENNReal

namespace Row
variable (ρ : Row) (h : ℕ) (e : ℝ) (A : Mat) (t : Vec 6 Fq) (u : Centre)
/-- The row whose variances are those of a sum of h nonces. Its rounding process at the share e / h is the first part of the joint process. -/
def summed : Row := { ρ with V1 := h * ρ.V1, V0 := h * ρ.V0, VA := h * ρ.VA, VB := h * ρ.VB, VW := h * ρ.VW }
/-- At one place, the refinements of n points, one after the other. x is the noise so far less its centre, and the sum still has the variance
(h - e) V_B + n V'. -/
def chain : (n : ℕ) → (Fin n → Fq) → ℝ → PMF (Option (Fin n → ℤ))
  | 0, _, _ => pure (some Fin.elim0)
  | n + 1, g, x => do
    let V' := ρ.VA - ρ.VB; let W := (h - e) * ρ.VB + n * V'
    (← roundTo ρ.dB (V' * W / (W + V')) ρ.NB (g 0) (-x * V' / (W + V'))).elim (pure none) fun r =>
      Option.map (Fin.cons r) <$> chain n (fun i => g i.succ) (x + r)
variable {ρ}
/-- The second part of the joint process, for the indices k of h points and the vector z of the first part. If not all keep, the outcome is that of h ideal
refinements given that some party drops. A program draws this by rejection at a rate of at least 2^-21, and this work is not counted. -/
def joint (k : Fin h → ρ.Index) (z : Pair) (I : ρ.Places) : PMF (Fin h → Option (Vec 6 ℤ)) := do
  let r ← each _ fun p => if p ∈ I.1 then ρ.chain h e h (fun i => point (k i) p) (z.2 p - u.2 p) else pure (some 0)
  (every r).elim (given (each h fun i => idealFiner (k i) I) fun o => ∃ i, o i = none) fun r => pure fun i => some fun p => r p i
end Row

open scoped MatrixOrder in
/-- The vector of a new slot, from a pool V of precision L. -/
def Part.cut {ρ : Row} {n : ℕ} (X : Part ρ n) (L : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ) (V ω : Vec n ℝ) : Vec n ℝ :=
  X.p • L⁻¹ *ᵥ V + CFC.sqrt (X.p • 1 - X.p ^ 2 • L⁻¹) *ᵥ ω
/-- The precision of the pool of g holders, with k open slots and after the responses l, each on a number of nonces. -/
def Part.shared {ρ : Row} {n : ℕ} (X : Part ρ n) (g k : ℕ) (l : List (ℕ × ρ.Places × Challenge)) : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ :=
  (g * X.pool - k * X.p) • 1 - (l.map fun x => (X.υ ^ 2 / x.1) • ((times n x.2.2)ᵀ * diagonal (X.var x.2.1)⁻¹ * times n x.2.2)).sum
/-- What a response z on h nonces takes out of its slot: υ Cᵀ (h Σ(I))⁻¹ (z + c k), where -c k is -c φ plus the known shift. -/
def Part.taken {ρ : Row} {n : ℕ} (X : Part ρ n) (h : ℕ) (I : ρ.Places) (c : Challenge) (φ shift : Vec n ℝ) (z : Vec n ℤ) : Vec n ℝ :=
  X.υ • (times n c)ᵀ *ᵥ fun i => (z i + scale c φ i - shift i) / (h * X.var I i)

namespace Any
variable {G : Sharing}
/-- The number g of holders. -/
def holders (G : Sharing) : ℕ := G.N - G.ρ.T + 1
/-- Where centres come from, as in Statement/Box. A slot has the name of its holder and its number, and answered reads the number h of nonces. -/
structure Source (G : Sharing) where
  (τ : Type) (start : τ) (e : ℝ) (N : ℕ → Place → ℝ) (centre : τ → (ℓ j : Name G) → Challenge → Centre) (opened : Name G → τ → τ)
  (answered : Name G → (h : ℕ) → G.ρ.Places → Challenge → (shift : Centre) → Pair → τ → τ) (closed : Name G → τ → τ)
def own (G : Sharing) (x φ : Centre) : Source G :=
  ⟨Unit, (), 0, G.Ns, fun _ _ _ c => turn G.ρ.υ1 G.ρ.υ2 c x - turn 1 1 c φ, fun _ => id, fun _ _ _ _ _ _ => id, fun _ => id⟩

namespace Box
/-- The vector c', the shift t' of the image, a known shift of the centre, and the other members. -/
structure Arm (G : Sharing) where (c : Challenge) (t : Vec 6 Fq) (shift : Centre) (h : ℕ) (mates : Fin h → Name G)
inductive Call (G : Sharing)
  | books (i : Party G) | slot (i : Party G) | close (i : Party G) (ℓ : ℕ) | draw (i : Party G) (ℓ : ℕ) (arm : Option (Arm G))
  | refine (n : Name G) (I : G.ρ.Places) | respond (n : Name G) (c : Challenge)
abbrev Call.Reply : Call G → Type
  | books _ => Books G.ρ | slot _ | close .. => Unit | draw .. => Option (Option G.ρ.Index) | refine .. => Option (Vec 6 ℤ)
  | respond .. => Option (Option Pair)
abbrev Player (G : Sharing) := Beside (Call.Reply (G := G))
/-- An attempt: its slot and index, the armed attempt that leads it, the outcome of its refinement, and whether it has responded. -/
structure Entry (G : Sharing) where
  (slot : ℕ) (k : G.ρ.Index) (lead : Option (Name G)) (refined : Option (Option (G.ρ.Places × Vec 6 ℤ))) (responded : Bool)
/-- An armed attempt: the vector z and the plan of all refinements, which the early box draws, and the response once it is fixed. -/
structure Armed (G : Sharing) where
  (arm : Arm G) (z : Pair) (plan : Option (G.ρ.Places × (Name G → Option (Vec 6 ℤ)))) (response : Option Pair)
structure State (S : Source G) where
  (books : Party G → Books G.ρ) (entries : Name G → Option (Entry G)) (armed : Name G → Option (Armed G)) (src : S.τ)
variable (early : Bool) (S : Source G) (A : Mat)
/-- All members, the leader first. -/
def Arm.members (x : Arm G) (n : Name G) : Fin (x.h + 1) → Name G := Fin.cons n x.mates
def State.index {S : Source G} (s : State S) (n : Name G) : G.ρ.Index := ((s.entries n).map (·.k)).getD 0
/-- The centre of the armed attempt n on the slot ℓ. -/
def State.centre {S : Source G} (s : State S) (n : Name G) (ℓ : ℕ) (x : Arm G) : Centre := S.centre s.src (n.1, ℓ) n x.c + x.shift
/-- The sum of the refinements of all members, if all kept on the set I. -/
def State.kept {S : Source G} (s : State S) (n : Name G) (x : Arm G) (I : G.ρ.Places) : Option (Vec 6 ℤ) :=
  (every fun i => ((s.entries (x.members n i)).bind (·.refined.join)).bind fun v => if v.1 = I then some v.2 else none).map (∑ i, · i)
def answer : (c : Call G) → State S → PMF (c.Reply × State S)
  | .books i, s => pure (s.books i, s)
  | .slot i, s => pure ((), if i ∉ G.C.1 ∧ (s.books i).MayOpen then
      { s with books := update s.books i ((s.books i).opened 1), src := S.opened (i, (s.books i).next) s.src } else s)
  | .close i ℓ, s => pure ((), if ℓ ∈ (s.books i).slots then
      { s with books := update s.books i ((s.books i).closed {ℓ}), src := S.closed (i, ℓ) s.src } else s)
  | .draw i ℓ arm, s => let n := (i, (s.books i).att)
    if (s.books i).MayDraw ℓ ∧ ∀ x ∈ arm, Peak G.ρ.P x.c ∧ Injective (fun l => (x.members n l).1) ∧ x.h < min G.ρ.T (holders G) ∧
        ∀ l, ∃ u ∈ s.entries (x.mates l), u.lead = none ∧ u.refined = none then
      (fun r : Option (G.ρ.Index × Pair) => (some (r.map (·.1)), { s with
        books := update s.books i ((s.books i).drawn 1)
        entries := fun m => (update s.entries n (r.map fun r => ⟨ℓ, r.1, none, none, false⟩) m).map fun u =>
          if ∃ x ∈ arm, ∃ l, x.members n l = m then { u with lead := some n } else u
        armed := update s.armed n (do pure ⟨← arm, (← r).2, none, none⟩) })) <$>
      (arm.filter fun _ => early).elim ((fun k => some (k, 0)) <$> unif G.ρ.Index) fun x =>
        let t := x.t + ∑ l, point (s.index (x.mates l))
        Option.map (fun z : Pair => (index (Common.image A z - t), z)) <$>
          tries ((G.ρ.summed (x.h + 1)).coarse (S.e / (x.h + 1)) (S.N (x.h + 1)) A t (s.centre n ℓ x)) 4096
    else pure (none, s)
  | .refine n I, s => ((s.entries n).filter (·.refined = none)).elim (pure (none, s)) fun u => do
    let lead := do let m ← u.lead; pure (m, ← s.armed m, ← s.entries m)
    let s ← (lead.filter fun x => early ∧ x.2.1.plan = none).elim (pure s) fun (m, x, v) =>
      (fun o => { s with armed := update s.armed m (some { x with
        plan := some (I, fun n' => ((List.finRange _).find? (x.arm.members m · = n')).bind o) }) }) <$>
      joint (x.arm.h + 1) S.e (s.centre m v.slot x.arm) (fun l => s.index (x.arm.members m l)) x.z I
    let r ← (((u.lead.bind s.armed).bind (·.plan)).filter (·.1 = I)).elim (idealFiner u.k I) fun plan => pure (plan.2 n)
    pure (r, { s with entries := update s.entries n (some { u with refined := some (r.map (I, ·)) }) })
  | .respond n c, s => ((s.entries n).filter fun u => ¬ u.responded ∧ (s.books n.1).MayAnswer u.slot ∧ Peak G.ρ.P c).elim
      (pure (none, s)) fun u => u.refined.join.elim (pure (none, s)) fun (I, _) => do
    let z ← (((s.armed n).filter (·.arm.c = c)).bind fun x => (s.kept n x.arm I).map (x, ·)).elim (pure none) fun (x, r) => (fun z => some (x, z)) <$>
      if early then pure (x.z.1, x.z.2 + r) else onCoset (ρ := G.ρ.summed (x.arm.h + 1)) (S.e / (x.arm.h + 1)) A (s.centre n u.slot x.arm) I
        (x.arm.t + ∑ l, point (s.index (x.arm.members n l)) + modq r)
    let s : State S := { s with
      books := update s.books n.1 ((s.books n.1).answered u.slot I c), entries := update s.entries n (some { u with responded := true })
      armed := z.elim s.armed fun (x, z) => update s.armed n (some { x with response := some z })
      src := z.elim (S.closed (n.1, u.slot) s.src) fun (x, z) => S.answered (n.1, u.slot) (x.arm.h + 1) I c x.arm.shift z s.src }
    pure (some (u.lead.bind fun m => (s.armed m).bind fun x =>
      x.response.filter fun _ => ∀ l, ∃ v ∈ s.entries (x.arm.members m l), v.responded), s)
def run {α : Type} (p : Player G α) : P α := beside (answer early S A) p ⟨fun _ => .empty, fun _ => none, fun _ => none, S.start⟩
end Box

/-! ## One noisy copy -/
abbrev Tape (G : Sharing) := Party G → Levers.Tape G.ρ
def tapes (G : Sharing) : Measure (Tape G) := .pi fun _ => Levers.tapes G.ρ
/-- The row with the budget g Π. -/
def pooled (G : Sharing) : Row := { G.ρ with pool1 := holders G * G.ρ.pool1, pool2 := holders G * G.ρ.pool2 }
/-- The source keeps the pool, the vector of each slot, the number of open slots, and what the responses used. -/
def copy (G : Sharing) (V φ : Centre) (ω : Tape G) : Source G where
  τ := Centre × (Name G → Centre) × ℕ × List (ℕ × G.ρ.Places × Challenge)
  start := (V, 0, 0, [])
  e := G.ρ.η
  N := G.Ns'
  centre s ℓ j c := ((part1 G.ρ).centre c φ.1 (s.2.1 ℓ).1 ((ω j.1).at true j.2).1, (part2 G.ρ).centre c φ.2 (s.2.1 ℓ).2 ((ω j.1).at true j.2).2)
  opened ℓ s :=
    let W := ((part1 G.ρ).cut ((part1 G.ρ).shared (holders G) s.2.2.1 s.2.2.2) s.1.1 ((ω ℓ.1).at false ℓ.2).1,
      (part2 G.ρ).cut ((part2 G.ρ).shared (holders G) s.2.2.1 s.2.2.2) s.1.2 ((ω ℓ.1).at false ℓ.2).2)
    (s.1 - W, update s.2.1 ℓ W, s.2.2.1 + 1, s.2.2.2)
  answered ℓ h I c shift z s := (s.1 + s.2.1 ℓ - ((part1 G.ρ).taken h I c φ.1 shift.1 z.1, (part2 G.ρ).taken h I c φ.2 shift.2 z.2),
    s.2.1, s.2.2.1 - 1, (h, I, c) :: s.2.2.2)
  closed ℓ s := (s.1 + s.2.1 ℓ, s.2.1, s.2.2.1 - 1, s.2.2.2)
end Any
end RimeCapped.Levers
