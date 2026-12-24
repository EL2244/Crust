import Graupel.Statement.Resharing.Reductions
/-! # Graupel across resharing: from many keys and capsules to IND-CCA security with one capsule -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common
open Common (Layer Nothing odds)
variable {L : Line} (kem : Kem)

/-- IND-CCA: D gets ek, a capsule and its key or a uniform key, and may decapsulate any other capsule. -/
def Kem.cca (D : kem.EK × kem.CT × Key → Prog kem.CT (fun _ => Option Key) Bool) : ℝ :=
  let game (b : Bool) := odds do
    let k ← sample kem.keygen; let y := kem.encaps k.1 (← sample (unif Key)); let u ← sample (unif Key)
    (D (k.1, y.1, if b then y.2 else u)).via fun c => pure (if c = y.1 then none else some (kem.decaps k.2 c))
  game true - game false
/-- An honest capsule fails to decapsulate to its key with chance at most δ. -/
def Kem.Fails (δ : ℝ) : Prop := odds (do
  let k ← sample kem.keygen; let y := kem.encaps k.1 (← sample (unif Key)); pure (decide (kem.decaps k.2 y.1 ≠ y.2))) ≤ δ
/-- The same under each key. This holds for δ = 1. -/
def Kem.FailsEach (δ : ℝ) : Prop := ∀ k ∈ kem.keygen.support,
  odds ((fun u => decide (kem.decaps k.2 (kem.encaps k.1 u).1 ≠ (kem.encaps k.1 u).2)) <$> sample (unif Key)) ≤ δ
/-- Under each key, an honest capsule takes any one value with chance at most γ. -/
def Kem.Spread (γ : ℝ) : Prop :=
  ∀ k ∈ kem.keygen.support, ∀ c, odds ((fun u => decide ((kem.encaps k.1 u).1 = c)) <$> sample (unif Key)) ≤ γ
variable {kem}
/-- The machines in a row, by committee and then by party. -/
def rank (s : Seat L) : ℕ := s.2.val + 128 * s.1.val
/-- The calls that make a capsule for the machine s. -/
def KemCall.toward {CT : Type} (s : Seat L) : KemCall L CT → Bool | .enc d => decide (d = s) | .dec .. => false
/-- The keys that the reduction made, the capsules with their keys, the number of capsules for the machine with the
problem's key, whether the problem's capsule was placed, and whether the reduction gave up. -/
structure Placing (L : Line) (kem : Kem) where
  (keys : L.Place → Party → kem.EK × kem.DK) (made : List ((Seat L × kem.CT) × Key)) (count : ℕ) (placed lost : Bool)
/-- The machine s has the problem's key, and capsule number j for s is the problem's. Capsules for machines before s in the
row, and earlier capsules for s, have uniform keys, and the others their own. A capsule that was made opens to the key
that came with it. The reduction gives up if it must open the problem's capsule before it placed it. -/
def toCca (s : Seat L) (j : ℕ) : Layer (Seat L → kem.EK) (KemCall.Ans (L := L) (CT := kem.CT)) Bool (kem.EK × kem.CT × Key)
    (fun _ : kem.CT => Option Key) Bool where
  σ := (kem.EK × kem.CT × Key) × Placing L kem
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := (fun k => (fun d => if d = s then y.1 else (k d.1 d.2).1, y, ⟨k, [], 0, false, false⟩)) <$>
    each (L.last + 1) fun _ => each 128 fun _ => sample kem.keygen
  host
    | .enc d, (y, t) => if d = s ∧ t.count = j then
        pure (y.2, y, { t with made := t.made ++ [((s, y.2.1), y.2.2)], count := j + 1, placed := true })
      else sample (unif Key) >>= fun u => sample (unif Key) >>= fun w =>
        let e := kem.encaps (if d = s then y.1 else (t.keys d.1 d.2).1) u
        let key := if rank d < rank s ∨ d = s ∧ t.count < j then w else e.2
        pure ((e.1, key), y, { t with made := t.made ++ [((d, e.1), key)], count := if d = s then t.count + 1 else t.count })
    | .dec d c, (y, t) => match t.made.lookup (d, c) with
      | some w => pure (w, y, t)
      | none => if d = s then (fun o => (o.getD 0, y, { t with lost := t.lost || o.isNone })) <$> call (Sum.inl c)
          else pure (kem.decaps (t.keys d.1 d.2).2 c, y, t)
  last b t := pure (b && t.2.placed && !t.2.lost)
/-- The sum that stands for kems, for a caller B with at most n capsules, cap s of them for the machine s, and q
decapsulations. It pays IND-CCA once for each capsule that a machine can get. It pays for failure at the mean rate δ once
for each such capsule, or at the rate δ' of the worst key once for each capsule that is made. -/
def rungs (B : (Seat L → kem.EK) → Prog (KemCall L kem.CT) KemCall.Ans Bool) (cap : Seat L → ℕ) (n q : ℕ) (δ δ' γ : ℝ) : ℝ :=
  ∑ s, ∑ j ∈ range (cap s), (|kem.cca ((toCca s j).run B)| + q * γ) + min (∑ s, cap s * δ) (n * δ') + n ^ 2 * γ
/-- A caller within these counts gains no more against kems. -/
def Ladder : Prop := ∀ (L : Line) (kem : Kem) (δ δ' γ : ℝ) (B : (Seat L → kem.EK) → Prog (KemCall L kem.CT) KemCall.Ans Bool)
  (cap : Seat L → ℕ) (n q : ℕ), kem.Fails δ → kem.FailsEach δ' → kem.Spread γ →
  (∀ x, Law.Calls (· matches .enc _) (B x) n ∧ Law.Calls (· matches .dec ..) (B x) q ∧ ∀ s, Law.Calls (KemCall.toward s) (B x) (cap s)) →
  (kems L kem true).chance B - (kems L kem false).chance B ≤ rungs B cap n q δ δ' γ
end Graupel.Reshare
