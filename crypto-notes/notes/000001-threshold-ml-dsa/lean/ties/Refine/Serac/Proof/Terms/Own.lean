import Refine.Serac.Statement.Terms.Second
import Refine.Serac.Proof.Terms.Stages
/-! # The model's terms on own points, for any rings -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg slotE slotOf bar)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.Second
open Common (Bytes Vec scale)
open Refine.Mldsa (read)
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire (Table Setting Last Tested Label Rings)
open _root_.MoulinCores.Run (ownSend ownTerm)
variable {π : Model} {R : Rings π} {j : π.Party}

theorem scale_left {Λ : Type} [CommRing Λ] {n : ℕ} (c : MoulinCores.Chal) (L : Λ) (v : Vec n Λ) (i : Fin (n * 256)) :
    scale c (fun l => L * v l) i = L * scale c v i := by
  simp only [scale, Common.ringMul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
/-- Residues lie in the slot a, and cell bits in the slot b. -/
structure Lies (h : R.Holds) (a b : R.Slot) : Prop where
  (point : ∀ i, (h.point i).1 = a) (s₁ : ∀ i, (h.s₁ i).1 = a) (s₂ : ∀ i, (h.s₂ i).1 = a) (product : ∀ i, (h.product i).1 = a)
  (gamma : ∀ i, (h.gamma i).1 = a) (mask : h.mask.1 = a) (cells : ∀ i, (h.cells i).1 = b)
variable {h : R.Holds} {a b : R.Slot} (o : R.Values) (g : ∀ t, R.Slot → R.Λ t) (c : MoulinCores.Chal)
theorem low_zip (hs : Lies h a b) (i : Place) : (h.zip o fun t k z => g t k.1 * z).low c i = g .low a * o.low c i := by
  simp only [Rings.Outputs.low, Rings.Outputs.zip, hs.point, hs.s₂, Pi.sub_apply, Pi.mul_apply, scale_left, Pi.ofNat_apply]
  ring
theorem masked_zip (hs : Lies h a b) : (h.zip o fun t k z => g t k.1 * z).masked c = g .mask a * o.masked c := by
  simp only [Rings.Outputs.masked, Rings.Outputs.zip, hs.product, hs.gamma, hs.mask, mul_add, mul_sum]
  congr 2
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring
theorem passes_zip (hs : Lies h a b) (D : MoulinCores.Fp) : (h.zip o fun t k z => g t k.1 * z).passes D = g .pass b * o.passes D := by
  simp only [Rings.Outputs.passes, Rings.Outputs.zip, hs.cells, mul_sum]

/-- The weight of j at a slot. -/
def wt (R : Rings π) (j : π.Party) (O : Finset π.Party) (t : Tested) (a : R.Slot) : R.Λ t := (R.pts t).weight (R.slot t a) O j
variable (C' : Finset π.Party) (σ : Setting R) (x : R.Values) (y : Vec 5 Fq) (sχ : R.Secrets × R.Weights) (α : Name) (v : View)
  (O : Finset π.Party)
theorem term_stage (hs : Lies σ.holds a b) (s : ℕ) : ownTerm C' σ x y sχ j (.stage α s v) O =
    (fun i => R.prLow (wt R j O .low a * x.low v.chal i), R.prMask (wt R j O .mask a * x.masked v.chal)) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · exact congrArg R.prLow (low_zip x (wt R j O) v.chal hs i)
  · exact congrArg R.prMask (masked_zip x (wt R j O) v.chal hs)
/-- The weighted points of a key and of a blind. -/
def keyAt (t : Tested) (n : Fin (π.f + 1)) : R.Λ t := wt R j (π.signers σ.crew) t (σ.marks t n).2.1.1 *
  R.pointOf C' j t (σ.marks t n).2.1 (R.keys C' σ.crew sχ.1 σ.marks n t)
def blindAt (n : Fin (π.f + 1)) (t : Tested) (a : R.Slot) : R.Λ t :=
  wt R j (π.signers σ.crew) t a * R.pointOf C' j t (a, (σ.marks t n).2.2 a) (sχ.1 t n).2
theorem term_release (t : Tested) (n : Fin (π.f + 1)) : (ownTerm C' σ x y sχ j (.release α v) O).1 t n = keyAt (j := j) C' σ sχ t n +
    R.wires sχ.2 σ.lead v (σ.holds.zip x fun u k z => blindAt (j := j) C' σ sχ n u k.1 * z)
      (σ.holds.zip 1 fun u k _ => blindAt (j := j) C' σ sχ n u k.1) t := rfl
theorem term_top (n : Fin (π.f + 1)) : (ownTerm C' σ x y sχ j (.release α v) O).1 .top n = keyAt (j := j) C' σ sχ .top n +
    ∑ e, R.weighTop sχ.2 e * (blindAt (j := j) C' σ sχ n .top (σ.holds.top e).1 * (x.top e - R.upTop (R.digitsOf σ.lead v.top e))) := by
  rw [term_release]
  simp only [Rings.wires, Rings.Outputs.zip, add_right_inj]
  exact sum_congr rfl fun _ _ => by ring
theorem term_low (hs : Lies σ.holds a b) (n : Fin (π.f + 1)) : (ownTerm C' σ x y sχ j (.release α v) O).1 .low n =
    keyAt (j := j) C' σ sχ .low n + blindAt (j := j) C' σ sχ n .low a * ∑ i, R.weighLow sχ.2 i * (x.low v.chal i - R.upLow (v.low i)) := by
  rw [term_release, mul_sum]
  simp only [Rings.wires, low_zip x (blindAt (j := j) C' σ sχ n) v.chal hs, add_right_inj]
  simp only [Rings.Outputs.zip, hs.point]
  exact sum_congr rfl fun _ _ => by ring
theorem term_mask (hs : Lies σ.holds a b) (n : Fin (π.f + 1)) : (ownTerm C' σ x y sχ j (.release α v) O).1 .mask n =
    keyAt (j := j) C' σ sχ .mask n + blindAt (j := j) C' σ sχ n .mask a * (x.masked v.chal - R.upMask v.mask) := by
  rw [term_release]
  simp only [Rings.wires, masked_zip x (blindAt (j := j) C' σ sχ n) v.chal hs, add_right_inj]
  simp only [Rings.Outputs.zip, hs.mask]
  ring
theorem term_pass (hs : Lies σ.holds a b) (n : Fin (π.f + 1)) : (ownTerm C' σ x y sχ j (.release α v) O).1 .pass n =
    keyAt (j := j) C' σ sχ .pass n + blindAt (j := j) C' σ sχ n .pass b * (1 - x.passes v.mask) := by
  rw [term_release]
  simp only [Rings.wires, passes_zip x (blindAt (j := j) C' σ sχ n) hs v.mask, add_right_inj]
  simp only [Rings.Outputs.zip, hs.cells]
  ring
theorem term_response (hs : Lies σ.holds a b) : (ownTerm C' σ x y sχ j (.release α v) O).2 =
    y + fun i => R.prLow (scale v.chal (fun l => wt R j O .low a * x.s₁ l) i) := by
  refine congrArg (y + ·) (funext fun i => congrArg (fun z => R.prLow (scale v.chal z i)) (funext fun l => ?_))
  change wt R j O .low (σ.holds.s₁ l).1 * _ = _
  rw [hs.s₁]

theorem signed_fst {A B : Type} [AddCommGroup A] [AddCommGroup B] (j l : π.Party) (z : A × B) : (signed j l z).1 = signed j l z.1 := by
  unfold signed; split_ifs <;> rfl
theorem signed_snd {A B : Type} [AddCommGroup A] [AddCommGroup B] (j l : π.Party) (z : A × B) : (signed j l z).2 = signed j l z.2 := by
  unfold signed; split_ifs <;> rfl
theorem signed_apply {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)] (j l : π.Party) (z : ∀ i, A i) (i : ι) :
    signed j l z i = signed j l (z i) := by
  unfold signed; split_ifs <;> rfl

/-- The slots of the code are of this form. -/
theorem lies_of {sh : key.Share} {M : Tools sh.group.profile π} {n : ℕ} {f : Fin n → Place → F} {h : (rings M f).Holds} {κ : items.Kit}
    (hs : InSlots sh M f h κ) : Lies h (0 : Fin _) (h.cells 0).1 :=
  ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2, fun i => Fin.ext ((hs.2.1 i).trans (hs.2.1 0).symm)⟩

end Refine.Serac.Terms.Proof
