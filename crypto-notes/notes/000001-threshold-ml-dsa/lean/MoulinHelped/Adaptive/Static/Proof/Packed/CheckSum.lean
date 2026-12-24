-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckSum`.
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckPlan
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckSumDeg
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Affine)

variable {G : Setup} {t : Task G}
theorem sum_fields (hok : Ok t) (hsz : Sized t) (σ : Kp) {A B : ℕ → Kp} (hA : Pw (2 * deg t) A) (hB : Pw (2 * t.f) B) :
    ∑ i ∈ t.parties, (mu t i σ * A (G.point i) + (weightIn t.dealers.toFinset i).1 • B (G.point i)) =
      ∑ s ∈ range t.slots, σ ^ (s + 1) * A (slotAt s) + B 0 := by
  have hinj : Set.InjOn G.point t.parties := (point_injOn hok.setup t.committee).mono (old_subset hok.task)
  have h128 (a : Party G) (_ : a ∈ t.parties) : G.point a ≤ 128 := (point_le hok.setup a).2
  have hDo : t.dealers.toFinset ⊆ t.parties := dealers_subset t
  have hD : #t.dealers.toFinset = 2 * t.f + 1 := by
    have h := dealers_card hok.setup hok.task
    rw [h.1, h.2, if_pos (Task.new_packed hok.packed)]
  have hold := hsz.sizes.2.2.2.1
  rw [sum_add_distrib]
  congr 1
  · simp only [mu, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← Pw.interp hinj h128 (by omega) hA (slotAt s), mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, ← mul_smul_comm]
  · rw [← Pw.interp (hinj.mono (coe_subset.2 hDo)) (fun a ha => h128 a (hDo ha)) (by omega) hB 0]
    refine (sum_subset hDo fun i _ hi => ?_).symm.trans (sum_congr rfl fun i hi => ?_)
    · rw [weightIn, if_neg hi, Prod.fst_zero, zero_smul]
    · rw [weightIn, if_pos hi]

theorem mask4_congr {v v' : Dealt} (hv : v' true = v true) : mask4 t v' = mask4 t v := funext fun _ => ch_congr hv _

theorem added : Added := by
  intro G t hok hsz y x V hy hx e
  have hk0 : t.slots ≠ 0 := hok.packed
  have hk : t.slots - 1 ≤ deg t := by unfold deg; omega
  have hlift (b : Bool) : Deg (deg t) fun e => ofP (x e b) :=
    (hx.1 b).mono (by cases b with | false => exact le_rfl | true => exact (show t.f ≤ t.f + t.slots - 1 by omega))
  choose cc hcc using hlift
  have hxe (e : ℕ) : x e = onCurve (deg t) cc e := funext fun b => funext fun n => by
    show x e b n = (curve (deg t) (cc b) e n).1
    rw [← hcc b e]; rfl
  obtain ⟨ck, hck⟩ := hx.1 true
  let c' : Bool → ℕ → Vals := fun b => if b then ck else 0
  have hxk (e : ℕ) : (onCurve t.f c' e) true = x e true := funext fun n => by
    show (curve t.f ck e n).1 = x e true n
    rw [show curve t.f ck e = ofP (x e true) from (hck e).symm]; rfl
  have h0 : x 0 true = V true := funext hx.2.1
  have hs (s : ℕ) (hs : s ∈ range t.slots) : atSlot t V s false = x (slotAt s) false :=
    funext fun n => (hx.2.2 s (mem_range.1 hs) n).symm
  constructor
  · have hA := masked₁_pw y (deg t) cc hk e
    have hB := Pw.masked_aff (plan t).second (c₁'_affine t y) (fun m => ch_affine t true (32 + 8 * m)) e t.f c'
    have e1 := sum_fields (A := fun z => (plan t).second.masked (c₁ t y (x z) z) 0 e)
      (B := fun z => (plan t).second.masked (c₁' t y (x z)) (mask2 t (x z)) e) hok hsz y.σ
      (hA.of_eq fun z => by rw [← hxe z])
      (hB.of_eq fun z => by rw [c₁'_kept hy (hxk z)]; congr 1; funext m; exact ch_congr (hxk z) _)
    refine e1.trans ?_
    rw [sum2, c₁'_kept hy h0, mask2_congr h0]
    exact congrArg (· + _) (sum_congr rfl fun s hs' => by rw [c₁_plain hy (hs s hs')])
  · have hA := masked₃_pw y (deg t) cc hk e
    have hB := Pw.masked_aff (plan t).fourth (c₃'_affine t y) (fun m => ch_affine t true (16 * (plan t).k1 + 32 + 8 * m)) e t.f c'
    have e1 := sum_fields (A := fun z => (plan t).fourth.masked (c₃ t y (x z) z) 0 e)
      (B := fun z => (plan t).fourth.masked (c₃' t y (x z)) (mask4 t (x z)) e) hok hsz y.σ
      (hA.of_eq fun z => by rw [← hxe z])
      (hB.of_eq fun z => by rw [c₃'_kept hy (hxk z)]; congr 1; funext m; exact ch_congr (hxk z) _)
    refine e1.trans ?_
    rw [sum4, c₃'_kept hy h0, mask4_congr h0]
    exact congrArg (· + _) (sum_congr rfl fun s hs' => by rw [c₃_plain hy (hs s hs')])
end MoulinHelped.Adaptive.Packed.Check
