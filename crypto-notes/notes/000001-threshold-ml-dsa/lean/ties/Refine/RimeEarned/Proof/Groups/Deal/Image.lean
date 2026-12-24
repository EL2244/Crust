import Refine.RimeEarned.Proof.Groups.Class
import Refine.RimeEarned.Proof.Groups.Deal.Grid
import Refine.RimeEarned.Proof.Group
/-! # The image of a vector -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Deal Signed
theorem image_spec {c} (h : IsClass c ρ) (rho) (s : Slice SignedPoly) {y} (hs : Holds 15 s.val y) (hy : Within 3840 (2 ^ 22) y) :
    groups.deal.image c rho s ⦃ (Gives (fun r t => Words 8 r.val t ∧ ∀ p < 2048, t p < q) · (image ρ (bytes rho.val) y)) ⦄ := by
  have n := h.three.nums
  have ls : s.val.length = 15 := hs.1
  have hm := matrix_spec c.row.set rho
  rw [h.row.set] at hm
  unfold groups.deal.image image
  refine spec_bind hm fun r hr => try_then hr (fun _ => residual_err _) fun a A _ hr => ?_
  have pl : ρ.P.l = 7 := n.2.1
  have pk : ρ.P.k = 8 := n.2.2.1
  simp only [bind_tc_ok, wipe.Wiped.new, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (class_l h) fun l hl => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v lv => ?_
  have lv : v.val.length = 15 := by simpa [ls] using lv
  step as ⟨i2, h2⟩
  have h2 : i2.val = 8 := by simpa [ls, hl] using h2
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun t lt => ?_
  have first : groups.deal.image_loop0 ⟨0#usize, s.len⟩ s v ⦃ w => w.val.length = 15 ∧
      ∀ r < 15, Red w.val[r]! ∧ rq w.val[r]! = toRq (.ofFn fun i => y (256 * r + i)) ⦄ := by
    unfold groups.deal.image_loop0
    refine spec_mono (fill_list (·.val) _ (fun r (u : Poly) => Red u ∧ rq u = toRq (.ofFn fun i => y (256 * r + i))) _ _ v (by simp)
      (by simp [ls, lv]) ?_ ?_) fun w ⟨a1, a2, _⟩ => ⟨a1.trans lv, fun r hr => a2 r (by simp) (by simpa [ls] using hr)⟩
    · intro r it it' x _ hr en lx _ _
      have hr : r.val < 15 := by simpa [ls] using hr
      unfold groups.deal.image_loop0.body
      simp only [en, bind_tc_ok]
      refine spec_bind (slice_index s r (by omega)) fun u hu => ?_
      have eu : si u = .ofFn fun i => y (256 * r.val + i) := Mldsa.si_ext fun j hj => by rw [hu, hs.at hr hj, Vector.getElem_ofFn]
      refine spec_bind (Mldsa.lifted_spec u ?_) fun w hw => spec_bind (vec_write x r (by omega)) fun ⟨_, back⟩ ⟨_, hback⟩ =>
        (spec_ok _).2 ⟨_, w, eu ▸ hw, hback w, rfl⟩
      rw [eu, Mldsa.norm1_lt _ (by decide)]
      intro j
      have := hy (256 * r.val + j) (by omega)
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
      have hq : q = 8380417 := rfl
      rw [Int.abs_eq_natAbs] at this
      omega
    · intro it it' x en
      unfold groups.deal.image_loop0.body
      simp [en]
  refine spec_bind first fun w ⟨lw, hw⟩ => ?_
  step as ⟨s1, e1, l1⟩
  have g1 (r) (hr : r < 7) : s1.val[r]! = w.val[r]! := by
    rw [e1, List.slice_zero_j, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (hl ▸ hr)]
  refine spec_bind (Mldsa.times_spec a A s1 t.slice hr ⟨by rw [pl, ← hl]; exact l1.ge, fun r hr => g1 r (pl ▸ hr) ▸ (hw r (by omega)).1⟩
    (by show _ ≤ t.val.length; omega)) fun u ⟨ru, eu, su⟩ => ?_
  have eu : vq u.val ρ.P.k = Matrix.times A y := by
    have : vq s1.val ρ.P.l = modq (polys ρ.P.l y) := Mldsa.vq_ext fun r hr => by
      rw [g1 r (pl ▸ hr), (hw r (by omega)).2]; simp only [modq, polys, Vector.getElem_map, Vector.getElem_ofFn]
    rw [eu, Matrix.times, this]
  have lu : u.val.length = 8 := su.1.trans (lt.trans h2)
  step as ⟨i5, h5⟩
  have h5 : i5.val = 8 := by simpa [ls, hl] using h5
  let T := add (Matrix.times A y) (modq (polys ρ.k fun p => y (256 * ρ.l + p)))
  have second : groups.deal.image_loop1 ⟨0#usize, i5⟩ l w ⟨u⟩ ⦃ o => o.val.length = 8 ∧ ∀ r < 8, Red o.val[r]! ∧ rq o.val[r]! = T[r]! ⦄ := by
    unfold groups.deal.image_loop1
    refine spec_mono (fill_list (·.val) _ (fun r (u : Poly) => Red u ∧ rq u = T[r]!) _ _ (⟨u⟩ : alloc.vec.Vec Poly) (by simp)
      (by simp [h5, lu]) ?_ ?_) fun o ⟨a1, a2, _⟩ => ⟨a1.trans lu, fun r hr => a2 r (by simp) (by omega)⟩
    · intro r it it' x _ hr en lx _ same
      have lx : x.val.length = 8 := lx.trans lu
      unfold groups.deal.image_loop1.body
      simp only [en, bind_tc_ok]
      refine spec_bind (vec_write x r (by omega)) fun ⟨b, back⟩ ⟨hb, hback⟩ => ?_
      have hb : b = u.val[r.val]! := hb.trans (same _ (.inr le_rfl))
      step as ⟨j, hj⟩
      refine spec_bind (vec_index w j (by omega)) fun b1 hb1 => ?_
      obtain ⟨r1, r2⟩ := hw j.val (by omega)
      refine spec_bind (Mldsa.add_assign_spec b b1 (hb ▸ ru.2 _ (by omega)) (hb1 ▸ r1)) fun z hz => (spec_ok _).2 ⟨_, z, hz.1, ?_, hback z, rfl⟩
      have k8 : r.val < ρ.P.k := by omega
      rw [hz.2, hb, hb1, r2, ← Mldsa.vq_getElem _ _ _ k8, eu, getElem!_pos T _ k8, hj, hl]
      simp only [T, add, modq, polys, Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_ofFn, n.2.1]
      congr 3; funext i; congr 1; ring
    · intro it it' x en
      unfold groups.deal.image_loop1.body
      simp [en]
  refine spec_bind second fun o ⟨lo, ho⟩ => (spec_ok _).2 ⟨⟨lo, fun p hp => ?_⟩, fun p _ => ?_⟩
  · obtain ⟨r1, r2⟩ := ho (p / 256) (by omega)
    show _ = ((entries T p : ℕ) : ℤ)
    rw [entries, ← r2, getElem!_pos (rq _) _ (by omega), Mldsa.rq_getElem, Mldsa.fv, ZMod.val_natCast, Nat.mod_eq_of_lt (r1 _ (by omega))]
  · show ((entries T p : ℕ) : ℤ) < q
    exact_mod_cast ZMod.val_lt _
end Refine.RimeEarned.Groups
