import Graupel.Proof.NoiseHotSlide
noncomputable section
namespace Graupel.Proof.Noise.Slots.OneHot
open Finset Function Graupel.Proof.Rows

theorem list_range (v : ℕ → Values) (n : ℕ) : ((List.range n).map v).sum = ∑ b ∈ range n, v b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]
def start (a : Fin 256) (g : ℕ) : Fin 256 := rotate (if 8 ≤ g then a + 128 else a) (16 * (g % 8))
theorem start_eps : ∀ (a : Fin 256) (g : Fin 16), slotExponent (start a g) * (giant g ^ 127 % 512) % 512 = slotExponent a % 512 := by
  decide +kernel
theorem start_onto (a : Fin 256) : Bijective fun x : Fin 16 × Fin 16 => rotate (start a x.1) x.2 := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
  rintro ⟨g, b⟩ ⟨g', b'⟩ h
  simp only [start, rotate, Fin.ext_iff] at h
  split_ifs at h <;>
    simp only [Fin.val_add, show ((128 : Fin 256) : ℕ) = 128 from rfl, Prod.ext_iff, Fin.ext_iff] at h ⊢ <;> omega
def part (v : Values) (g : ℕ) : Values :=
  ∑ b ∈ range 16, (fun s => point (slotExponent s.2.2 * (giant g ^ 127 % 512) * rotate s.2.2 b)) * slide b v

variable [hF : Fact First] {r : Run} {a : Ct} {l e : ℕ} {f : U} {v : Values}
include hF in
theorem point_mul {m n : ℕ} (h : m % 512 = n % 512) (i : ℕ) : point (m * i) = point (n * i) := by
  have one : point 1 ^ 512 = 1 := by
    have k : slots (RingSk.ofOk RingOk.X) (0, 0, 0) = point 1 := (hF.out.1.2.2.2.2.1 (0, 0, 0)).1
    rw [← k, ← Pi.pow_apply, slots_eq, ← map_pow, ← map_pow, RingOk.X_prim.pow_eq_one, map_one, map_one, Pi.one_apply]
  have power (k) : point k = point 1 ^ k := by rw [point, point, pow_one]
  rw [power (m * i), power (n * i), pow_mul, pow_mul, pow_eq_pow_mod m one, pow_eq_pow_mod n one, h]
include hF in
theorem parts_sum (v : Values) : ∑ j ∈ range 8, slide (16 * j) (part v (0 + j)) +
    (fun s => (∑ j ∈ range 8, slide (16 * j) (part v (8 + j))) (s.1, s.2.1, s.2.2 + 128)) =
    fun s => spell (fun a => v (s.1, s.2.1, a)) s.2.2 := by
  funext ⟨z, q, a⟩
  trans ∑ g ∈ range 16, part v g (z, q, start a g)
  · refine .trans ?_ (sum_range_add (fun g => part v g (z, q, start a g)) 8 8).symm
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_) <;> have := mem_range.1 hj
    · simp only [slide, start, zero_add, if_neg (show ¬ 8 ≤ j by omega), Nat.mod_eq_of_lt this]
    · simp only [slide, start, if_pos (Nat.le_add_right 8 j), Nat.add_mod_left, Nat.mod_eq_of_lt this]
  rw [spell, ← (start_onto a).sum_comp, Fintype.sum_prod_type, sum_range]
  refine sum_congr rfl fun g _ => ?_
  rw [part, Finset.sum_apply, sum_range]
  refine sum_congr rfl fun b _ => ?_
  rw [Pi.mul_apply, mul_comm, point_mul (start_eps a g)]
  rfl
theorem babies (h : Has r a l f e v) (he : e ≤ 4) : Gives r (loop (fun i w => do
    pure (update w (i + 1) (← apply (w (i + 1 - 2 ^ (i + 1).log2)) (.rs (i + 1).log2)))) (fun _ => a) 15)
    fun w => ∀ b ≤ 15, Has r (w b) l f e (slide b v) := by
  refine .loop (fun i (w : ℕ → Ct) => ∀ b ≤ i, Has r (w b) l f e (slide b v)) (fun b hb => ?_) 15 fun i hi w hw => ?_
  · rwa [Nat.le_zero.1 hb, slide_zero]
  · obtain ⟨h1, h2, h3⟩ := (by decide +kernel : ∀ i < 15, (i + 1).log2 < 7 ∧ i + 1 - 2 ^ (i + 1).log2 ≤ i ∧
      2 ^ (i + 1).log2 + (i + 1 - 2 ^ (i + 1).log2) = i + 1) i hi
    refine (gives_slide (hw _ h2) he h1).bind fun c hc => .pure fun b hb => ?_
    rcases eq_or_ne b (i + 1) with rfl | other
    · rw [update_self]; exact hc.cast rfl rfl (by rw [slide_slide, h3])
    · rw [update_of_ne other]; exact hw b (by omega)
theorem gives_part {w : ℕ → Ct} (h : Has r a l f 4 v) (hw : ∀ b ≤ 15, Has r (w b) l f 4 (slide b v)) (g : ℕ) :
    Gives r (ptdot a ((List.range 16).map fun b => (w b, diagonal g b))) (Has r · l f 4 (part v g)) := by
  refine (gives_ptdot _ _ _).mono fun _ x => (x.1.cast h.level h.factor ?_).power' h.power
  rw [List.map_map, list_range, show slots ((0 : Const) r.E) = 0 by simp [slots_eq], add_zero, smul_sum]
  refine sum_congr rfl fun b hb => ?_
  have k := hw b (by have := mem_range.1 hb; omega)
  rw [← k.val, Run.val, k.factor, h.factor, mul_smul_comm]
  exact congrArg (fun y => f⁻¹ • (y * slots (r.vs (w b).wire)))
    (funext (r.fits.equal fun a => point (slotExponent a * (giant g ^ 127 % 512) * rotate a b)))
theorem horner {c : Fin 16 → Ct} {p : ℕ → Values} (h : ∀ g, Has r (c g) l f e (p g)) (he : e ≤ 4) {o : ℕ} (ho : o ≤ 8) :
    Gives r (loop (fun i a => do add (← apply a (.rs 4)) (c (.ofNat 16 (o + 6 - i)))) (c (.ofNat 16 (o + 7))) 7)
      (Has r · l f e (∑ j ∈ range 8, slide (16 * j) (p (o + j)))) := by
  have read (n) (hn : n < 16) : Has r (c (.ofNat 16 n)) l f e (p n) :=
    (h (.ofNat 16 n)).cast rfl rfl (congrArg p (Nat.mod_eq_of_lt hn))
  refine (Gives.loop (fun i a => Has r a l f e (∑ j ∈ range (i + 1), slide (16 * j) (p (o + 7 - i + j)))) ?_ 7
    fun i hi a ha => ?_).mono fun _ x => x.cast rfl rfl (by simp only [Nat.add_sub_cancel])
  · exact (read (o + 7) (by omega)).cast rfl rfl (by simp [slide_zero])
  · refine (gives_slide ha he (by norm_num)).bind fun b hb =>
      (gives_add hb (read _ (by omega))).mono fun _ x => x.cast (min_self _) rfl ?_
    rw [sum_range_succ' _ (i + 1), mul_zero, slide_zero, slide_sum, show o + 7 - (i + 1) + 0 = o + 6 - i by omega]
    refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
    rw [slide_slide, show 2 ^ 4 + 16 * j = 16 * (j + 1) by ring, show o + 7 - i + j = o + 7 - (i + 1) + (j + 1) by omega]
theorem gives_spelt : Spelt := fun _ _ _ v hz =>
  (babies hz le_rfl).bind fun _ hw => (Gives.each fun g : Fin 16 => gives_part hz hw g).bind fun _ hc =>
    (horner (p := part v) hc le_rfl (Nat.zero_le 8)).bind fun _ ha => (horner (p := part v) hc le_rfl le_rfl).bind fun _ hb =>
    (gives_flip hb le_rfl).bind fun _ hb => (gives_add ha hb).mono fun _ x => x.cast rfl rfl (parts_sum v)
end Graupel.Proof.Noise.Slots.OneHot
