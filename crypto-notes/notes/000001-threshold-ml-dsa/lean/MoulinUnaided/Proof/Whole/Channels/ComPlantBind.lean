import Moulin.Proof.Engine.FactsCong
import MoulinUnaided.Proof.Whole.Channels.ComBase
import MoulinUnaided.Proof.Whole.Channels.ComPlantLaw
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset
variable {n : ℕ}

theorem in_small (v : Fin 256 → Fin n) : In 64 (small v) := In_poly (by norm_num) _
theorem co_small_at (v : Fin 256 → Fin n) (k : Fin 256) : co (small v) (64 * k) = (v k).val := by
  rw [small, co_poly, if_pos ⟨dvd_mul_right _ _, by have := k.2; omega⟩, Nat.mul_div_cancel_left _ (by norm_num), nth,
    dif_pos k.2]
theorem size_bits (v : Fin 256 → Fin 2) : size (small v) ≤ 1 := size_le_iff.2 fun i => by
  rw [small, co_poly]
  split_ifs
  · unfold nth; split_ifs with h
    · have := (v ⟨_, h⟩).2; simp only [Int.natAbs_natCast]; omega
    · simp
  · simp
theorem in_pos {N : ℕ} {x : O} (hx : In 64 x) : In 64 (pos N x) := by
  unfold pos
  exact In.onCo (f := (· % N)) (by norm_num) (Int.zero_emod _) hx
theorem len1_in {x : O} (hx : In 64 x) : len1 x = ∑ k ∈ range 256, (co x (64 * k)).natAbs := by
  rw [len1, ← sum_range_div_mod (d := 64) (by norm_num), sum_eq_single 0 (fun j hj h0 => sum_eq_zero fun m _ => by
    rw [(In_iff (by norm_num)).1 hx _ (by have := mem_range.1 hj; omega)]; rfl) (by simp)]
  rfl
def rows (K : ComKey) (x : Digits) (r : Bits) : Fin 7 → O := Fin.snoc (α := fun _ => O)
  (fun g => ∑ i, K.1 i g * small (r i)) (∑ i, K.2 i * small (r i) + 2 ^ 18 • small x)
theorem cong_row {K : ComKey} {x : Digits} {r : Bits} (g : Fin 7) (h : In 64 (rows K x r g)) :
    Cong p (poly 64 fun k => (com K x r).list.getD (256 * g + k) 0) (rows K x r g) := (cong_iff _ _ _).2 fun i => by
  rw [co_poly]
  split_ifs with hi
  · obtain ⟨⟨k, rfl⟩, hk⟩ := hi
    rw [Nat.mul_div_cancel_left _ (by norm_num)] at hk ⊢
    have e := flat_getD (fun g k => (com K x r g k).val) g ⟨k, hk⟩
    rw [Value.list, e, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  · by_cases h64 : 64 ∣ i
    · rw [co_eq_zero _ (by have := not_and.1 hi h64; omega)]
    · rw [(In_iff (by norm_num)).1 h i h64]
theorem digit_of {w m : ℤ} {d : Fin 4} (h1 : w ≡ m + 262144 * d.val [ZMOD p]) (h2 : m.natAbs ≤ 131070) :
    Fin.ofNat 4 ((w + 131070) % p / 2 ^ 18).toNat = d := by
  have h3 := d.2
  have h4 : (w + 131070) % p = m + 262144 * d.val + 131070 :=
    (h1.add_right 131070).eq.trans (Int.emod_eq_of_lt (by omega) (by simp only [p, Nat.cast_ofNat]; omega))
  have h5 : (m + 262144 * d.val + 131070) / 2 ^ 18 = d.val := by omega
  refine Fin.ext ?_
  rw [h4, h5, Fin.val_ofNat, Int.toNat_natCast, Nat.mod_eq_of_lt h3]
attribute [local irreducible] In pos Cong co poly in
theorem read_planted {A : Fin 142 → Fin 6 → O} {s : Fin 6 → O} {e : Fin 142 → O} (hA : ∀ i j, In 64 (A i j))
    (hs : ∀ j, In 64 (s j)) (he : ∀ i, In 64 (e i)) (cap : Capped e) (x : Digits) (r : Bits) :
    read s (com (planted A s e) x r).list = x := by
  have d : 64 ∣ 16384 := by norm_num
  have ht (i) : In 64 ((planted A s e).2 i) := by
    dsimp only [planted]
    exact in_pos (N := p) ((In_sum d _ _ fun j _ => (hA i j).mul d (hs j)).add d (he i))
  have top (g : Fin 6) : rows (planted A s e) x r g.castSucc = ∑ i, A i g * small (r i) := Fin.snoc_castSucc ..
  have last : rows (planted A s e) x r (Fin.last 6) = ∑ i, (planted A s e).2 i * small (r i) + 2 ^ 18 • small x :=
    Fin.snoc_last ..
  have two : (2 ^ 18 • small x : O) = (262144 : ℤ) • small x := by rw [← natCast_zsmul]; rfl
  have c1 (g : Fin 6) := cong_row (K := planted A s e) (x := x) (r := r) g.castSucc
    (top g ▸ In_sum d _ _ fun i _ => (hA i g).mul d (in_small _))
  have c2 := cong_row (K := planted A s e) (x := x) (r := r) (Fin.last 6)
    (last ▸ (In_sum d _ _ fun i _ => (ht i).mul d (in_small _)).add d (two ▸ (in_small x).smul d _))
  have c3 : Cong p (∑ i, (planted A s e).2 i * small (r i)) (∑ i, (∑ j, A i j * s j + e i) * small (r i)) := by
    dsimp only [planted]
    exact Cong.sum _ fun i _ => (cong_pos p (∑ j, A i j * s j + e i)).mul (.refl _ _)
  simp only [top] at c1
  rw [last] at c2
  have all := (c2.trans (c3.add (.refl p (2 ^ 18 • small x)))).sub (Cong.sum univ fun g _ => (Cong.refl p (s g)).mul (c1 g))
  have e1 : ∑ i, (∑ j, A i j * s j + e i) * small (r i) + 2 ^ 18 • small x - ∑ g, s g * ∑ i, A i g * small (r i) =
      ∑ i, e i * small (r i) + (262144 : ℤ) • small x := by
    simp only [add_mul, sum_add_distrib, sum_mul, mul_sum, two]
    rw [sum_comm (s := univ) (t := univ) (f := fun g i => s g * (A i g * small (r i)))]
    simp only [mul_assoc, mul_left_comm (s _)]
    abel
  funext k
  rw [e1] at all
  have h1 := (cong_iff _ _ _).1 all (64 * k)
  rw [co_add, co_smul, co_small_at] at h1
  have h2 : (co (∑ i, e i * small (r i)) (64 * k)).natAbs ≤ 131070 := by
    refine (natAbs_le_size _ _).trans ((size_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans cap))
    rw [← len1_in (he i)]
    exact (size_mul_le _ _).trans (mul_le_of_le_one_right' (size_bits _))
  simp only [Fin.val_last, Fin.val_castSucc] at h1
  unfold read
  exact digit_of h1 h2
theorem capped_zero : Capped 0 := by simp [Capped, co_zero]
theorem binding : Binding := by
  rintro k hk u x l ⟨r, -, rfl⟩
  rw [lawM_comKey, keyP] at hk
  simp only [if_true, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨A, hA, s, hs, e, he, rfl⟩ := hk
  refine (read_planted (in_matP hA) (in_rowP hs) (fun i => ?_) ?_ x r).symm
  · split_ifs
    exacts [in_rowP he i, In_zero (by norm_num)]
  · split_ifs with h
    exacts [h, capped_zero]
end MoulinUnaided.Whole.LatticeCommit
