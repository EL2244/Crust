import Graupel.Proof.NoiseSplitStrands
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel.RingOk (X)

def oddly : Submodule ℤ RingSk := .span ℤ (Set.range fun n : Fin 8 => RingSk.ofOk X ^ (32 * n.val + 16))
theorem pow_oddly {b : ℕ} (h : b % 32 = 16) : RingSk.ofOk X ^ b ∈ oddly := by
  have : RingSk.ofOk X ^ (b % 256) ∈ oddly := Submodule.subset_span ⟨⟨b % 256 / 32, by omega⟩, congrArg _ (by simp only; omega)⟩
  rw [← Nat.div_add_mod b 256, pow_add, pow_mul, X_neg]
  rcases neg_one_pow_eq_or RingSk (b / 256) with s | s <;> simpa [s] using this
theorem oddly_closed (L : RingSk →+ RingSk) (h : ∀ b, b % 32 = 16 → L (RingSk.ofOk X ^ b) ∈ oddly) {x} (hx : x ∈ oddly) : L x ∈ oddly :=
  (Submodule.span_le (p := oddly.comap L.toIntLinearMap)).2 (by rintro _ ⟨n, rfl⟩; exact h _ (by omega)) hx
theorem oddly_turn (k : ℕ) {x} (hx : x ∈ oddly) : RingSk.ofOk X ^ (32 * k) * x ∈ oddly :=
  oddly_closed (.mulLeft _) (fun b hb => by rw [AddMonoidHom.coe_mulLeft, ← pow_add]; exact pow_oddly (by omega)) hx
theorem dbl_comm (hC : Abelian) (φ ψ : Auto) (x : RingSk) : φ (dbl ψ x) = dbl ψ (φ x) := by
  rw [dbl_apply, dbl_apply, map_add, comm hC]
theorem dbl_dbl (hC : Abelian) (φ ψ : Auto) (x : RingSk) : dbl φ (dbl ψ x) = dbl ψ (dbl φ x) := by
  rw [dbl_apply φ, dbl_comm hC, ← map_add, dbl_apply φ]
theorem dbl_mul {φ : Auto} {a : RingSk} (h : φ a = a) (x : RingSk) : dbl φ (a * x) = a * dbl φ x := by
  rw [dbl_apply, dbl_apply, map_mul, h, mul_add]
theorem dbl_neg {φ : Auto} {a : RingSk} (h : φ a = -a) : dbl φ a = 0 := by rw [dbl_apply, h, add_neg_cancel]
theorem merged_eq {n : Name} {s : ℕ} (h : n.map (RingSk.ofOk X ^ s) = -RingSk.ofOk X ^ s) (a b : RingSk) :
    merged n s a b = dbl n.map a + RingSk.ofOk X ^ s * dbl n.map b := by
  rw [merged, map_sub, map_mul, h, dbl_apply, dbl_apply]; ring
def thrice : RingSk →+ RingSk := (dbl (rs 1).map).comp ((dbl (rs 0).map).comp (dbl (rs 7).map))
theorem thrice_apply (x : RingSk) : thrice x = dbl (rs 1).map (dbl (rs 0).map (dbl (rs 7).map x)) := rfl
theorem strand_zero (x : RingSk) : strand 4 0 x = dbl (rs 3).map (dbl (rs 4).map (dbl (rs 5).map (dbl (rs 6).map x))) := rfl
def tree (f : ℕ → RingSk) : RingSk := let once (k : ℕ) := merged (rs 7) 128 (f k) (f (k + 4))
  merged (rs 1) 32 (merged (rs 0) 64 (once 0) (once 2)) (merged (rs 0) 64 (once 1) (once 3))
variable {h : Hidden} {sw : Switch} (hA : Autos)
include hA
theorem flips {k e : ℕ} (hk : k % 2 = 1) (h : k * e % 512 = 256 + e) : auto (k, 0, 0, 0) (RingSk.ofOk X ^ e) = -RingSk.ofOk X ^ e :=
  (auto_X hA (Nat.odd_iff.2 hk) ..).trans (X_flip h)
theorem keeps {k e : ℕ} (hk : k % 2 = 1) (h : k * e % 512 = e) : auto (k, 0, 0, 0) (RingSk.ofOk X ^ e) = RingSk.ofOk X ^ e :=
  (auto_X hA (Nat.odd_iff.2 hk) ..).trans (by rw [pow_mod_of_pow_eq_one X_one, h])
theorem tree_eq (f : ℕ → RingSk) : tree f = ∑ k ∈ range 8, RingSk.ofOk X ^ (32 * k) * thrice (f k) := by
  have a : (rs 1).map (RingSk.ofOk X ^ 64) = _ := keeps hA (k := 25) rfl rfl
  have b : (rs 1).map (RingSk.ofOk X ^ 128) = _ := keeps hA (k := 25) rfl rfl
  have c : (rs 0).map (RingSk.ofOk X ^ 128) = _ := keeps hA (k := 5) rfl rfl
  simp only [tree, merged_eq (n := rs 7) (s := 128) (flips hA (k := 511) rfl rfl), merged_eq (n := rs 0) (s := 64) (flips hA (k := 5) rfl rfl),
    merged_eq (n := rs 1) (s := 32) (flips hA (k := 25) rfl rfl), map_add, dbl_mul a, dbl_mul b, dbl_mul c, sum_range_succ,
    sum_range_zero, thrice_apply]
  ring
theorem dbl_oddly {k : ℕ} (hk : k % 2 = 1) {x} (hx : x ∈ oddly) : dbl (auto (k, 0, 0, 0)) x ∈ oddly :=
  oddly_closed _ (fun b hb => by
    rw [dbl_apply, auto_X hA (Nat.odd_iff.2 hk)]
    refine add_mem (pow_oddly hb) (pow_oddly ?_)
    obtain ⟨u, rfl⟩ : ∃ u, k = 2 * u + 1 := ⟨k / 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, b = 32 * v + 16 := ⟨b / 32, by omega⟩
    rw [show (2 * u + 1) * (32 * v + 16) = 32 * (2 * u * v + u + v) + 16 by ring]; omega) hx
theorem thrice_pow (hC : Abelian) (n : Fin 16) : thrice (RingSk.ofOk X ^ (16 * n.val)) - (if n = 0 then 8 else 0) ∈ oddly := by
  have odd {e} (he : e % 32 = 16) : thrice (RingSk.ofOk X ^ e) - 0 ∈ oddly := by
    rw [sub_zero]
    exact dbl_oddly hA (k := 25) rfl (dbl_oddly hA (k := 5) rfl (dbl_oddly hA (k := 511) rfl (pow_oddly he)))
  have a {e} (he : 25 * e % 512 = 256 + e) : thrice (RingSk.ofOk X ^ e) - 0 ∈ oddly := by
    rw [thrice_apply, dbl_dbl hC, dbl_dbl hC (rs 1).map, dbl_neg (φ := (rs 1).map) (flips hA (k := 25) rfl he)]; simp
  have b {e} (he : 5 * e % 512 = 256 + e) : thrice (RingSk.ofOk X ^ e) - 0 ∈ oddly := by
    rw [thrice_apply, dbl_dbl hC (rs 0).map, dbl_neg (φ := (rs 0).map) (flips hA (k := 5) rfl he)]; simp
  have c : thrice (RingSk.ofOk X ^ 128) - 0 ∈ oddly := by
    rw [thrice_apply, dbl_neg (φ := (rs 7).map) (flips hA (k := 511) rfl rfl)]; simp
  have z : thrice (RingSk.ofOk X ^ 0) - 8 ∈ oddly := by
    simp only [pow_zero, thrice_apply, dbl_apply, map_add, map_one]; norm_num
  fin_cases n
  exacts [z, odd rfl, a rfl, odd rfl, b rfl, odd rfl, a rfl, odd rfl, c, odd rfl, a rfl, odd rfl, b rfl, odd rfl, a rfl, odd rfl]
theorem strand_turn (k : ℕ) (x : RingSk) : strand 4 0 (RingSk.ofOk X ^ (32 * k) * x) = RingSk.ofOk X ^ (32 * k) * strand 4 0 x := by
  have (i : ℕ) (hi : i < 4) : (rs (6 - i)).map (RingSk.ofOk X ^ (32 * k)) = RingSk.ofOk X ^ (32 * k) := by
    have e : 32 * k = 2 ^ i * (2 * (2 ^ (4 - i) * k)) := by interval_cases i <;> ring
    rw [e, level_flip hA hi, pow_mul (-1), neg_one_sq, one_pow, one_mul]
  rw [strand_zero, strand_zero, dbl_mul (this 0 (by norm_num)), dbl_mul (this 1 (by norm_num)), dbl_mul (this 2 (by norm_num)),
    dbl_mul (this 3 (by norm_num))]
theorem head_value (hC : Abelian) (g : Fin 256 → ℤ) : strand 4 0 (thrice (poly g)) - (128 * g 0 : ℤ) ∈ oddly := by
  have swap : strand 4 0 (thrice (poly g)) = thrice (strand 4 (0 : Fin 16) (poly g)) := by
    have this (φ x) : thrice (dbl φ x) = dbl φ (thrice x) := by
      rw [thrice_apply, thrice_apply, dbl_dbl hC _ φ, dbl_dbl hC _ φ, dbl_dbl hC _ φ]
    rw [Fin.val_zero, strand_zero, strand_zero, this, this, this, this]
  have one : ((128 * g 0 : ℤ) : RingSk) = ∑ n : Fin 16, (16 * g ⟨16 * n + (0 : Fin 16), by omega⟩) • (if n = 0 then 8 else 0 : RingSk) := by
    rw [sum_eq_single 0 (fun n _ ne => by simp [ne]) (by simp)]; simp; ring
  rw [swap, strand_poly hA, one, map_sum, ← sum_sub_distrib]
  exact sum_mem fun n _ => by rw [map_zsmul, ← smul_sub]; exact oddly.smul_mem _ (thrice_pow hA hC n)
theorem trace_turn (s : ℕ) (x : RingSk) : trace (RingSk.ofOk X ^ s * x) = RingSk.ofOk X ^ s * trace x := by
  simp only [trace, maps_apply, map_mul, auto_X hA odd_one, one_mul, mul_sum]
theorem heads_beside (hC : Abelian) (S : Ready h sw) (ct : Fin 7 → RingSk × RingSk) {g : Fin 7 → Fin 256 → ℤ} {w : Fin 7 → RingSk}
    (hg : ∀ k, trace (h.phase false (ct k)) = poly (g k) + Q * w k) : ∃ J : Fin 8 → ℤ, Beside h (heads sw ct)
      (mk (∑ k, (128 * g k 0) • X ^ (32 * k.val) + ∑ n, J n • X ^ (32 * n.val + 16))) headsGain := by
  let c (k : ℕ) : RingSk × RingSk := if h : k < 7 then ct ⟨k, h⟩ else 0
  let f (k : ℕ) := h.phase false (c k)
  have once (k) := S.merge (n := rs 7) (by simp [used]) 128 (near_self h false (c k)) (near_self h false (c (k + 4)))
  have twice (k) := S.merge (n := rs 0) (by simp [used]) 64 (once k) (once (k + 2))
  have y : Near h false _ (swept (tree f)) _ := S.sweep (S.merge (n := rs 1) (by simp [used]) 32 (twice 0) (twice 1))
  have P := S.last (S.double (n := rs 3) (by simp [used]) (S.double (n := rs 4) (by simp [used]) (S.double (n := rs 5)
    (by simp [used]) (S.double (n := rs 6) (by simp [used]) (S.double (n := frob) (by simp [used]) y)))))
  have fixed : auto (1, 2, 0, 0) (tr5 (tree f)) = tr5 (tree f) := by
    simp [tr5, maps_apply, Fin.sum_univ_four, auto_auto hA]; abel
  have down : tr5 (strand 4 0 (swept (tree f) + frob.map (swept (tree f)))) = strand 4 0 (trace (tree f)) := by
    have e : tr5 (swept (tree f)) = swept (tr5 (tree f)) := by simp only [swept_eq hA, tr5, tr11, map_add, maps_maps hC, ← maps_comm hC]
    have all : trace (tree f) = tr7 (tr11 (tr5 (tree f))) := by
      rw [trace_eq hA, tr5, tr7, tr11, maps_maps hC, maps_maps hC fun c : Fin 10 => _]
    rw [tr5, maps_apply, sum_congr rfl fun a _ => strand_comm hC (auto_up hA _ X) _ 4 0, ← map_sum, ← maps_apply, ← tr5, map_add tr5,
      tr5, ← maps_comm hC, ← tr5, e, strand_zero, dbl_apply (rs 6).map, (first_level hA hC fixed).1, all, strand_zero,
      strand_low (i := 0) one_pos, strand, AddMonoidHom.id_apply]
  have spread : trace (tree f) = ∑ k : Fin 7, RingSk.ofOk X ^ (32 * k.val) * thrice (poly (g k) + Q • w k) := by
    have z : f 7 = 0 := by simp [f, c, phase_eq]
    rw [tree_eq hA, sum_range_succ, z, map_zero, mul_zero, add_zero, sum_range, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [trace_turn hA, nsmul_eq_mul, ← hg]
    simp only [f, c, dif_pos k.2, thrice_apply, dbl_apply, map_add, trace, maps_comm hC]
  obtain ⟨J, hJ⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
    (sum_mem (t := univ) fun (k : Fin 7) _ => oddly_turn k (head_value hA hC (g k)))
  refine ⟨J, (P.fold hA zero_le_two size_one (k := ∑ k : Fin 7, RingSk.ofOk X ^ (32 * k.val) * strand 4 0 (thrice (w k))) ?_).mono rfl
    (le_of_eq (by rw [headsGain, sweepGain, early]; ring))⟩
  refine (congrArg tr5 (one_mul _)).trans (down.trans ?_)
  simp only [spread, map_sum, map_add, strand_turn hA, map_nsmul, map_zsmul, map_pow, hJ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul, zsmul_eq_mul]; ring
omit hA
theorem heads_held (hR : Ring) (hG : Gain) : Heads := fun _ _ _ ct _ hB H hg => by
  choose w hw using fun k => (traced_iff ..).1 (hg k)
  exact (heads_beside hR.2.1 hR.2.2.1 (ready_of hG hB H) ct hw).imp fun _ => (close_iff heads_nonneg).2
end Graupel.Proof.Noise.Walk
