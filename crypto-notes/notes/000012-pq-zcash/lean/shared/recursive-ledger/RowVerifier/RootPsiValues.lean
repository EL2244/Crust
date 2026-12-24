import RowVerifier.RoundPadValues
/-! Values of roots, psi and pads. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.BlakeRowVerifier.Emb
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms
variable {F : Type} [Field F] [CharP F 2] (e : Emb F) (ρ : Env) (ch : Tm → Bool) (c : Par)
theorem zE0 {x} (h : ∀ t ∈ zE x, t.v ρ = 0) : e.v ρ x = 0 := by rw [v_eq, t, t, h x.1 (by simp [zE]), h x.2 (by simp [zE]), φ0]; simp
theorem v_roots {z h} (o : ∀ t ∈ (roots z h).2, t.v ρ = 0) {i x k} (a : z[i]? = some x) (b : i < h.length) (n : x.2 ≤ 32) (j : k ≤ x.2) : e.v ρ (BlakeRowVerifier.fr (roots z h).1 i (x.2 - k)) = SlotPrograms.fi k (e.v ρ x.1) := by
  have u : ((z.zip h).map fun x => (if x.1.2 = 0 then x.1.1 else x.2, x.1.2))[i]? = some (if x.2 = 0 then x.1 else h[i], x.2) := by
    rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (x, h[i]))).2 ⟨a, List.getElem?_eq_getElem b⟩]; rfl
  have : e.v ρ (if x.2 = 0 then x.1 else h[i]) ^ 2 ^ x.2 = e.v ρ x.1 := by
    by_cases y : x.2 = 0; · simp [y]
    have := e.zE0 ρ fun t m => o t (List.mem_flatMap.2 ⟨(x, i), List.mem_zipIdx_iff_getElem?.2 a, (if_neg y).symm ▸ m⟩)
    rw [v_ad2, e.v_fr ρ u (Nat.mod_le ..) (by omega)] at this; exact CharTwo.add_eq_zero.1 this
  rw [roots, e.v_fr ρ u (by dsimp only; omega) (by omega), SlotPrograms.fi, ← this, ← pow_mul, ← pow_add, show x.2 + (128 - k) = 128 + (x.2 - k) by omega, pow_add, pow_mul, e.fr]
theorem v_f63 (p : List E) {j} (h : j < p.length) (k) : e.v ρ (BlakeRowVerifier.fr (lvls (p.map (·, 63)) 63) j k) = e.v ρ (g p j) ^ 2 ^ k := e.v_fr ρ (x := (g p j, 63)) (by simp [g, h]) (by dsimp only; omega) (by omega)
theorem prod_R (n) (f : ℕ → E) : (e.l ρ (R n f)).prod = ∏ i ∈ range n, e.v ρ (f i) := by rw [l, R, List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]; rfl
theorem v_ad3 (a b d) : e.v ρ (ad [a, b, d]) = e.v ρ a + e.v ρ b + e.v ρ d := by simp [v_ad, l, add_assoc]
theorem v_PP {p : List E} (h : p.length = 6) (xi) {k} (m : k < 128) : e.v ρ (g (PP ch p xi) k) = ∏ j ∈ range 6, (e.v ρ (g xi j) + SlotPrograms.fi k (e.v ρ (g p j)) + 1) := by
  rw [PP, g_R, if_pos m]; generalize u : R 6 _ = q; have := e.v_red ρ ch 5 q (by simp [← u, R])
  obtain ⟨y, z⟩ := List.length_eq_one_iff.1 (show (red ch 5 q).length = 1 by have := this.2; simp only [← u, R, List.length_map, List.length_range] at this ⊢; omega)
  rw [z, ← u, prod_R] at this; rw [z]; refine .trans (by simp [g, l]) (this.1.trans (prod_congr rfl fun j a => ?_))
  rw [v_ad3, v1, e.v_f63 ρ _ (h ▸ mem_range.1 a)]; rfl
theorem v_vv (xr) {j k} (a : j < 7) (b : k < 64) : e.v ρ (vv xr j k) = SlotPrograms.fi k (e.k (tw j)) * e.v ρ (g xr j) + 1 := by
  have : BlakeRowVerifier.fi.getD (64 * j + k) (0, 0) = frK ((128 - k) % 128) (tw j) := by
    have : 64 * j + k < 7 * 64 := by omega
    simp only [BlakeRowVerifier.fi, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, this, if_true, Option.map_some, Option.getD_some]; congr <;> omega
  rw [vv, v_ad2, v1, v_cm, this, k_fr, per (e.fr _)]; rfl
theorem halve (f : ℕ → ℕ → F) (j) (hf : ∀ k b, b < j → f (k + 2 ^ j) b = f k b) (a b : ℕ → F) (h : ∀ k < 2 ^ j, b k = a k * f k j + a (k + 2 ^ j) * f (k + 2 ^ j) j) :
    ∑ k ∈ range (2 ^ j), b k * ∏ i ∈ range j, f k i = ∑ k ∈ range (2 ^ (j + 1)), a k * ∏ i ∈ range (j + 1), f k i := by
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]; refine sum_congr rfl fun k m => ?_
  rw [h k (mem_range.1 m), prod_range_succ, prod_range_succ, add_comm (2 ^ j), prod_congr rfl fun i u => hf k i (mem_range.1 u)]; ring
theorem v_psi {Msg Cell} (A : Fr F Msg Cell) (d : Co F) (τ : A.τ = R 7 fun i => e.k (tw ((i + 4) % 7))) {p xi U tv r L z} (n : p.length = 6) (u : U.length = A.LR) (hu : d.u = e.l ρ U) (hr : d.r = e.l ρ r)
    (ht : ∀ b < 7, e.v ρ (g tv b) = z.getD (6 - b) 0 * SlotPrograms.fi (2 ^ b) (d.sg.getD b 0)) (hL : ∀ j < 6, ∀ k < 2 ^ j, e.v ρ (BlakeRowVerifier.fr L j (2 ^ j - 1 - k)) = SlotPrograms.fi k (e.v ρ (g tv j))) :
    e.v ρ (psi ch (PP ch p xi) (R 7 fun j => ad [g r ((j + 3) % 7), E1]) U xi tv L) = A.psi d (e.l ρ p) z (e.l ρ xi) := by
  generalize hx : R 7 _ = xr
  have hf : ∀ j k b, b < j → A.fac d z (k + 2 ^ j) b = A.fac d z k b := fun j k b h => by
    simp only [Fr.fac, Nat.add_comm k, Nat.testBit_two_pow_add_gt h, Nat.add_mod_eq_add_mod_right k (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h.le) |>.trans (Nat.zero_mod _).symm), zero_add]
  have fa : ∀ j < 7, ∀ k < 2 ^ j, e.v ρ (vv xr j k) = A.fac d z k j ∧ (e.v ρ (vv xr j k) + e.v ρ (g xr j)) * SlotPrograms.fi k (e.v ρ (g tv j)) = A.fac d z (k + 2 ^ j) j := fun j a k b => by
    have : A.τ.getD ((j + 3) % 7) 0 = e.k (tw j) := by have : (j + 3) % 7 < 7 := by omega
                                                       simp only [τ, R, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some]; congr; omega
    rw [e.v_vv ρ xr a (b.trans_le (Nat.pow_le_pow_right (by omega) (show j ≤ 6 by omega))), ht j a, ← hx, g_R, if_pos a, v_ad2, v1, v_g, ← hr]
    simp only [Fr.fac, this, Nat.add_comm k, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow b, Nat.add_mod_left, Nat.mod_eq_of_lt b]; simp
  unfold psi; extract_lets M Q
  have st : ∀ j < 6, ∀ G : List E, ∑ k ∈ range (2 ^ j), e.v ρ (g (R (2 ^ j) fun k => dot ch [(g G k, vv xr j k), (g G (k + 2 ^ j), mu ch (ad [vv xr j k, g xr j]) (BlakeRowVerifier.fr L j (2 ^ j - 1 - k)))]) k) * ∏ i ∈ range j, A.fac d z k i = _ := fun j a G =>
    halve _ j (hf j) (fun k => e.v ρ (g G k)) _ fun k b => by
      rw [g_R, if_pos b, ← (fa j (by omega) k b).1, ← (fa j (by omega) k b).2]; simp only [v_dot, ps, List.map, List.sum_cons, List.sum_nil, v_mu, v_ad2, hL j a k b, v0, add_zero]
  have hQ : ∀ k < 128, e.v ρ (Q.getD k (E0, E0)).1 * e.v ρ (Q.getD k (E0, E0)).2 = (∏ j ∈ range (6 + A.LR), ((e.l ρ xi).getD j 0 + SlotPrograms.fi k ((e.l ρ p ++ d.u).getD j 0) + 1)) * A.fac d z k 6 := fun k m => by
    simp only [Q, R, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range m, Option.map_some, Option.getD_some]; simp only [← R.eq_1]
    generalize y : (_ :: _) ++ [_] = q; have ln : q.length = U.length + 2 := by simp [← y, R]
    have := e.v_red ρ ch U.length q (by omega); obtain ⟨a, b, s⟩ := List.length_eq_two.1 (show (red ch U.length q).length = 2 by omega)
    rw [s] at this ⊢; refine .trans (by simp [g, l]) (this.1.trans ?_)
    rw [← y, l, List.map_append, List.map_cons, List.prod_append, List.prod_cons, ← l, prod_R, e.v_PP ρ ch n xi m, prod_range_add, u]; congr 2
    · exact prod_congr rfl fun j a => by rw [v_g, v_g, List.getD_append _ _ _ _ (by simpa [l, n] using a)]
    · refine prod_congr rfl fun j a => ?_
      rw [v_ad3, v1, e.v_f63 ρ _ (by simp at a ⊢; omega), v_g, List.getD_append_right _ _ _ _ (by simp [l, n]), hu, ← e.v_g ρ U, add_comm 1, show 6 + j - (e.l ρ p).length = j by simp [l, n]]; rfl
    · simp only [List.map, List.prod_cons, List.prod_nil, mul_one]; split
      · exact (fa 6 (by omega) k (by omega)).1
      · have := (fa 6 (by omega) (k - 64) (by omega)).2; rw [show k - 64 + 2 ^ 6 = k by omega, SlotPrograms.fi, show 128 - (k - 64) = 192 - k by omega] at this; rw [v_mu, v_ad2, e.v_f63 ρ _ (by simp), ← this]; rfl
  simp only [List.foldl]; have s0 := st 0 (by omega); simp only [range_zero, prod_empty, mul_one, show range (2 ^ 0) = {0} from rfl, sum_singleton] at s0
  rw [s0, st 1 (by omega), st 2 (by omega), st 3 (by omega), st 4 (by omega), st 5 (by omega)]
  exact halve _ 6 (hf 6) _ _ fun k b => by rw [g_R, if_pos (show k < 64 from b), ← hQ k (by omega), ← hQ _ (by omega)]; simp only [v_dot, ps, List.map, List.sum_cons, List.sum_nil, v0, add_zero]; rfl
theorem pads {Msg Cell} (A : Fr F Msg Cell) (d : Co F) (k : 1 + 2 * A.LR ≤ A.m ∧ d.u.length = A.LR) (r : List F) (e2 : A.y d = List.replicate (1 + 2 * A.LR) 0 ++ r) (sz : (A.y d).length ≤ A.NS) (Y rw : ℕ → F) (rw' : ∀ i < A.w, rw i = d.be * eqT d.u i) :
    (((pw d.u ++ r).zipIdx 1).map fun x => x.1 * (Y ((A.NS - 1 - x.2) % A.m) * if x.2 < 1 + 2 * A.LR then 1 else if x.2 < A.m then d.u.prod else rw ((A.NS - 1 - x.2) / A.m))).sum =
      ∑ j ∈ range A.m, (d.be * ∑ i ∈ range A.w, eqT d.u i * (A.y d).getD (A.NS - 1 - (i * A.m + j)) 0 + A.e d j) * Y j := by
  have L : (0 :: pw d.u).length = 1 + 2 * A.LR := by rw [List.length_cons, pw_len, k.2, add_comm]
  obtain ⟨y, v⟩ : ∃ y, y = (0 :: pw d.u) ++ r := ⟨_, rfl⟩
  have hz : ∀ i, (0 :: pw d.u).getD i 0 = if i < 1 + 2 * A.LR then y.getD i 0 else 0 := fun i => by
    split; exacts [by rw [v, List.getD_append _ _ _ _ (by omega)], List.getD_eq_default _ _ (by omega)]
  have hy : ∀ i, (A.y d).getD i 0 = if i < 1 + 2 * A.LR then 0 else y.getD i 0 := fun i => by
    rw [e2]; split
    · rw [List.getD_append _ _ _ _ (by simpa)]; simp [*]
    · rw [v, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), L, List.length_replicate]
  have sz : y.length ≤ A.NS := by rw [e2, List.length_append, List.length_replicate] at sz; rw [v, List.length_append, L]; exact sz
  have ext : ∀ G : ℕ → F, (((pw d.u ++ r).zipIdx 1).map fun x => x.1 * G x.2).sum = ∑ i ∈ range (A.w + 1), ∑ j ∈ range A.m, y.getD (A.NS - 1 - (i * A.m + j)) 0 * G (A.NS - 1 - (i * A.m + j)) := fun G => by
    rw [← sum_grid _ _ fun n => y.getD (A.NS - 1 - n) 0 * G (A.NS - 1 - n)]
    refine .trans ?_ (.trans (sum_subset (range_subset_range.2 sz) fun i _ n => by rw [List.getD_eq_default _ _ (by simpa using n), zero_mul]) (sum_range_reflect (fun i => y.getD i 0 * G i) _).symm)
    rw [← sum_R, show R y.length (fun i => y.getD i 0 * G i) = y.zipIdx.map fun x => x.1 * G x.2 from List.ext_getElem (by simp [R]) fun i a _ => by simp [R] at a; simp [R, a], v]; simp
  rw [ext fun i => Y ((A.NS - 1 - i) % A.m) * if i < 1 + 2 * A.LR then 1 else if i < A.m then d.u.prod else rw ((A.NS - 1 - i) / A.m), sum_comm]
  refine sum_congr rfl fun j m => ?_
  have m := mem_range.1 m
  have n : A.NS = A.w * A.m + A.m := Nat.succ_mul ..
  have ix : ∀ i ≤ A.w, (A.NS - 1 - (A.NS - 1 - (i * A.m + j))) % A.m = j ∧ (A.NS - 1 - (A.NS - 1 - (i * A.m + j))) / A.m = i := fun i l => by
    have := Nat.mul_le_mul_right A.m l
    rw [show A.NS - 1 - (A.NS - 1 - (i * A.m + j)) = j + A.m * i by rw [mul_comm A.m]; omega, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt m, Nat.div_eq_of_lt m, zero_add]; exact ⟨rfl, rfl⟩
  rw [sum_range_succ, add_mul, mul_sum, sum_mul]; congr 1
  · refine sum_congr rfl fun i l => ?_
    have l := mem_range.1 l; have := Nat.mul_le_mul_right A.m (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this
    rw [(ix i l.le).1, (ix i l.le).2, hy, if_neg (by omega), if_neg (by omega), if_neg (by omega), rw' i l]; ring
  · rw [(ix _ le_rfl).1, show A.NS - 1 - (A.w * A.m + j) = A.m - 1 - j by omega, if_pos (show A.m - 1 - j < A.m by omega), Fr.e, hy, hz]; split <;> ring
end CompiledCircuits.BlakeRowVerifier.Emb
