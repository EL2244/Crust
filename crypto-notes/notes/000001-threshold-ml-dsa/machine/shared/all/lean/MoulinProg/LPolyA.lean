import MoulinProg.LFacts
/-! Products, weights, Fit and coefficients by position. -/
namespace Threshold.JPf
open MM Fields Lean.Grind Classical
open MM.Share (sym groups padv)
section
variable {F : Type} [Lean.Grind.Field F] {ι : Type}

theorem lp_lprod_range_succ (n : Nat) (f : Nat → F) : lprod (List.range (n + 1)) f = lprod (List.range n) f * f n := by
  rw [List.range_succ, lprod_append, lprod_cons, lprod_nil]; grind
theorem lp_map_pos [Inhabited ι] (G : List ι) : (List.range G.length).map (fun k => G[k]!) = G := by
  apply List.ext_getElem <;> simp
  intro i h; simp [h]
theorem lp_lprod_filter' (l : List ι) (q : ι → Bool) (f : ι → F) : lprod (l.filter q) f = lprod l fun a => if q a then f a else 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons]; split <;> simp only [lprod_cons, ih, *] <;> grind
theorem lp_pos_inj [Inhabited ι] {G : List ι} (h : G.Nodup) {j k : Nat} (hj : j < G.length) (hk : k < G.length) : G[j]! = G[k]! ↔ j = k := by
  rw [getElem!_pos G j hj, getElem!_pos G k hk]; exact List.getElem_inj h
theorem lp_pos_mem [Inhabited ι] {G : List ι} {k : Nat} (hk : k < G.length) : G[k]! ∈ G := by
  rw [getElem!_pos G k hk]; exact List.getElem_mem _
theorem lp_pos_take [Inhabited ι] {G : List ι} {k n : Nat} (hk : k < n) (hn : n ≤ G.length) : (G.take n)[k]! = G[k]! := by
  rw [getElem!_pos G k (by omega), getElem!_pos _ k (by simp; omega), List.getElem_take]
/-- The product over the positions below n but k. -/
def lp_off (n k : Nat) (f : Nat → F) : F := lprod (List.range n) fun j => if j = k then 1 else f j
theorem lp_off_succ (n k : Nat) (f : Nat → F) : lp_off (n + 1) k f = lp_off n k f * if n = k then 1 else f n := lp_lprod_range_succ ..
theorem lp_off_filter [Inhabited ι] [DecidableEq ι] {G : List ι} (h : G.Nodup) {k : Nat} (hk : k < G.length) (g : ι → F) :
    lprod (G.filter (· ≠ G[k]!)) g = lp_off G.length k fun j => g G[j]! := by
  rw [lp_lprod_filter']
  conv => lhs; arg 1; rw [← lp_map_pos G]
  rw [lprod_map]
  refine lprod_congr fun j hj => ?_
  have := lp_pos_inj h (List.mem_range.1 hj) hk
  by_cases e : j = k <;> simp_all
theorem lp_off_split {n k : Nat} (hk : k < n) (f : Nat → F) :
    lp_off n k f = lprod (List.range k) f * lprod (List.range' (k + 1) (n - (k + 1))) f := by
  have e : List.range n = List.range k ++ k :: List.range' (k + 1) (n - (k + 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - (k + 1), by omega⟩
    rw [← List.range'_succ, List.range_eq_range', List.range_eq_range', ← List.range'_append_1, show k + (m + 1) - (k + 1) = m by omega]
    simp
  rw [lp_off, e, lprod_append, lprod_cons, if_pos rfl, lprod_congr (g := f) fun j hj => if_neg (by have := List.mem_range.1 hj; omega),
    lprod_congr (l := List.range' ..) (g := f) fun j hj => if_neg (by have := List.mem_range'_1.1 hj; omega)]
  grind
theorem lp_off_inv {n k : Nat} {f : Nat → F} (h : ∀ j, j < n → j ≠ k → f j ≠ 0) : lp_off n k f ≠ 0 ∧ (lp_off n k f)⁻¹ = lp_off n k fun j => (f j)⁻¹ := by
  have e : lp_off n k f * lp_off n k (fun j => (f j)⁻¹) = 1 := by
    unfold lp_off; rw [← lprod_mul]
    refine lprod_eq_one fun j hj => ?_
    split
    · grind
    · exact Lean.Grind.Field.mul_inv_cancel (h j (List.mem_range.1 hj) ‹_›)
  have n0 : lp_off n k f ≠ 0 := fun z => by rw [z] at e; grind
  exact ⟨n0, by have := Lean.Grind.Field.mul_inv_cancel n0; grind⟩
theorem lp_off_mul (n k : Nat) (f g : Nat → F) : lp_off n k (fun j => f j * g j) = lp_off n k f * lp_off n k g := by
  unfold lp_off; rw [← lprod_mul]; exact lprod_congr fun j _ => by split <;> grind
theorem lp_off_root {n k : Nat} (hk : k < n) (f : Nat → F) : lprod (List.range n) f = f k * lp_off n k f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lp_lprod_range_succ, lp_off_succ]
    by_cases e : n = k
    · subst e; rw [if_pos rfl, lp_off, lprod_congr (f := fun j => if j = n then 1 else f j) (g := f) fun j hj => if_neg (by have := List.mem_range.1 hj; omega)]; grind
    · rw [if_neg e, ih (by omega)]; grind
theorem lp_off_isPoly {n k : Nat} (hk : k < n) (x : Nat → F) : IsPoly n fun z => lp_off n k fun j => z - x j := by
  have a := IsPoly.lprod_linear (l := (List.range n).filter (· ≠ k)) (g := fun j z => (z - x j) * 1) fun _ _ => IsPoly.linear _ _
  rw [length_filter_ne List.nodup_range (List.mem_range.2 hk), List.length_range] at a
  refine a.congr fun z => ?_
  rw [lp_lprod_filter']; exact lprod_congr fun j _ => by by_cases e : j = k <;> simp [e] <;> grind

variable [Inhabited ι] [DecidableEq ι] {pt : ι → F} {G : List ι}
theorem lp_lsum_pos (G : List ι) (f : ι → F) : lsum (List.range G.length) (fun k => f G[k]!) = lsum G f := by
  conv => rhs; rw [← lp_map_pos G]
  rw [lsum_map]
theorem lp_pt_ne (hG : Distinct pt G) {j k : Nat} (hj : j < G.length) (hk : k < G.length) (h : j ≠ k) : pt G[k]! - pt G[j]! ≠ 0 := fun e =>
  h ((lp_pos_inj hG.nodup hj hk).1 (hG.inj _ (lp_pos_mem hj) _ (lp_pos_mem hk) (by grind)))
theorem lp_cons_take (hG : Distinct pt G) {g : Nat} (hg : g < G.length) {v : ι → F} (h : Cons pt g G v) (y : F) :
    interp pt (G.take (g + 1)) v y = interp pt G v y := by
  obtain ⟨u, h1, h2⟩ := h
  rw [interp_congr (w := fun i => u (pt i)) fun i hi => h2 i (List.mem_of_mem_take hi), interp_congr (S := G) (w := fun i => u (pt i)) h2,
    interp_poly (hG.take _) h1 (by simp; omega), interp_poly hG h1 (by omega)]
theorem lp_cons_iff (hG : Distinct pt G) {g : Nat} (hg : g < G.length) (v : ι → F) :
    Cons pt g G v ↔ ∀ k, g + 1 ≤ k → k < G.length → interp pt (G.take (g + 1)) v (pt G[k]!) = v G[k]! := by
  refine ⟨fun h k _ hk => by rw [lp_cons_take hG hg h, interp_pt hG _ (lp_pos_mem hk)], fun h => ⟨interp pt (G.take (g + 1)) v, ?_, fun i hi => ?_⟩⟩
  · exact (interp_isPoly (pt := pt) (hG.take (g + 1)).nodup v).mono (by simp; omega)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    rw [← getElem!_pos G k hk]
    by_cases e : k < g + 1
    · rw [interp_pt (hG.take _) _ (by rw [← lp_pos_take e (by omega)]; exact lp_pos_mem (by simp; omega))]
    · exact (h k (by omega) hk).symm
theorem lp_coefs_eq {pt : E2E.Id → F} {G : List E2E.Id} (hG : Distinct pt G) {g : Nat} (hg : g < G.length) {v : E2E.Id → F} (h : Cons pt g G v)
    {u : Nat → F} (hu : ∀ (k : Nat) (z : F), k < g + 1 → lag pt (G.take (g + 1)) (G.take (g + 1))[k]! z =
      lsum (List.range (g + 1)) fun r => u ((g + 1) * r + k) * z ^ r) (r : Nat) (hr : r < g + 1) :
    lsum (List.range (g + 1)) (fun k => u ((g + 1) * r + k) * v (G.take (g + 1))[k]!) = E2E.coefs pt g G v r := by
  have ex : ∃ c : Nat → F, ∀ j ∈ G, v j = MM.lsum (List.range (g + 1)) fun r => c r * pt j ^ r := by
    obtain ⟨w, h1, h2⟩ := h
    obtain ⟨c, hc⟩ := h1.exists_coeffs
    exact ⟨c, fun j hj => (h2 j hj).trans (hc _)⟩
  have sp : ∀ j ∈ G, v j = MM.lsum (List.range (g + 1)) fun r => E2E.coefs pt g G v r * pt j ^ r := by
    unfold E2E.coefs; rw [dif_pos ex]; exact choose_spec ex
  have ln : (G.take (g + 1)).length = g + 1 := by simp; omega
  refine coeffs_eq_of_agree (c := fun r => lsum (List.range (g + 1)) fun k => u ((g + 1) * r + k) * v (G.take (g + 1))[k]!)
    (hG.take (g + 1)) (by rw [List.length_map]; omega) (fun z hz => ?_) r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
  rw [← sp j (List.mem_of_mem_take hj), ← interp_pt (hG.take (g + 1)) v hj, interp, ← lp_lsum_pos (G.take (g + 1)), ln,
    lsum_congr (g := fun r => lsum (List.range (g + 1)) fun k => u ((g + 1) * r + k) * pt j ^ r * v (G.take (g + 1))[k]!) fun r _ => by
      rw [← lsum_mul_right]; exact lsum_congr fun k _ => by grind, lsum_comm]
  exact lsum_congr fun k hk => by rw [hu k _ (List.mem_range.1 hk), lsum_mul_right]

/-- The coefficients of the product of z - x j over j < n, and the steps of the division by z - a. -/
def lp_mp (x : Nat → F) : Nat → Nat → F
  | 0, r => if r = 0 then 1 else 0
  | n + 1, r => (if r = 0 then 0 else lp_mp x n (r - 1)) - x n * lp_mp x n r
def lp_hor (z : F) (c : Nat → F) : Nat → F
  | 0 => 0
  | u + 1 => c u + z * lp_hor z c u
omit [Inhabited ι] [DecidableEq ι] in
theorem lp_mp_zero (x : Nat → F) (n r : Nat) (h : n < r) : lp_mp x n r = 0 := by
  induction n generalizing r with
  | zero => rw [lp_mp, if_neg (by omega)]
  | succ n ih => rw [lp_mp, if_neg (by omega), ih _ (by omega), ih _ (by omega)]; grind
theorem lp_mp_sum (x : Nat → F) (n : Nat) (z : F) : lsum (List.range (n + 1)) (fun r => lp_mp x n r * z ^ r) = lprod (List.range n) fun j => z - x j := by
  induction n with
  | zero => simp only [List.range_succ, List.range_zero, List.nil_append, lsum_cons, lsum_nil, lprod_nil, lp_mp]; grind
  | succ n ih =>
    rw [lp_lprod_range_succ, ← ih, lsum_congr (g := fun r => (if r = 0 then 0 else lp_mp x n (r - 1)) * z ^ r - x n * (lp_mp x n r * z ^ r))
      fun r _ => by rw [lp_mp]; grind, lsum_sub, lsum_mul_left, lsum_range_succ' (n + 1), lsum_range_succ (n + 1), lp_mp_zero x n (n + 1) (by omega),
      lsum_congr (f := fun k => (if k + 1 = 0 then 0 else lp_mp x n (k + 1 - 1)) * z ^ (k + 1)) (g := fun r => z * (lp_mp x n r * z ^ r))
        fun r _ => by rw [if_neg (by omega), Nat.add_sub_cancel, Semiring.pow_succ]; grind, lsum_mul_left]
    simp only [if_true]; grind
theorem lp_hor_sum (z : F) (c : Nat → F) (u : Nat) : lp_hor z c u = lsum (List.range u) fun r => c (u - 1 - r) * z ^ r := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [lp_hor, ih, lsum_range_succ', ← lsum_mul_left, lsum_congr (f := fun k => c (u + 1 - 1 - (k + 1)) * z ^ (k + 1))
      (g := fun r => z * (c (u - 1 - r) * z ^ r)) fun r _ => by rw [show u + 1 - 1 - (r + 1) = u - 1 - r by omega, Semiring.pow_succ]; grind]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]; grind
theorem lp_hor_div (z a : F) (c : Nat → F) (u : Nat) : lp_hor z c (u + 1) = (z - a) * lp_hor z (fun v => lp_hor a c (v + 1)) u + lp_hor a c (u + 1) := by
  induction u with
  | zero => simp only [lp_hor]; grind
  | succ u ih => rw [lp_hor, ih]; simp only [lp_hor]; grind
theorem lp_hor_mp (x : Nat → F) (n : Nat) (z : F) : lp_hor z (fun u => lp_mp x n (n - u)) (n + 1) = lprod (List.range n) fun j => z - x j := by
  rw [lp_hor_sum, ← lp_mp_sum]
  exact lsum_congr fun r hr => by have := List.mem_range.1 hr; rw [show n - (n + 1 - 1 - r) = r by omega]
end

/-- The quotient of the product by z - x k. -/
theorem lp_div_eq {p : Nat} [FermatPrime p] (x : Nat → Zp p) {n k : Nat} (hk : k < n) (hn : n < p) (z : Zp p) :
    lsum (List.range n) (fun r => lp_hor (x k) (fun u => lp_mp x n (n - u)) (n - r) * z ^ r) = lp_off n k fun j => z - x j := by
  have d : Distinct (nat : Nat → Zp p) (List.range (n + 1)) := distinct_nat List.nodup_range fun i hi => by have := List.mem_range.1 hi; omega
  have len : n ≤ (((List.range (n + 1)).map (nat : Nat → Zp p)).erase (x k)).length := by
    rw [List.length_erase]; split <;> simp
  refine (IsPoly.of_coeffs n _).eq_of_agree (lp_off_isPoly hk x) (List.Nodup.erase _ d) len (fun y hy => ?_) z
  have ne : y ≠ x k := ((List.Nodup.mem_erase_iff d).1 hy).1
  have a := lp_hor_div y (x k) (fun u => lp_mp x n (n - u)) n
  rw [lp_hor_mp, lp_hor_mp, lp_off_root hk, lp_off_root hk, lp_hor_sum] at a
  rw [lsum_congr (g := fun r => lp_hor (x k) (fun u => lp_mp x n (n - u)) (n - 1 - r + 1) * y ^ r) fun r hr => by
    have := List.mem_range.1 hr; rw [show n - 1 - r + 1 = n - r by omega]]
  have : y - x k ≠ 0 := by grind
  grind
theorem lp_sym_eq {F : Type} [Lean.Grind.Field F] {g n t m : Nat} (f : Nat → F) (y : F) (h1 : m ≤ g + 1) (h2 : (g + 1) * t + m ≤ n)
    (h3 : m = g + 1 ∨ (g + 1) * t + m = n) : lsum (List.range m) (fun k => y ^ k * f ((g + 1) * t + 1 * k)) = sym g n f t y := by
  rw [sym, lsum_subset (l := List.range (g + 1)) (m := List.range m) List.nodup_range List.nodup_range (fun k hk => by simp at hk ⊢; omega)
    fun k h1 h2 => by simp at h1 h2; simp only [padv]; rw [if_neg (by omega)]; grind]
  exact lsum_congr fun k hk => by have := List.mem_range.1 hk; simp only [padv]; rw [if_pos (by omega), Nat.one_mul]; grind
end Threshold.JPf
