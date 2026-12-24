import Ml87.Fips204.Proof.Base
-- A copy of `Fips204.Proof.Ntt` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Algorithms 41 to 48 are the transform of Fips204.Proof.RingSpec and the ring's products -/
namespace Fips204
open Finset Common
variable {n k l : ℕ}

theorem bitRev8_eq : ∀ m < 256, bitRev8 m = Ntt.brv m := by decide +kernel
theorem zetas_eq {m : ℕ} (h : m < 256) : at' zetas m = Ntt.zetas m := by
  rw [at', zetas, Vector.getElem?_eq_getElem h, Vector.getElem_ofFn, Option.getD_some, bitRev8_eq m h, Ntt.zetas]
/-! ## The loops of Algorithms 41 and 42, as layers of butterflies -/
theorem at_set (w : Rq) (i x : ℕ) (v : Fq) (h : i < 256) : at' (w.setIfInBounds i v) x = if x = i then v else at' w x := by
  simp only [at', Vector.getElem?_setIfInBounds]
  by_cases e : x = i
  · simp [e, h]
  · simp [e, Ne.symm e]
theorem at_get (w : Rq) (k : Fin 256) : at' w k = w.get k := by simp [at']; rfl
/-- f puts a at place j and c at place j + len, both from the two values there. -/
def Pair (len : ℕ) (f : Rq → ℕ → Rq) (a c : Fq → Fq → Fq) : Prop := ∀ w j x, j + len < 256 → at' (f w j) x =
  if x = j then a (at' w j) (at' w (j + len)) else if x = j + len then c (at' w j) (at' w (j + len)) else at' w x
theorem block {len : ℕ} {f a c} (hf : Pair len f a c) (w : Rq) (s : ℕ) (hs : s + 2 * len ≤ 256) (n : ℕ) (hn : n ≤ len) (x : ℕ) :
    at' ((List.range' s n).foldl f w) x = if s ≤ x ∧ x < s + n then a (at' w x) (at' w (x + len))
      else if s + len ≤ x ∧ x < s + len + n then c (at' w (x - len)) (at' w x) else at' w x := by
  induction n generalizing x with
  | zero => rw [if_neg (by omega), if_neg (by omega)]; rfl
  | succ n ih =>
    have ih := ih (by omega)
    have p1 := ih (s + n)
    have p2 := ih (s + n + len)
    rw [if_neg (by omega), if_neg (by omega)] at p1 p2
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, hf _ _ _ (by omega), p1, p2, ih x]
    by_cases e : x = s + n
    · rw [if_pos e, if_pos (by omega), e]
    by_cases e' : x = s + n + len
    · rw [if_neg e, if_pos e', if_neg (by omega), if_pos (by omega), e', Nat.add_sub_cancel]
    rw [if_neg e, if_neg e']
    exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
def layer (f : ℕ → ℕ → Rq → ℕ → Rq) (next : ℕ → ℕ) (len n : ℕ) (s : Rq × ℕ) : Rq × ℕ :=
  (List.range' 0 n (2 * len)).foldl (fun s start => ((List.range' start len).foldl (f len (next s.2)) s.1, next s.2)) s
theorem layer_spec {f next} {len : ℕ} (h : len ∈ Ntt.lens) {a c : ℕ → Fq → Fq → Fq} (hf : ∀ m, Pair len (f len m) (a m) (c m))
    (w : Rq) (m : ℕ) (n : ℕ) (hn : n ≤ 128 / len) : (layer f next len n (w, m)).2 = next^[n] m ∧ ∀ x, at' (layer f next len n (w, m)).1 x =
      if x < 2 * len * n then if x % (2 * len) < len then a (next^[x / (2 * len) + 1] m) (at' w x) (at' w (x + len))
        else c (next^[x / (2 * len) + 1] m) (at' w (x - len)) (at' w x) else at' w x := by
  induction n with
  | zero => exact ⟨rfl, fun x => by rw [if_neg (by omega)]; rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have e : layer f next len (n + 1) (w, m) = ((List.range' (2 * len * n) len).foldl (f len (next (layer f next len n (w, m)).2))
        (layer f next len n (w, m)).1, next (layer f next len n (w, m)).2) := by
      rw [layer, List.range'_concat, List.foldl_append, Nat.zero_add]; rfl
    have key : 2 * len * n + 2 * len ≤ 256 ∧ ∀ x, 2 * len * n ≤ x → x < 2 * len * (n + 1) → x / (2 * len) = n ∧
        (x % (2 * len) < len ↔ x < 2 * len * n + len) := by
      rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, fun x _ _ => by omega⟩
    have m1 : 2 * len * (n + 1) = 2 * len * n + 2 * len := Nat.mul_succ ..
    rw [e, i1, ← Function.iterate_succ_apply' next]
    refine ⟨rfl, fun x => ?_⟩
    rw [block (hf _) _ _ key.1 len le_rfl]
    by_cases lo : x < 2 * len * n
    · rw [if_neg (by omega), if_neg (by omega), i2, if_pos lo, if_pos (show x < 2 * len * (n + 1) by omega)]
    by_cases hi : x < 2 * len * (n + 1)
    · obtain ⟨k1, k2⟩ := key.2 x (by omega) hi
      rw [if_pos hi, k1]
      by_cases y : x < 2 * len * n + len
      · rw [if_pos (by omega), if_pos (k2.2 y), i2, i2, if_neg lo, if_neg (by omega)]
      · rw [if_neg (by omega), if_pos (by omega), if_neg (mt k2.1 y), i2, i2, if_neg lo, if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), i2, if_neg lo, if_neg hi]
def up (len m : ℕ) (w : Rq) (j : ℕ) : Rq :=
  let t := at' zetas m * at' w (j + len); let w := w.setIfInBounds (j + len) (at' w j - t); w.setIfInBounds j (at' w j + t)
def down (len m : ℕ) (w : Rq) (j : ℕ) : Rq :=
  let t := at' w j; let w := w.setIfInBounds j (t + at' w (j + len)); let w := w.setIfInBounds (j + len) (t - at' w (j + len))
  w.setIfInBounds (j + len) (-at' zetas m * at' w (j + len))
theorem ntt_layers (w : Rq) :
    ntt w = ([128, 64, 32, 16, 8, 4, 2, 1].foldl (fun s len => layer up (· + 1) len (128 / len) s) (w, 0)).1 := by
  (rewrite [ntt_fun]; beta_reduce)
  simp only [Id.run, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl]
  rfl
theorem intt_layers (w : Rq) : intt w =
    ([1, 2, 4, 8, 16, 32, 64, 128].foldl (fun s len => layer down (· - 1) len (128 / len) s) (w, 256)).1.map (8347681 * ·) := by
  (rewrite [intt_fun]; beta_reduce)
  simp only [Id.run, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl]
  rfl
theorem iter_up (n m : ℕ) : (· + 1)^[n] m = m + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
theorem iter_down (n m : ℕ) : (· - 1)^[n] m = m - n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
theorem layer_up {len : ℕ} (h : len ∈ Ntt.lens) (s : Rq × ℕ) (hm : s.2 + 1 = 128 / len) :
    (layer up (· + 1) len (128 / len) s).2 + 1 = 256 / len ∧
    ∀ i < 256, Ntt.blockEval len (at' (layer up (· + 1) len (128 / len) s).1) i = Ntt.blockEval (2 * len) (at' s.1) i := by
  have pos : 0 < len := by rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨a, b⟩ := layer_spec (f := up) (next := (· + 1)) h (a := fun m x y => x + at' zetas m * y) (c := fun m x y => x - at' zetas m * y)
    (fun m w j x hj => by
      rw [up, at_set _ _ _ _ (by omega), at_set _ _ _ _ hj, at_set _ _ _ _ hj, if_neg (show ¬ j = j + len by omega)]) s.1 s.2 _ le_rfl
  refine ⟨by rw [show layer up _ len _ s = layer up _ len _ (s.1, s.2) from rfl, a, iter_up]
             rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, fun i hi => ?_⟩
  rw [← Ntt.blockEval_fwd h _ hi]
  refine Ntt.blockEval_congr (List.mem_cons_of_mem _ h) (fun x hx => ?_) hi
  have k : x < 2 * len * (128 / len) ∧ s.2 + (x / (2 * len) + 1) = 128 / len + x / (2 * len) ∧ 128 / len + x / (2 * len) < 256 := by
    rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [show layer up _ len _ s = layer up _ len _ (s.1, s.2) from rfl, b, if_pos k.1, iter_up, k.2.1, zetas_eq k.2.2, Ntt.fwd]
theorem layer_down {len : ℕ} (h : len ∈ Ntt.lens) (s : Rq × ℕ) (hm : s.2 = 256 / len) :
    (layer down (· - 1) len (128 / len) s).2 = 128 / len ∧
    ∀ i < 256, Ntt.blockEval (2 * len) (at' (layer down (· - 1) len (128 / len) s).1) i = 2 * Ntt.blockEval len (at' s.1) i := by
  have pos : 0 < len := by rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨a, b⟩ := layer_spec (f := down) (next := (· - 1)) h (a := fun _ x y => x + y) (c := fun m x y => -at' zetas m * (x - y))
    (fun m w j x hj => by
      have hj' : j < 256 := by omega
      have ne : ¬ j + len = j := by omega
      simp only [down, at_set _ _ _ _ hj, at_set _ _ _ _ hj', if_neg ne, if_true]
      by_cases e : x = j
      · rw [if_neg (by omega), if_neg (by omega), if_pos e, if_pos e]
      · by_cases e' : x = j + len <;> simp only [e, e', ne, if_true, if_false]) s.1 s.2 _ le_rfl
  refine ⟨by rw [show layer down _ len _ s = layer down _ len _ (s.1, s.2) from rfl, a, iter_down]
             rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, fun i hi => ?_⟩
  rw [← Ntt.blockEval_inv h _ hi]
  refine Ntt.blockEval_congr (s := 2 * len) (by rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun x hx => ?_) hi
  have k : x < 2 * len * (128 / len) ∧ s.2 - (x / (2 * len) + 1) = 256 / len - 1 - x / (2 * len) ∧ 256 / len - 1 - x / (2 * len) < 256 := by
    rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [show layer down _ len _ s = layer down _ len _ (s.1, s.2) from rfl, b, if_pos k.1, iter_down, k.2.1, zetas_eq k.2.2, Ntt.inv]
theorem get_ext {α : Type} {v w : Vector α n} (h : v.get = w.get) : v = w := Vector.ext fun i hi => congrFun h ⟨i, hi⟩

theorem ntt_get (w : Rq) : (ntt w).get = Ntt.ntt w.get := by
  funext i
  obtain ⟨m1, e1⟩ := layer_up (len := 128) (by decide) (w, 0) rfl
  obtain ⟨m2, e2⟩ := layer_up (len := 64) (by decide) _ m1
  obtain ⟨m3, e3⟩ := layer_up (len := 32) (by decide) _ m2
  obtain ⟨m4, e4⟩ := layer_up (len := 16) (by decide) _ m3
  obtain ⟨m5, e5⟩ := layer_up (len := 8) (by decide) _ m4
  obtain ⟨m6, e6⟩ := layer_up (len := 4) (by decide) _ m5
  obtain ⟨m7, e7⟩ := layer_up (len := 2) (by decide) _ m6
  obtain ⟨-, e8⟩ := layer_up (len := 1) (by decide) _ m7
  have hi := i.isLt
  rw [ntt_layers, ← at_get, ← Ntt.blockEval_one (at' _)]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [e8 i hi, e7 i hi, e6 i hi, e5 i hi, e4 i hi, e3 i hi, e2 i hi, e1 i hi, Ntt.blockEval_all]
  simp only [at_get]
theorem intt_get (w : Rq) : (intt w).get = Ntt.intt w.get := by
  obtain ⟨m1, e1⟩ := layer_down (len := 1) (by decide) (w, 256) rfl
  obtain ⟨m2, e2⟩ := layer_down (len := 2) (by decide) _ m1
  obtain ⟨m3, e3⟩ := layer_down (len := 4) (by decide) _ m2
  obtain ⟨m4, e4⟩ := layer_down (len := 8) (by decide) _ m3
  obtain ⟨m5, e5⟩ := layer_down (len := 16) (by decide) _ m4
  obtain ⟨m6, e6⟩ := layer_down (len := 32) (by decide) _ m5
  obtain ⟨m7, e7⟩ := layer_down (len := 64) (by decide) _ m6
  obtain ⟨-, e8⟩ := layer_down (len := 128) (by decide) _ m7
  rw [intt_layers]
  simp only [List.foldl_cons, List.foldl_nil]
  have g (u : Rq) : (u.map (8347681 * ·)).get = fun k : Fin 256 => 8347681 * at' u k :=
    funext fun k => by rw [at_get]; exact Vector.getElem_map ..
  rw [g]
  refine Ntt.intt_of_blocks (c := 256) (fun i => ?_) (by decide +kernel)
  have hi := i.isLt
  refine (e8 i hi).trans ?_
  rw [e7 i hi, e6 i hi, e5 i hi, e4 i hi, e3 i hi, e2 i hi, e1 i hi, Ntt.blockEval_one, at_get]
  ring
theorem multiplyNTT_get (a c : Rq) : (multiplyNTT a c).get = a.get * c.get :=
  multiplyNTT_form a c ▸ funext fun _ => Vector.getElem_zipWith ..
theorem matrixVectorNTT_get (M : Vector (Vector Rq l) k) (v : Vector Rq l) (i : Fin k) :
    (matrixVectorNTT M v)[i].get = ∑ j : Fin l, M[i][j].get * v[j].get := by
  have fold (u : List Rq) (z : Rq) : (u.foldl addNTT z).get = z.get + (u.map Vector.get).sum := by
    induction u generalizing z with
    | nil => simp
    | cons a u ih =>
      have e : (addNTT z a).get = z.get + a.get := addNTT_form z a ▸ funext fun _ => Vector.getElem_zipWith ..
      rw [List.foldl_cons, ih, e, List.map_cons, List.sum_cons, add_assoc]
  have z : (Vector.replicate 256 (0 : Fq)).get = 0 := funext fun _ => Vector.getElem_replicate ..
  have e : (Vector.zipWith multiplyNTT M[i] v).toList.map Vector.get = List.ofFn fun j : Fin l => M[i][j].get * v[j].get :=
    List.ext_getElem (by simp) fun j _ _ => by simp [multiplyNTT_get]
  simp only [matrixVectorNTT, Fin.getElem_fin, Vector.getElem_map] at e ⊢
  rw [← Vector.foldl_toList, fold, z, zero_add, e, List.sum_ofFn]
theorem ntt_sum (f : Fin l → Fin 256 → Fq) : Ntt.ntt (∑ j, f j) = ∑ j, Ntt.ntt (f j) := by
  funext i
  simp only [Ntt.ntt, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm
/-- NTT^-1(c^ o v^) is the product of c with each element of v. -/
theorem scaled (c : R) (v : Vector Rq n) : flat ((scalarVectorNTT (ntt (toRq c)) (v.map ntt)).map intt) = scale c.get (flat v) := by
  funext x
  have e : ((scalarVectorNTT (ntt (toRq c)) (v.map ntt)).map intt)[x.divNat].get = ringMul (toRq c).get (flat v) x.divNat := by
    simp only [scalarVectorNTT, Fin.getElem_fin, Vector.getElem_map]
    rw [intt_get, multiplyNTT_get, ntt_get, ntt_get]
    exact Ntt.intt_eq (by rw [Ntt.carries, elt_flat]; rfl)
  have t : (toRq c).get = fun k => ((c.get k : ℤ) : Fq) := funext fun _ => Vector.getElem_map ..
  exact (congrFun e x.modNat).trans (by rw [t]; rfl)
/-- NTT^-1(A^ o NTT(v)) is the product with the matrix whose transforms A^ holds. -/
theorem applied (A : Vector (Vector Rq l) k) (v : Vector Rq l) : flat ((matrixVectorNTT A (v.map ntt)).map intt) =
    fun c => ∑ j : Fin l, ringMul (Ntt.intt A[c.divNat][j].get) (flat v) j c.modNat := by
  funext x
  have e : ((matrixVectorNTT A (v.map ntt)).map intt)[x.divNat].get = ∑ j : Fin l, ringMul (Ntt.intt A[x.divNat][j].get) (flat v) j := by
    have := matrixVectorNTT_get A (v.map ntt) x.divNat
    simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢
    rw [intt_get, this]
    refine Ntt.intt_eq ?_
    rw [ntt_sum]
    exact sum_congr rfl fun j _ => by rw [Ntt.carries, Ntt.ntt_intt, elt_flat, ntt_get]; rfl
  exact (congrFun e x.modNat).trans (Finset.sum_apply ..)
/-- NTT^-1 is additive, as line 9 of Algorithm 8 needs. -/
theorem intt_sub (v w : Vector Rq n) : (sub v w).map intt = sub (v.map intt) (w.map intt) := by
  refine Vector.ext fun i hi => get_ext ?_
  have s (a c : Rq) : (Vector.zipWith (· - ·) a c).get = a.get - c.get := funext fun _ => Vector.getElem_zipWith ..
  simp only [sub, Vector.getElem_map, Vector.getElem_zipWith]
  rw [intt_get, s, s, intt_get, intt_get]
  refine Ntt.intt_eq (funext fun k => ?_)
  have (a c : Fin 256 → Fq) : Ntt.ntt (a - c) k = Ntt.ntt a k - Ntt.ntt c k := by simp [Ntt.ntt, sub_mul]
  rw [this, Ntt.ntt_intt, Ntt.ntt_intt]; rfl
end Fips204
