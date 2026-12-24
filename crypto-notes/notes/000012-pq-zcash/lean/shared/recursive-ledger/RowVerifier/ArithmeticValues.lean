import RowVerifier.RowTestSpec
import LedgerRules.LimbHomomorphism
/-! Values of the arithmetic on terms. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms
variable {F : Type} [Field F] [CharP F 2] (e : Emb F) (ρ : Env)
def Emb.t (x : Tm) : F := e.φ (x.v ρ)
def Emb.l (x : List E) : List F := x.map (e.v ρ)
theorem two : (2 : F) = 0 := CharTwo.two_eq_zero
theorem isC_eq {c t} (h : isC c t = true) : t = C c := by unfold isC at h; split at h; simp at h; subst h; rfl; cases h
namespace Emb
theorem φ0 : e.φ 0 = 0 := by have := e.xor 0 0; rw [BitVec.xor_self] at this; exact this.trans (CharTwo.add_self_eq_zero _)
theorem φ0' : e.φ 0#64 = 0 := e.φ0
omit [CharP F 2] in theorem tC (c) : e.t ρ (C c) = e.φ c := rfl
omit [CharP F 2] in theorem v_eq (x : E) : e.v ρ x = e.t ρ x.1 + e.t ρ x.2 * e.z := rfl
@[simp] theorem tZ : e.t ρ Z = 0 := e.φ0
@[simp] theorem v0 : e.v ρ E0 = 0 := by simp [v_eq, E0]
@[simp] theorem v1 : e.v ρ E1 = 1 := by simp only [v_eq, E1, tZ, tC, e.one]; ring
theorem t_xor (l : List Tm) : e.t ρ (ap .xor l) = (l.map (e.t ρ)).sum := by
  simp only [t, v_ap, sem, List.getD_cons_zero]; induction l with | nil => exact e.φ0 | cons a l ih => simp only [List.map_cons, List.foldr_cons, e.xor, ih, List.sum_cons]; rfl
theorem tX (l : List Tm) : e.t ρ (X l) = (l.map (e.t ρ)).sum := by
  have : ((l.filter (!isC 0 ·)).map (e.t ρ)).sum = (l.map (e.t ρ)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : isC 0 a = true
                     · rw [List.filter_cons_of_neg (by simpa), ih, isC_eq h, List.map_cons, List.sum_cons, tC, φ0, zero_add]
                     · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
  rw [← this]; unfold X; split
  · next h => rw [h]; simp
  · next h => rw [h]; simp
  · exact e.t_xor ρ _
theorem tS (c a) : e.t ρ (S c a) = e.φ c * e.t ρ a := by
  unfold S; split_ifs with h k j
  · rcases h with rfl | h; rw [φ0]; simp; rw [isC_eq h, tC, φ0]; simp
  · rw [k, e.one, one_mul]
  · rw [isC_eq j, tC, tC, e.one, mul_one]
  · simp only [t, v_ap, sem, List.map_cons, List.getD_cons_zero, e.mul, mul_comm]
theorem v_ad (l : List E) : e.v ρ (ad l) = (e.l ρ l).sum := by
  simp only [v_eq, ad, tX, Emb.l]; induction l with | nil => simp | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih, v_eq]; ring
theorem v_ad2 (a b) : e.v ρ (ad [a, b]) = e.v ρ a + e.v ρ b := by simp [v_ad, l]
theorem v_ez (x) : e.v ρ (ez x) = e.v ρ x * e.z := by simp only [v_eq, ez, tX, tS, List.map, List.sum_cons, List.sum_nil]; linear_combination (-e.t ρ x.2) * e.zz
theorem v_cm (c x) : e.v ρ (cm c x) = e.k c * e.v ρ x := by have := e.v_ez ρ x; simp only [v_eq, cm, tX, tS, List.map, List.sum_cons, List.sum_nil, k] at *; linear_combination e.φ c.2 * this
theorem k0 (c) : e.k (c, 0) = e.φ c := by simp only [k, φ0]; ring
def ps (p : List (E × E)) : F := (p.map fun x => e.v ρ x.1 * e.v ρ x.2).sum
theorem t_dot {α} (f : α → List Tm) (y : α → F) (h : ∀ x l, e.φ (dotK ((f x).map (·.v ρ) ++ l)) = y x + e.φ (dotK l)) (q : List α) (c) : e.t ρ (ap .dot (q.flatMap f ++ [c])) = (q.map y).sum + e.t ρ c := by
  simp only [t, v_ap, sem, List.getD_cons_zero]; induction q with | nil => simp [dotK] | cons a q ih => simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons, List.sum_cons] at *; rw [h, ih, add_assoc]
theorem t_dk (s q c) : e.t ρ (dk s q c) = (q.map fun x => e.t ρ x.1.1 * e.t ρ (s x.2)).sum + e.t ρ c := by
  unfold dk; split
  · next h => simp only [Bool.and_eq_true, List.all_eq_true] at h; rw [isC_eq h.1, tC, φ0, tZ, List.sum_eq_zero, add_zero]; simp only [List.mem_map]; rintro _ ⟨x, m, rfl⟩; rw [isC_eq (h.2 x m), tC, φ0, mul_zero]
  · exact e.t_dot ρ _ _ (fun x l => by simp only [List.map, List.cons_append, List.nil_append, dotK, e.xor, e.mul, t]) ..
theorem t_de (s q c) : e.t ρ (de s q c) = (q.map fun x => e.t ρ x.1.1 * e.t ρ (s x.2) + e.t ρ x.1.2 * e.t ρ (s (ez x.2))).sum + e.t ρ c :=
  e.t_dot ρ _ _ (fun x l => by simp only [List.map, List.cons_append, List.nil_append, dotK, e.xor, e.mul, t, add_assoc]) ..
def v3 (f : Tm × Tm × Tm) : F := e.t ρ f.1 + e.t ρ f.2.1 * e.z + e.t ρ f.2.2 * (e.z * e.z)
theorem v_fold (f) : e.v ρ (fold3 f) = e.v3 ρ f := by simp only [v_eq, fold3, v3, tX, tS, List.map, List.sum_cons, List.sum_nil, e.zz]; ring
theorem v_grp (ch o f q) : e.v3 ρ (grp ch o f q) = e.ps ρ q + e.v3 ρ f := by
  unfold grp; dsimp only; split
  · simp only [v3, t, v_out, sem, List.getD_cons_zero, List.getD_cons_succ, ps]; clear * -
    induction q with
    | nil => simp [dotF]
    | cons a q ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons, dotF, fadd, fmul, e.xor, e.mul, show e.φ (Z.v ρ) = 0 from e.φ0, v_eq, t] at *
      linear_combination ih
  · rw [← e.v_fold ρ f, v3, t_de, t_de, tZ, v_eq, ps]; clear * -
    induction q with
    | nil => simp
    | cons a q ih => have := e.v_ez ρ a.2; simp only [List.map_cons, List.sum_cons, v_eq] at *; linear_combination ih + e.t ρ a.1.2 * this
omit [CharP F 2] in
theorem cut_fold {α σ} (v : σ → F) (y : α → F) (P : α → Prop) (f : σ → List α → σ) (h : ∀ s q, (∀ x ∈ q, P x) → v (f s q) = (q.map y).sum + v s) : ∀ n (l : List α) s, l.length ≤ n → (∀ x ∈ l, P x) → v ((cut 8 n l).foldl f s) = (l.map y).sum + v s
  | 0, l, s, a, _ => by cases List.length_eq_zero_iff.1 (Nat.le_zero.1 a); simp [cut]
  | n + 1, [], s, _, _ => by simp [cut]
  | n + 1, a :: l, s, b, p => by
    rw [cut, List.foldl_cons, cut_fold v y P f h n _ _ (by simp at b ⊢; omega) fun x m => p x (List.mem_of_mem_drop m), h _ _ fun x m => p x (List.mem_of_mem_take m)]
    conv_rhs => rw [← List.take_append_drop 8 (a :: l), List.map_append, List.sum_append]
    ring
theorem is1_v {x} (h : is1 x = true) : e.v ρ x = 1 := by simp only [is1, Bool.and_eq_true] at h; rw [v_eq, isC_eq h.1, isC_eq h.2]; exact e.v1 ρ
theorem is0_v {x} (h : is0 x = true) : e.v ρ x = 0 := by simp only [is0, Bool.and_eq_true] at h; rw [v_eq, isC_eq h.1, isC_eq h.2]; exact e.v0 ρ
variable (ch : Tm → Bool)
theorem v_dot (p c) : e.v ρ (dot ch p c) = e.ps ρ p + e.v ρ c := by
  unfold dot; dsimp only
  rw [v_fold, cut_fold (e.v3 ρ) _ (fun _ => True) _ (fun s q _ => e.v_grp ρ ch _ s q) _ _ _ le_rfl (by simp), v3, tZ, zero_mul, add_zero, ← v_eq,
    cut_fold (e.v ρ) (fun x : E × E => e.v ρ x.1 * e.v ρ x.2) (fun x => isC 0 x.1.2 = true) _ (fun s q h => by
      simp only [v_eq, t_dk]; induction q with
      | nil => simp
      | cons a q ih => have := ih fun x m => h x (.tail _ m); simp only [List.map_cons, List.sum_cons]; rw [isC_eq (h a (.head _)), tC, φ0]; linear_combination this) _ _ _ le_rfl (fun x m => (List.mem_filter.1 m).2)]
  unfold ps; induction p generalizing c with
  | nil => simp
  | cons a p ih =>
    have := ih (if is1 a.1 then ad [c, a.2] else if is1 a.2 then ad [c, a.1] else c)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h1 : is1 a.1 = true; · simp only [h1, if_true, v_ad2, e.is1_v ρ h1, Bool.true_or, Bool.not_true, Bool.false_eq_true, if_false] at *; linear_combination this
    by_cases h2 : is1 a.2 = true; · simp only [h1, h2, if_true, v_ad2, e.is1_v ρ h2, Bool.true_or, Bool.or_true, Bool.not_true, Bool.false_eq_true, if_false] at *; linear_combination this
    by_cases h3 : is0 a.1 = true; · simp only [h1, h2, h3, e.is0_v ρ h3, Bool.true_or, Bool.or_true, Bool.not_true, Bool.false_eq_true, if_false] at *; linear_combination this
    by_cases h4 : is0 a.2 = true; · simp only [h1, h2, h4, e.is0_v ρ h4, Bool.or_true, Bool.not_true, Bool.false_eq_true, if_false] at *; linear_combination this
    simp only [h1, h2, h3, h4, Bool.or_false, Bool.not_false, if_true, Bool.false_eq_true, if_false, List.filter_cons] at *
    cases isC 0 a.1.2 <;> simp only [Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons] <;> linear_combination this
theorem v_mu (a b) : e.v ρ (mu ch a b) = e.v ρ a * e.v ρ b := by simp [mu, v_dot, ps]
theorem v_g (l i) : e.v ρ (g l i) = (e.l ρ l).getD i 0 := by simp only [g, Emb.l, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp
theorem k_kk (a b) : e.k (kk a b) = e.k a * e.k b := by simp only [k, kk, e.xor, e.mul]; linear_combination (-e.φ a.2 * e.φ b.2) * e.zz + e.φ a.1 * e.φ b.1 * e.z * two (F := F)
theorem k_fr (a) : ∀ n, e.k (frK n a) = e.k a ^ 2 ^ n | 0 => by simp [frK] | n + 1 => by simp only [frK, k_kk, k_fr a n, pow_succ, pow_mul]; ring
omit [CharP F 2] in
theorem per {x : F} {n} (h : x ^ 2 ^ n = x) (k) : x ^ 2 ^ (k % n) = x ^ 2 ^ k := by
  have : ∀ j, x ^ 2 ^ (n * j) = x := fun j => by induction j with | zero => simp | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, this]
theorem v_cj (x n) : e.v ρ (cj x n) = e.t ρ x.1 + e.t ρ x.2 * e.z ^ 2 ^ n := by
  have := e.k_fr (0, 1) (n % 128); rw [per (e.fr _), k, k, φ0, e.one, zero_add, one_mul] at this
  have z : zs.getD (n % 128) (0, 0) = frK (n % 128) (0, 1) := by have := Nat.mod_lt n (show 0 < 128 by omega); simp [zs, this]
  simp only [cj, z, v_eq, tX, tS, List.map, List.sum_cons, List.sum_nil]; linear_combination e.t ρ x.2 * this
theorem t_sq3 (a b c) : (sq3 a b c).map (e.t ρ) = [e.t ρ a ^ 2, e.t ρ b ^ 2, e.t ρ c ^ 2] := by
  simp only [sq3, List.map, tX, List.sum_cons, List.sum_nil]
  simp only [t, v_out, sem, List.map, List.getD_cons_zero, List.getD_cons_succ, dotF, fadd, fmul, e.xor, e.mul, List.getD_nil, φ0, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> simp [two]
theorem t_sqs : ∀ l, (sqs l).map (e.t ρ) = l.map (e.t ρ · ^ 2)
  | a :: b :: c :: l => by simp only [sqs, List.map_append, t_sq3, t_sqs l]; rfl
  | [a, b] => by simp only [sqs, List.map_take, t_sq3]; rfl
  | [a] => by simp only [sqs, List.map_take, t_sq3]; rfl
  | [] => rfl
def w3 (x : E × ℕ) : F × F × ℕ := (e.t ρ x.1.1, e.t ρ x.1.2, x.2)
omit [CharP F 2] in
theorem put_v (s) : ∀ (l : List (E × ℕ)) (v : List Tm), v.map (e.t ρ) = ((l.filter (s < ·.2)).flatMap fun x => [x.1.1, x.1.2]).map (e.t ρ · ^ 2) →
    (put l s (es v)).map (e.w3 ρ) = (l.map (e.w3 ρ)).map fun x => if s < x.2.2 then (x.1 ^ 2, x.2.1 ^ 2, x.2.2) else x
  | [], _, _ => rfl
  | x :: l, v, h => by
    by_cases k : s < x.2
    · rw [List.filter_cons_of_pos (by simpa)] at h
      obtain _ | ⟨a, _ | ⟨b, v⟩⟩ := v <;> simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at h
      simp only [put, k, if_true, es, List.tail_cons, List.map_cons, put_v s l v h.2.2, w3, g, List.getD_cons_zero, h.1, h.2.1]
    · rw [List.filter_cons_of_neg (by simpa using k)] at h; simp only [put, k, if_false, List.map_cons, put_v s l v h, w3]
theorem lv_v (l : List (E × ℕ)) : ∀ s, ((List.range s).foldl nxt l).map (e.w3 ρ) = (l.map (e.w3 ρ)).map fun x => (x.1 ^ 2 ^ min s x.2.2, x.2.1 ^ 2 ^ min s x.2.2, x.2.2)
  | 0 => by simp
  | s + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, nxt, put_v _ _ _ _ _ (e.t_sqs ρ _), lv_v l s, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    dsimp only [Function.comp]; split
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), pow_succ 2, pow_mul, pow_mul]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
theorem scan_get {α β} (f : β → α → β) (d) : ∀ (l : List α) b s, s ≤ l.length → (l.scanl f b).getD s d = (l.take s).foldl f b
  | [], _, 0, _ => by simp
  | _ :: _, _, 0, _ => by simp
  | a :: l, b, s + 1, h => by simp only [List.scanl_cons, List.getD_cons_succ, List.take_succ_cons, List.foldl_cons]; exact scan_get f d l _ s (by simpa using h)
theorem v_fr {l : List (E × ℕ)} {i x N k} (h : l[i]? = some x) (a : k % 64 ≤ x.2) (b : k % 64 ≤ N) : e.v ρ (BlakeRowVerifier.fr (lvls l N) i k) = e.v ρ x.1 ^ 2 ^ k := by
  have := congrArg (·[i]?) (e.lv_v ρ l (k % 64))
  have u : (lvls l N).getD (k % 64) [] = (List.range (k % 64)).foldl nxt l := by
    rw [lvls, show ∀ (x : List _) i d, x.toArray.getD i d = x.getD i d by simp, scan_get _ _ _ _ _ (by simpa), List.take_range, Nat.min_eq_left b]
  simp only [List.getElem?_map, h, Option.map_some, Option.map_eq_some_iff, w3, Nat.min_eq_left a, Prod.mk.injEq] at this
  obtain ⟨y, p, q, r, -⟩ := this
  rw [BlakeRowVerifier.fr, u, v_cj, List.getD_eq_getElem?_getD, p, Option.getD_some, q, r, v_eq, add_pow_char_pow, mul_pow, t, t, per (e.f64 _), per (e.f64 _)]
theorem v_cj64 (x) : e.v ρ (cj x 64) = e.v ρ x ^ 2 ^ 64 := by rw [v_cj, v_eq, add_pow_char_pow, mul_pow, t, t, e.f64, e.f64]
theorem l_sqStep (r) : e.l ρ (sqStep r) = (e.l ρ r).map (· ^ 2) := by
  refine List.ext_getElem (by simp [l, sqStep, R]) fun i a b => ?_
  have : i < r.length := by simpa [l] using b
  simp only [l, sqStep, R, List.getElem_map, List.getElem_range]; exact (e.v_fr ρ (x := (r[i], 1)) (k := 1) (by simp [this]) le_rfl le_rfl).trans (by rw [pow_one])
theorem eq_len (r) : (eq ch r).length = 2 ^ r.length := by
  induction r using List.reverseRecOn with | nil => rfl | append_singleton r y ih => unfold eq at *; simp [ih, pow_succ, mul_two]
theorem v_eqs (r) : ∀ i, e.v ρ (g (eq ch r) i) = eqT (e.l ρ r) i := by
  have z : ∀ (r : List F) i, 2 ^ r.length ≤ i → eqT r i = 0 := fun r => by
    induction r with | nil => intro i h; simp at h; simp [eqT]; omega | cons a r ih => intro i h; rw [eqT, ih _ (by rw [List.length_cons, pow_succ] at h; omega), mul_zero]
  induction r using List.reverseRecOn with
  | nil => intro i; cases i <;> simp [eq, g, l, eqT]
  | append_singleton r y ih =>
    intro i; have n := eq_len ch r; have m : (e.l ρ r).length = r.length := by simp [l]
    by_cases h : i < 2 ^ (r.length + 1); swap
    · rw [z _ _ (by simpa [l] using h), g, List.getD_eq_default _ _ (by rw [eq_len]; simpa using h), v0]
    rw [l, List.map_append, ← l, eqT_app _ _ _ (by simpa [l]), m, ← ih, show eq ch (r ++ [y]) = (eq ch r).zipWith (fun a b => ad [a, b]) ((eq ch r).map (mu ch y)) ++ (eq ch r).map (mu ch y) by simp [eq]]
    rw [pow_succ] at h; generalize eq ch r = T at *; rw [← n] at h ⊢
    by_cases k : i < T.length
    · simp [g, List.getElem?_append_left, k, Nat.mod_eq_of_lt k, Nat.div_eq_of_lt k, eqT, v_ad2, v_mu, CharTwo.sub_eq_add]; ring
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k); have j1 : j < T.length := by omega
      simp [g, List.getElem?_append_right, j1, Nat.mod_eq_of_lt j1, Nat.add_div_left _ (show 0 < T.length by omega), Nat.div_eq_of_lt j1, eqT, v_mu, mul_comm]
theorem flat_get {α β} (b : List β) : ∀ (a : List α) i, 0 < b.length → (a.flatMap fun y => b.map (y, ·))[i]? = a[i / b.length]?.bind fun y => b[i % b.length]?.map (y, ·)
  | [], _, _ => by simp
  | x :: a, i, h => by
    by_cases k : i < b.length
    · simp [List.getElem?_append_left, k, Nat.mod_eq_of_lt k, Nat.div_eq_of_lt k]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k); simp [List.getElem?_append_right, flat_get b a j h, Nat.add_div_left _ h]
theorem v_tn (a b : List E) {n i m} (h : b.length = m) (p : 0 < m) (k : i < n) : e.v ρ (g (tn ch a b n) i) = e.v ρ (g a (i / m)) * e.v ρ (g b (i % m)) := by
  subst h; simp only [g, tn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, k, if_true, flat_get b a i p]
  cases a[i / b.length]? <;> cases b[i % b.length]? <;> simp [v_mu]
theorem tn_len (a b : List E) (n) : (tn ch a b n).length = min n (a.length * b.length) := by simp [tn, List.length_flatMap]
theorem v_eq6 {r : List E} (h : r.length = 6) {n i} (k : i < n) (j : i < 64) : e.v ρ (g (eq6 ch r n) i) = eqT (e.l ρ r) i := by
  rw [eq6, e.v_tn ρ ch _ _ (m := 8) (by simp [eq_len, h]) (by omega) k, v_eqs, v_eqs]
  conv_rhs => rw [← List.take_append_drop 3 r, l, List.map_append, eqT_app _ _ _ (by simpa [h])]
  simp [h, l, mul_comm]
theorem eq6_len {r : List E} (h : r.length = 6) (n) : (eq6 ch r n).length = min n 64 := by simp [eq6, tn_len, eq_len, h]
theorem v_red : ∀ n (q : List E), n < q.length → (e.l ρ (red ch n q)).prod = (e.l ρ q).prod ∧ (red ch n q).length + n = q.length
  | 0, _, _ => by simp [red]
  | n + 1, [], h => by simp at h
  | n + 1, [_], h => by simp at h
  | n + 1, a :: b :: q, h => by have := v_red n (q ++ [mu ch a b]) (by simp at h ⊢; omega); rw [red, this.1]; simp [l, v_mu] at this ⊢; exact ⟨by ring, by omega⟩
theorem nodup_eraseDups : ∀ l : List ℕ, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    have := List.length_filter_le (fun b => !b == a) l
    rw [List.eraseDups_cons]; exact List.nodup_cons.2 ⟨by simp, nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by simp; omega
omit [CharP F 2] in
theorem by_sum {α} (f : ℕ → α → F) (z : List (ℕ × α)) : ((by_ z).map fun k => (k.2.map (f k.1)).sum).sum = (z.map fun x => f x.1 x.2).sum := by
  have : ∀ (ks : List ℕ), ks.Nodup → ∀ z : List (ℕ × α), (∀ x ∈ z, x.1 ∈ ks) → (ks.map fun k => (((z.filter (·.1 = k)).map (·.2)).map (f k)).sum).sum = (z.map fun x => f x.1 x.2).sum := fun ks n z => by
    induction z with
    | nil => simp
    | cons x z ih =>
      intro h; rw [List.map_cons, List.sum_cons, ← ih fun y m => h y (.tail _ m), ← List.sum_toFinset _ n, ← List.sum_toFinset _ n, ← sum_ite_eq_of_mem ks.toFinset x.1 (f · x.2) (List.mem_toFinset.2 (h x (.head _))), ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; by_cases c : x.1 = k <;> simp [c]
  rw [by_, List.map_map]; exact this _ (nodup_eraseDups _) z fun x m => List.mem_eraseDups.2 (List.mem_map_of_mem m)
omit [CharP F 2] in theorem sum_R (n) (f : ℕ → F) : (R n f).sum = ∑ i ∈ range n, f i := by rw [R, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
theorem ps_zip : ∀ (a b : List E), e.ps ρ (a.zip b) = ∑ i ∈ range a.length, e.v ρ (g a i) * e.v ρ (g b i)
  | [], _ => by simp [ps]
  | _ :: _, [] => by simp [ps, g]
  | x :: a, y :: b => by have := ps_zip a b; rw [List.length_cons, sum_range_succ', add_comm]; simp only [ps, g, List.zip_cons_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, List.getD_cons_zero] at *; rw [this]
theorem g_R (n f i) : g (R n f) i = if i < n then f i else E0 := by split <;> simp [g, R, *]
end Emb
end CompiledCircuits.BlakeRowVerifier
