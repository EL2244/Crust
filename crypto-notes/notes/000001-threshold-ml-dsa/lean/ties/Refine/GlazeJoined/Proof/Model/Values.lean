import Refine.GlazeJoined.Statement.ModelMore
import Refine.GlazeJoined.Proof.Model.Block
/-! # The combined laws and the values at the points are the model's -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Classical Finset
open _root_.Glaze.Game.Joined (Kind Form spot Setting Mix maskCol rowCol maskOf basis added offset)
open Glaze (F)
open Glaze.Argument (eval lagrange part)

/-! ## Lists and polynomials -/
theorem flat_length {α : Type} {m n : ℕ} (x : Fin m → Fin n → α) : (flat x).length = m * n := by
  rw [flat, List.length_flatten, List.map_ofFn]; simp [Function.comp_def, List.sum_ofFn]
theorem flat_eq {α : Type} {m n : ℕ} (x : Fin m → Fin n → α) : flat x = List.ofFn fun i : Fin (m * n) => x i.divNat i.modNat := by
  rw [List.ofFn_mul, flat]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  have := j.isLt
  congr 1 <;> refine Fin.ext ?_
  · simp only [Fin.coe_divNat]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add]
  · simp only [Fin.coe_modNat]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
theorem flat_getD {α : Type} {m n : ℕ} (x : Fin m → Fin n → α) (i : Fin m) (j : Fin n) (d : α) : (flat x).getD (i.val * n + j.val) d = x i j := by
  have h : i.val * n + j.val < m * n := by have := i.isLt; have := j.isLt; nlinarith
  have := j.isLt
  rw [flat_eq, show i.val * n + j.val = (⟨_, h⟩ : Fin (m * n)).val from rfl, ofFn_getD]
  congr 1 <;> refine Fin.ext ?_
  · simp only [Fin.coe_divNat]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add]
  · simp only [Fin.coe_modNat]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
theorem flat_part {m n : ℕ} (x : Fin m → Fin n → F) (i : Fin m) : part (flat x) (i.val * n) n = List.ofFn (x i) := by
  have h : i.val * n + n ≤ m * n := by have := i.isLt; nlinarith
  refine List.ext_getElem (by rw [part, List.length_take, List.length_drop, flat_length, List.length_ofFn]; omega) fun j h1 h2 => ?_
  rw [List.length_ofFn] at h2
  simp only [part, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rw [← flat_getD x i ⟨j, h2⟩ 0, List.getD_eq_getElem]
theorem range_flat {α : Type} (m n : ℕ) (f : ℕ → ℕ → α) : ((List.range m).flatMap fun i => (List.range n).map (f i)) = flat fun (i : Fin m) (j : Fin n) => f i j := by
  rw [flat, List.flatMap_def, ← List.map_coe_finRange_eq_range (n := m), List.map_map, List.ofFn_eq_map]
  refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
  rw [Function.comp, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]; rfl
theorem eval_ofFn {n : ℕ} (a : Fin n → F) (x : F) : eval (List.ofFn a) x = ∑ r, a r * x ^ r.val := by
  rw [eval, List.length_ofFn, sum_range]; simp only [ofFn_getD]
theorem poly_eval {n : ℕ} (a : Fin n → F) (x : F) : (Glaze.Game.poly a).eval x = eval (List.ofFn a) x := by
  rw [eval_ofFn, Glaze.Game.poly, Polynomial.eval_finset_sum]; simp only [Polynomial.eval_monomial]
theorem through_eval {n : ℕ} (a : Fin n → F) (x : F) : (Glaze.Game.through a).eval x = ∑ t, a t * lagrange n t.val x := by
  rw [Glaze.Game.through, Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, lagrange]
  refine congrArg _ (prod_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ e => Fin.ext e) (fun j hj => ?_) fun j _ => ?_)
  · exact mem_erase.2 ⟨fun e => (mem_erase.1 hj).1 (Fin.ext e), mem_range.2 j.isLt⟩
  · exact ⟨⟨j, mem_range.1 (mem_erase.1 hj).2⟩, mem_erase.2 ⟨fun e => (mem_erase.1 hj).1 (congrArg Fin.val e), mem_univ _⟩, rfl⟩
  · simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]

/-! ## The combined laws -/
theorem form_mixed {κ pairs} {β : Type} (ψ : β → Form κ) (γ : β → F) {gs : List Law} {ls : List β} (h : List.Forall₂ (fun g l => form κ pairs g = ψ l) gs ls) :
    form κ pairs (mixed gs (ls.map γ)) = (ls.map fun l => γ l • ψ l).sum := by
  rw [← formL_apply, mixed]
  induction h with
  | nil => simp
  | cons e _ ih => rw [List.map_cons, List.zipWith_cons_cons, List.sum_cons, map_add, ih, map_smul, formL_apply, e]; rfl
theorem sum_all {β M : Type} [Fintype β] [AddCommMonoid M] (l : List β) (hn : l.Nodup) (ha : ∀ x, x ∈ l) (f : β → M) : (l.map f).sum = ∑ x, f x := by
  rw [← List.sum_toFinset _ hn]; exact sum_congr (eq_univ_of_forall fun x => List.mem_toFinset.2 (ha x)) fun _ _ => rfl
theorem order_nodup : order.Nodup := by decide +kernel
theorem order_all (l : Glaze.Game.Joined.Law) : l ∈ order := by
  unfold order
  cases l with
  | ends b => cases b <;> simp
  | _ => simp
theorem mixes' : Mixes := by
  intro Γ
  refine ⟨fun t s G m γ h => ?_, fun s γ => ?_⟩
  · rw [form_mixed _ γ (laws'.1 _ t s G m h).1, sum_all _ order_nodup order_all]; rfl
  · have h := laws'.2 s
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h
    rw [form_mixed _ γ h, sum_all]
    · rfl
    · exact List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective) ((List.nodup_finRange _).map Sum.inr_injective) (by
        intro a h1 h2
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
        obtain ⟨_, _, e⟩ := List.mem_map.1 h2
        cases e)
    · rintro (a | a)
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange a))
      · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange a))

/-! ## The solved columns -/
structure Facts (κ : Kind) (S : Sizes) : Prop where
  (points : S.points = 5) (mixes : S.mixes = 5) (rows : S.rows = κ.rows) (layer : S.layer = 22) (wide : S.wide = 4) (down : S.down = 14)
  (columns : S.columns = κ.rows + 21) (first : ∀ k, S.first k = 1 + κ.rows + 4 * k) (across : S.across = κ.width) (layers : S.layers = κ.layers)
  (positions : S.positions = 21) (tests : S.tests = 17) (span : S.span = κ.span) (lines : S.lines = κ.layers * 22) (room : κ.rows + 21 ≤ κ.cols)
theorem sized (κ : Kind) : Facts κ (sizes κ) := by cases κ <;> constructor <;> first | rfl | exact fun _ => rfl | decide
theorem inside (κ : Kind) : ∀ r ∈ pairsOf κ, r.1 < κ.rows ∧ r.2 < κ.rows := by cases κ <;> decide +kernel
theorem spread_congr (g : Law) (n : ℕ) (pairs : List (ℕ × ℕ)) (hp : ∀ r ∈ pairs, r.1 < n ∧ r.2 < n) {L L' row row' : ℕ → F} (h1 : ∀ c < 17, L c = L' c)
    (h2 : ∀ r < n, row r = row' r) : g.spread n pairs L row = g.spread n pairs L' row' := by
  unfold Law.spread
  refine congrArg₂ (· + ·) (sum_congr rfl fun p hp => ?_) (congrArg List.sum (List.map_congr_left fun r hr => sum_congr rfl fun c hc => ?_))
  · have := mem_range.1 hp
    rw [h1 _ (Nat.mod_lt _ (by norm_num)), h2 _ (by omega)]
  · rw [h1 _ (mem_range.1 hc), h2 _ (hp r hr).1, h2 _ (hp r hr).2]
theorem whole_eq (κ : Kind) (g : Law) (q : Fin 58 → F) (x : F) :
    (Glaze.Game.Joined.whole (form κ (pairsOf κ) g) q).eval x = whole (List.ofFn q) (-g.2.2) x := by
  rw [Glaze.Game.Joined.whole, (spreads' κ _ g 0 0 (inside κ)).2, whole, Glaze.Game.Joined.overΩ]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, ← poly_eval]

theorem solves' : Solves := by
  intro Γ κ s γ g off q e sent V S hg ho hv i c
  have f : Facts κ S := sized κ
  have room := f.room
  have col (n : ℕ) (h : n < κ.rows + 21) : (Fin.ofNat κ.cols n).val = n := Nat.mod_eq_of_lt (by omega)
  have given (n : ℕ) (h : n < κ.rows + 21) (h' : ∀ k < 5, n ≠ 1 + κ.rows + 4 * k) :
      V i (Fin.ofNat _ n) = sent.getD (i.val * S.sent.length + S.sent.idxOf n) 0 := by
    rw [hv i _ (by
      rw [col n h, Sizes.sent, List.mem_filter, List.mem_range, f.columns, f.mixes]
      exact ⟨h, decide_eq_true fun k hk => by rw [f.first]; exact h' k hk⟩), col n h]
  show Glaze.Game.Joined.solved Γ s γ q (e i) (V i) c = _
  unfold Glaze.Game.Joined.solved
  rw [show (sizes κ).columns = _ from f.columns]
  by_cases hc : κ.rows + 21 ≤ c.val
  · rw [if_pos hc, if_neg (by omega)]
  have hc' : c.val < S.columns := by rw [f.columns]; omega
  have mk (j : Fin 5) : c = maskCol j 0 ↔ c.val = 1 + κ.rows + 4 * j.val := by
    have := j.isLt
    rw [Fin.ext_iff, maskCol, col _ (by omega), Nat.add_zero]
  rw [if_neg hc, if_pos (by omega), solved, range_flat, ← f.columns]
  refine .trans ?_ (flat_getD _ (⟨i, by rw [f.points]; exact i.isLt⟩ : Fin S.points) ⟨c, hc'⟩ 0).symm
  simp only [ofFn_getD]
  rcases hk : (List.range S.mixes).find? (S.first · = c.val) with _ | k
  · have no (k : ℕ) (h : k < 5) : c.val ≠ 1 + κ.rows + 4 * k := fun q => by
      have := List.find?_eq_none.1 hk k (by rw [f.mixes]; exact List.mem_range.2 h)
      rw [f.first] at this; exact this (decide_eq_true q.symm)
    rw [sum_eq_zero fun (j : Fin 5) _ => if_neg fun q => no j j.isLt ((mk j).1 q), add_zero, ← given _ (by omega) no]
    exact congrArg _ (Fin.ext (col _ (by omega)).symm)
  · have k5 : k < 5 := by have := List.mem_of_find?_eq_some hk; rwa [f.mixes, List.mem_range] at this
    have ck : c.val = 1 + κ.rows + 4 * k := by have := List.find?_some hk; rw [f.first] at this; exact (of_decide_eq_true this).symm
    obtain ⟨k, rfl⟩ : ∃ j : Fin 5, j.val = k := ⟨⟨k, k5⟩, rfl⟩
    rw [sum_eq_single k (fun j _ ne => if_neg fun q => ne (Fin.ext (by have := (mk j).1 q; omega))) (by simp), if_pos ((mk k).2 ck), ← hg k, whole_eq,
      (spreads' κ _ (g k) _ _ (inside κ)).1, maskOf, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by norm_num), ← (mk k).2 ck]
    simp only [ofFn_getD, f.rows, f.wide, f.down, f.layer]
    rw [spread_congr (g k) _ _ (inside κ) (L' := (lagrange 17 · (e i))) (row' := fun r => sent.getD (i.val * S.sent.length + S.sent.idxOf (1 + r)) 0 +
      ∑ c ∈ range 17, off (17 * r + c) * lagrange 22 c (e i)) (fun c hc => ?_) fun r hr => ?_]
    · rw [sum_congr rfl fun j hj => show V i (maskCol k j) * e i ^ (if j < 3 then 17 * j else 37) =
          sent.getD (i.val * S.sent.length + S.sent.idxOf (c.val + j)) 0 * e i ^ (if j + 1 < 4 then 17 * j else 17 * j - 14) by
        have := mem_Ico.1 hj
        rw [maskCol, given _ (by omega) (fun _ _ => by omega), ← ck]
        congr 2
        split_ifs <;> omega]
      simp only [Nat.ofNat_pos, if_true, mul_zero, pow_zero, mul_one, zero_add]
      ring
    · rw [Function.comp, basis, through_eval, sum_eq_single (Fin.ofNat 17 c) (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (by simp),
        Pi.single_eq_same, one_mul, show (Fin.ofNat 17 c).val = c from Nat.mod_eq_of_lt hc]
    · have er : (Fin.ofNat κ.rows r).val = r := Nat.mod_eq_of_lt hr
      rw [Function.comp, rowCol, er, given _ (by omega) (fun _ _ => by omega), added, through_eval,
        Fin.sum_univ_eq_sum_range (fun t => (if h : t < 17 then offset s (Fin.ofNat κ.rows r, ⟨t, h⟩) else 0) * lagrange 22 t (e i)) 22,
        show 22 = 17 + 5 from rfl, sum_range_add, sum_eq_zero (s := range 5) fun t _ => by rw [dif_neg (by omega), zero_mul], add_zero]
      refine congrArg _ (sum_congr rfl fun t ht => ?_)
      have := mem_range.1 ht
      rw [dif_pos this, ho _ (by omega), spot]
      congr 3
      · rw [show (17 * r + t) / 17 = r by omega]
      · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)

end Refine.GlazeJoined.Model
