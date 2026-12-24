import Refine.Frazil.Proof.Tables.Pure
import Refine.Frazil.Proof.Tables.Sim
/-! # Sums, forms, products, functions and prefixes follow their scripts -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
variable {C B : Type} (G : Gates C B) (c : C)

theorem slice_val (s : Slice B) : slice s.val = s := Slice.ext _ _ (by simp [slice, List.take_of_length_le s.property])
theorem vector_val (s : alloc.vec.Vec B) : vector s.val = s := alloc.vec.Vec.ext _ _ (by simp [vector, List.take_of_length_le s.property])
theorem deref_val (v : alloc.vec.Vec B) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem into_val {n : Usize} (l : List B) (h) : (alloc.slice.Slice.into_vec (Array.make n l h).to_slice).val = l := by
  simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
theorem sum_sim (s : Slice B) {l} (h : s.val = l) (one : Bool) : Sim (G.sum c s one) ((calls G).sum l one c) Eq := by
  subst h; simp only [calls, slice_val]; exact .refl _
theorem keep_sim (p : alloc.vec.Vec (B × B)) {l} (h : p.val = l) (x) : Sim (G.keep c p x) ((calls G).keep l x c) Eq := by
  subst h; simp only [calls, vector_val]; exact .refl _
/-- A vector of the code and a list of the script, in one state. -/
def Same {α β : Type} (f : α → β) (n : ℕ) (a : alloc.vec.Vec α × C) (b : List β × C) : Prop :=
  a.1.val.map f = b.1 ∧ a.1.val.length = n ∧ a.2 = b.2
/-- The value of a sum is fixed just if it has no part. -/
def Summed (l : List B) (one : Bool) (a b : Value B × C) : Prop := a = b ∧ if l = [] then a.1 = .Fixed one else ∃ x, a.1 = .Bits x

theorem total_sim (s : Slice B) {l} (h : s.val = l) (one : Bool) :
    Sim (tables.total G c s one) (total (calls G) l one c) (Summed l one) := by
  subst h
  unfold tables.total total
  simp only [core.slice.Slice.is_empty, bind_tc_ok, bind_ok]
  by_cases e : s.val = []
  · simp only [Slice.length, e, List.length_nil, decide_true, if_true, List.isEmpty_nil, run_pure]
    exact .ret (by simp [Summed])
  · simp only [Slice.length, List.length_eq_zero_iff, e, decide_false, List.isEmpty_iff, if_false, run_map, Bool.false_eq_true]
    refine .bind' (sum_sim G c s rfl one) ?_
    rintro ⟨t, c1⟩ _ rfl
    exact .ret (by simp [Summed, e])

theorem index_eq {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := by simp [h]
variable [Inhabited B]
theorem form_sim (t : Terms B) (x : Option B) (h : t.linear.val.length < 2 ^ 30)
    (h1 : t.one = true → t.products.val ≠ [] ∨ t.linear.val ≠ [] ∨ x ≠ none) :
    Sim (Terms.form G.coremarkerCopyInst G t c x) (close (calls G) (form t) x c) fun a b => ((a.1.1.val, a.1.2), a.2) = b := by
  unfold Terms.form close
  refine .step (P := fun s => s.products = t.products ∧ s.linear.val = t.linear.val ++ x.toList ∧ s.one = t.one) ?_ ?_
  · cases x <;> step*
    all_goals simp_all
  rintro s ⟨e1, e2, e3⟩
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, bind_ok, form, ← e1, ← e2, ← e3]
  generalize hl : (if (s.linear.val.isEmpty && s.one) = true then [s.products.val[0]!.1, s.products.val[0]!.1] else s.linear.val) = l
  refine .step (P := fun r => r.1.val = l ∧ r.2 = s.one) ?_ ?_
  · subst hl
    by_cases a : s.linear.val = [] <;> by_cases b : s.one = true
    · have : 0 < s.products.val.length := by
        rcases h1 (e3 ▸ b) with p | p | p
        · rw [e1]; exact List.length_pos_iff.2 p
        · simp [e2, p] at a
        · cases x <;> simp [e2] at a p
      simp only [a, b, List.isEmpty_nil, if_true]
      step*
      rw [y_post, into_val, ← index_eq _ _ this, ← t_post, show t1 = t from congrArg Prod.fst (t1_post.trans t_post.symm)]
      rfl
    all_goals simp [a, b]
  rintro ⟨v, b⟩ ⟨rfl, rfl⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  by_cases e : v.val.isEmpty = true
  · rw [if_pos e, if_pos e]; exact .ret rfl
  · rw [if_neg e, if_neg e, run_map]
    refine .bind' (sum_sim G c _ (deref_val v) _) ?_
    rintro ⟨t, c1⟩ _ rfl
    exact .ret rfl

theorem kept_sim (t : Terms B) (h : t.linear.val.length < 2 ^ 30) (h1 : t.products.val ≠ [] ∨ t.linear.val ≠ []) :
    Sim (do let ((products, linear), c1) ← Terms.form G.coremarkerCopyInst G t c none; G.keep c1 products linear)
      (kept (calls G) (form t) c) Eq := by
  unfold kept
  rw [run_bind]
  refine .bind' (form_sim G c t none h fun _ => by tauto) ?_
  rintro ⟨⟨p, l⟩, c1⟩ _ rfl
  exact keep_sim G c1 p rfl l

theorem end_sim (t : Terms B) (h : t.linear.val.length < 2 ^ 30) :
    Sim (Terms.end G.coremarkerCopyInst G t c) (settle (calls G) (form t) c) Eq := by
  unfold Terms.end settle
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, bind_ok]
  by_cases e : t.products.val.isEmpty = true
  · rw [if_pos e, if_pos (show (form t).products.isEmpty = true from e)]
    exact (total_sim G c _ (deref_val _) _).mono fun _ _ h => h.1
  · rw [if_neg e, if_neg (show ¬ (form t).products.isEmpty = true from e), run_map, kept, run_bind, bind_assoc]
    refine .bind' (form_sim G c t none h fun _ => .inl (by simpa using e)) ?_
    rintro ⟨⟨p, l⟩, c1⟩ _ rfl
    refine .bind' (keep_sim G c1 p rfl l) ?_
    rintro ⟨x, c2⟩ _ rfl
    exact .ret rfl

theorem product_sim (bits before : Slice B) {l : List B} (hl : before.val = l) (a : Usize) (hw : bits.val.length ≤ 7) (h0 : 1 ≤ a.val) (h : a.val < 2 ^ bits.val.length)
    (hb : l.length = a.val) : Sim (tables.product G c bits before a)
      ((if (factors a.val).length = 1 then pure bits.val[(factors a.val)[0]!]!
        else (calls G).keep [(l[low a.val]!, l[high a.val]!)] none : StateT C Result B) c) Eq := by
  subst hl
  have h7 : a.val < 128 := h.trans_le (Nat.pow_le_pow_right (by norm_num) hw)
  unfold tables.product
  refine .step (upper_spec a h0 h7) fun x hx => ?_
  by_cases e : (factors a.val).length = 1
  · obtain ⟨f1, f2⟩ := one_factor _ (by omega) _ h e
    rw [if_pos e] at hx
    rw [if_pos e, if_pos (UScalar.eq_of_val_eq hx), run_pure]
    generalize (factors a.val)[0]! = u at f1 f2 ⊢
    refine .last ?_
    step with zeros_two_pow a _ f2 (by omega) as ⟨i, hi⟩
    clear f2
    step*
    have : i1.val = u := by scalar_tac
    subst this
    rw [t_post, index_eq]
  · obtain ⟨f1, f2, f3⟩ := two_factors _ h7 (by omega) e
    rw [if_neg e] at hx
    change x.val = high a.val at hx
    rw [if_neg e, if_neg (by scalar_tac)]
    refine .step (P := fun i => i.val = low a.val) (by simp only [lift, spec_ok]; rw [UScalar.val_xor, hx, f3]) fun i hi => ?_
    refine .step (Slice.index_usize_spec before i (by simp only [Slice.length]; omega)) fun t ht => ?_
    refine .step (Slice.index_usize_spec before x (by simp only [Slice.length]; omega)) fun t1 ht1 => ?_
    simp only [lift, bind_tc_ok]
    exact keep_sim G c _ (by rw [into_val, ht, ht1, index_eq, index_eq, hi, hx]) none

theorem shift_spec (n : Usize) (h : n.val ≤ 7) : (1#usize <<< n : Result Usize) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  have h7 : 2 ^ n.val ≤ 128 := Nat.pow_le_pow_right (by norm_num) h
  have : n.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, e, _⟩
  rw [e, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]

theorem products_sim (bits : Slice B) (h1 : 1 ≤ bits.val.length) (hw : bits.val.length ≤ 7) :
    Sim (tables.products G c bits) (products (calls G) bits.val c) (Same id (2 ^ bits.val.length)) := by
  have h7 : 2 ^ bits.val.length ≤ 128 := Nat.pow_le_pow_right (by norm_num) hw
  have h2 : 1 ≤ 2 ^ bits.val.length := Nat.one_le_two_pow
  unfold tables.products products
  refine .step (Slice.index_usize_spec bits 0#usize (by scalar_tac)) fun t ht => ?_
  simp only [lift, bind_tc_ok]
  refine .step (P := fun n => n.val = 2 ^ bits.val.length) (shift_spec bits.len (by simpa using hw)) fun n hn => ?_
  rw [foldlM_run]
  refine Sim.loop _ _ (fun k s t => 1 ≤ k ∧ Same id k (s.2, s.1) t) _ n ?_ ?_ _ 1#usize _ _ (by simp [hn]) ?_
  · rintro i it it' ⟨c, out⟩ ⟨l, c'⟩ hi e ⟨k1, e1, e2, e3⟩
    simp only [List.map_id] at e1 e2 e3
    subst e1 e3
    simp only [tables.products_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .bind' (product_sim G c bits _ (deref_val out) i hw k1 (by omega) e2) ?_
    rintro ⟨x, c1⟩ _ rfl
    refine .last ?_
    step*
    exact ⟨_, rfl, by omega, by simp_all [Same]⟩
  · rintro it it' ⟨c, out⟩ t e ⟨-, h⟩
    exact ⟨_, by simp only [tables.products_loop.body, e, bind_tc_ok, uncurry_apply_pair], hn ▸ h⟩
  · simp [Same, into_val, ht, index_eq]

theorem function_sim (all : Slice B) (x : U128) (f : ℕ → Bool) (w : ℕ) (hw : w ≤ 7) (hl : all.val.length = 2 ^ w)
    (hf : ∀ j < 2 ^ w, x.val.testBit j = f j) : Sim (tables.function G c all x) (function (calls G) all.val f c)
      (Summed (((List.range' 1 (all.val.length - 1)).filter (coeff f)).map (all.val[·]!)) (coeff f 0)) := by
  have h7 : 2 ^ w ≤ 128 := Nat.pow_le_pow_right (by norm_num) hw
  unfold tables.function function
  refine .step (zeros_two_pow _ w (by simpa using hl) hw) fun i hi => ?_
  refine .step (P := fun n => n.val = w) (by simp only [lift, spec_ok]; scalar_tac) fun n hn => ?_
  refine .step (normal_spec x n (by omega)) fun y hy => ?_
  have hc : ∀ a < 2 ^ w, y.val.testBit a = coeff f a := fun a ha => (hy a (hn ▸ ha)).trans (coeff_congr fun j hj => hf j (by omega))
  refine .step (named_spec _ all y (by omega)) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  rw [low_bit y _ (by simp), hc 0 (by positivity)]
  refine total_sim G c _ ?_ _
  simp only [deref_val, hv]
  congr 1
  exact List.filter_congr fun a ha => hc a (by have := List.mem_range'_1.1 ha; omega)

theorem slice_one (l : List B) (i : ℕ) (h : i < l.length) : List.slice i (i + 1) l = [l[i]!] := by
  rw [List.slice, ← index_eq _ _ h, List.drop_eq_getElem_cons h, Nat.add_sub_cancel_left]; rfl
theorem slice_two (l : List B) (i : ℕ) (h0 : 1 ≤ i) (h : i < l.length) : List.slice (i - 1) (i + 1) l = [l[i - 1]!, l[i]!] := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [List.slice, Nat.add_sub_cancel, ← index_eq _ _ h, ← index_eq _ i (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons h, show i + 1 + 1 - i = 2 by omega]; rfl

theorem prefixes_sim (fair : Slice B) (h1 : 1 ≤ fair.val.length) :
    Sim (tables.prefixes G c fair) (prefixes (calls G) fair.val c) (Same id fair.val.length) := by
  unfold tables.prefixes prefixes
  refine .step (P := fun s => s.val = [fair.val[0]!]) (by step as ⟨s, e, _⟩; rw [e]; exact slice_one _ 0 h1) fun s hs => ?_
  rw [run_bind]
  refine .bind' (sum_sim G c s hs true) ?_
  rintro ⟨t, c1⟩ _ rfl
  simp only [lift, bind_tc_ok]
  rw [foldlM_run]
  refine Sim.loop _ _ (fun k s t => 1 ≤ k ∧ Same id k (s.2, s.1) t) _ fair.len ?_ ?_ _ 1#usize _ _ (by simp; omega) ?_
  · rintro i it it' ⟨c, out⟩ ⟨l, c'⟩ hi e ⟨k1, e1, e2, e3⟩
    simp only [List.map_id] at e1 e2 e3
    subst e1 e3
    simp only [tables.prefixes_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map, run_bind]
    refine .step (P := fun n => n.val = i.val + 1) (by step*) fun n hn => ?_
    refine .step (P := fun s => s.val = [fair.val[i.val]!]) (by step as ⟨s, e, _⟩; rw [e, hn]; exact slice_one _ _ (by simpa using hi)) fun s hs => ?_
    refine .bind' (sum_sim G c s hs true) ?_
    rintro ⟨x, c1⟩ _ rfl
    refine .step (P := fun n => n.val = i.val - 1) (by step*) fun m hm => ?_
    refine .step (P := fun y => y = out.val[i.val - 1]!) (by step as ⟨y, e⟩; rw [e, index_eq, hm]) fun y hy => ?_
    simp only [lift, bind_tc_ok]
    refine .bind' (keep_sim G c1 _ (by simp [into_val, hy]) none) ?_
    rintro ⟨z, c2⟩ _ rfl
    refine .last ?_
    step*
    exact ⟨_, rfl, by omega, by simp_all [Same]⟩
  · rintro it it' ⟨c, out⟩ t e ⟨-, h⟩
    exact ⟨_, by simp only [tables.prefixes_loop.body, e, bind_tc_ok, uncurry_apply_pair], h⟩
  · simp [Same, into_val]

end Refine.Frazil.Tables.Proof
