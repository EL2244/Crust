import Refine.Frazil.Proof.Tables.Forms
/-! # Rows, alias tables and verdicts follow their scripts -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
variable {C B : Type} (G : Gates C B) (c : C)

/-- n forms, each with at most 256 products and linear parts, that meet P. -/
def Made (n : ℕ) (P : Terms B → Prop) (a : alloc.vec.Vec (Terms B) × C) (b : List (Form B) × C) : Prop :=
  Same form n a b ∧ ∀ t ∈ a.1.val, Short t 256 ∧ P t

theorem Short.mono {t : Terms B} {n m : ℕ} (h : Short t n) (hm : n ≤ m) : Short t m := ⟨h.1.trans hm, h.2.trans hm⟩
/-- Terms of the code and a form of the script, in one state. -/
def Built (n : ℕ) (a : Terms B × C) (b : Form B × C) : Prop := form a.1 = b.1 ∧ Short a.1 n ∧ a.2 = b.2
theorem Made.push {n P} {out out' : alloc.vec.Vec (Terms B)} {l c'} {c c1 : C} {t} (h : Made n P (out, c) (l, c')) (h1 : Short t 256) (h2 : P t)
    (e : out'.val = out.val ++ [t]) : Made (n + 1) P (out', c1) (l ++ [form t], c1) := by
  obtain ⟨⟨e1, e2, -⟩, e3⟩ := h
  refine ⟨⟨by simp_all, by simp_all, rfl⟩, fun x hx => ?_⟩
  rcases List.mem_append.1 (e ▸ hx) with m | m
  exacts [e3 x m, List.mem_singleton.1 m ▸ ⟨h1, h2⟩]

theorem ite_bind {m : Type → Type} [Monad m] {α β : Type} (p : Prop) [Decidable p] (x y : m α) (f : α → m β) :
    (if p then x >>= f else y >>= f) = (if p then x else y) >>= f := by split <;> rfl
/-- A product with a wire, or with the constant 0, adds no constant. -/
theorem one_add (x : Form B) (a b : Value B) (h : (∃ y, a = .Bits y) ∨ (∃ y, b = .Bits y) ∨ b = .Fixed false) : (x.add (a, b)).one = x.one := by
  rcases h with ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
  · cases b <;> simp only [Form.add]
    split <;> rfl
  · cases a <;> simp only [Form.add]
    split <;> rfl
  · cases a <;> simp [Form.add]
/-- If no row differs from the next, all rows agree. -/
theorem first_eq (f : ℕ → Bool) (n : ℕ) (h : (List.range n).filter (fun G => f G != f (G + 1)) = []) : ∀ G ≤ n, f 0 = f G := by
  induction n with
  | zero => intro G hG; rw [Nat.le_zero.1 hG]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.append_eq_nil_iff] at h
    intro G hG
    rcases Nat.lt_or_eq_of_le hG with k | rfl
    · exact ih h.1 G (by omega)
    · rw [ih h.1 n le_rfl]; simpa using h.2
variable [Inhabited B]
theorem summed_zero {z : List B} {f : ℕ → Bool} {n : ℕ} (hn : ∃ G ≤ n, f G = false) {a b : Value B × C}
    (h : Summed (((List.range n).filter fun G => f G != f (G + 1)).map (z[·]!)) (f 0) a b) : (∃ y, a.1 = .Bits y) ∨ a.1 = .Fixed false := by
  obtain ⟨G, hG, e'⟩ := hn
  have := h.2
  split at this
  · rename_i e
    exact .inr (by rw [this, first_eq f n (List.map_eq_nil_iff.1 e) G hG, e'])
  · exact .inl this

/-- The form has no constant if one row lacks the constant term. -/
theorem bit_of_sim (all zeros : Slice B) (forms : Slice U128) {l z : List B} (hl : all.val = l) (hz : zeros.val = z) (f : ℕ → ℕ → Bool)
    (ha : l.length ≤ 128) (hf : forms.val.length = z.length + 1)
    (h : ∀ g ≤ z.length, ∀ a < l.length, (forms.val[g]!).val.testBit a = f g a) :
    Sim (tables.bit_of G c all zeros forms) (bitForm (calls G) l z f c) fun a b => Built 128 a b ∧ ((∃ g ≤ z.length, f g 0 = false) → b.1.one = false) := by
  subst hl hz
  unfold tables.bit_of bitForm
  refine .step (new_spec _) fun t ht => ?_
  rw [foldlM_run, List.range_eq_range' (n := all.val.length)]
  refine Sim.loop _ _ (fun k (s : C × Terms B) t => Built k (s.2, s.1) t ∧ ((∃ g ≤ zeros.val.length, f g 0 = false) → t.1.one = false)) _ all.len ?_ ?_
    all.val.length 0#usize (c, t) (.zero, c) (by simp) ⟨⟨ht.1, ht.2, rfl⟩, fun _ => rfl⟩
  · rintro i it it' ⟨c, t⟩ ⟨u, c'⟩ hi e ⟨⟨e1, e2, e3⟩, one⟩
    dsimp only at e1 e2 e3
    subst e1 e3
    have hi : i.val < all.val.length := by simpa using hi
    simp only [tables.bit_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (changes_spec _ forms zeros i (by omega) (by omega)) fun v hv => ?_
    refine .step (P := fun x => x = forms.val[0]!) (by step as ⟨x, e⟩; rw [e, index_eq]) fun x hx => ?_
    refine .step (P := fun y => y.val = x.val >>> i.val) (by step*) fun y hy => ?_
    simp only [lift, bind_tc_ok]
    rw [low_bit y _ (by simp), hy, Nat.testBit_shiftRight, Nat.add_zero, hx, h 0 (by omega) _ hi]
    refine .bind' (total_sim G c _ ?_ _) ?_
    · rw [deref_val, hv]
      congr 1
      exact List.filter_congr fun g hg => by have := List.mem_range.1 hg; rw [h g (by omega) _ hi, h (g + 1) (by omega) _ hi]
    rintro ⟨s, c1⟩ b sum
    obtain rfl := sum.1
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨m, hm⟩
    step with add_spec _ t m s i.val e2 (by omega) as ⟨t', a1, a2⟩
    refine ⟨(c1, t'), rfl, ⟨by rw [a1, hm], a2, rfl⟩, fun z z1 z2 => (one_add _ _ _ ?_).trans (one ⟨z, z1, z2⟩)⟩
    by_cases i0 : i.val = 0
    · exact .inr (summed_zero (f := (f · i.val)) ⟨z, z1, i0 ▸ z2⟩ sum)
    · exact .inl ⟨_, if_neg i0⟩
  · rintro it it' ⟨c, t⟩ u e h
    exact ⟨_, by simp only [tables.bit_of_loop.body, e, bind_tc_ok, uncurry_apply_pair], ⟨h.1.1, h.1.2.1.mono (by simpa using ha), h.1.2.2⟩, h.2⟩

theorem coeff_zero (f : ℕ → Bool) : coeff f 0 = f 0 := by cases h : f 0 <;> simp [coeff, h]
/-- Cell 0 of one of the rows is 0. -/
def Zeroed (table : List ℕ) (w t : ℕ) : Prop := ∃ g ≤ t, table[2 ^ w * g]! = 0

theorem rows_sim (table : Slice U8) (index fair : Slice B) (h : FitRows table.val index.val.length fair.val.length) :
    Sim (tables.rows G c table index fair) (rows (calls G) (nats table.val) index.val fair.val c)
      (Made (index.val.length + 1) fun t => Zeroed (nats table.val) index.val.length fair.val.length → t.one = false) := by
  obtain ⟨w1, w7, t1, t64, hl⟩ := h
  have h7 : 2 ^ index.val.length ≤ 128 := Nat.pow_le_pow_right (by norm_num) w7
  unfold tables.rows rows
  rw [run_bind]
  refine .bind' (products_sim G c index w1 w7) ?_
  rintro ⟨all, c1⟩ ⟨l, _⟩ ⟨e1, e2, rfl⟩
  simp only [uncurry_apply_pair, run_bind]
  refine .bind' (prefixes_sim G c1 fair t1) ?_
  rintro ⟨zeros, c2⟩ ⟨z, _⟩ ⟨e3, e4, rfl⟩
  simp only [List.map_id] at e1 e2 e3 e4
  subst e1 e3
  simp only [uncurry_apply_pair]
  refine .step (P := fun n => n.val = index.val.length + 1) (by step*) fun n hn => ?_
  rw [mapM_eq, foldlM_run, List.range_eq_range']
  refine Sim.loop _ _ (fun k s t => Made k (fun t => Zeroed (nats table.val) index.val.length fair.val.length → t.one = false) (s.2, s.1) t) _ n ?_ ?_ _ 0#usize _ _ (by simp [hn]) (by simp [Made, Same])
  · rintro i it it' ⟨c, out⟩ ⟨u, c'⟩ hi e h
    obtain rfl : c = c' := h.1.2.2
    have ho : out.val.length = i.val := h.1.2.1
    simp only [tables.rows_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun m => m.val = fair.val.length + 1) (by step*) fun m hm => ?_
    refine .step (forms_of_spec table m index.len i (by simpa using w7) (by omega) (by omega) (by simpa [hm] using hl)) fun forms hf => ?_
    refine .bind' (bit_of_sim G c _ _ _ (deref_val all) (deref_val zeros) _ (by omega) (by rw [deref_val]; omega) ?_) ?_
    · intro g hg a ha
      rw [deref_val]
      simpa using hf.2 g (by omega) a (by simpa [e2] using ha)
    rintro ⟨t, c1⟩ ⟨_, _⟩ ⟨⟨rfl, s, rfl⟩, one⟩
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨out', e'⟩
    exact ⟨_, rfl, h.push (s.mono (by norm_num)) (fun ⟨g, hg, z⟩ => one ⟨g, e4 ▸ hg, by rw [coeff_zero, Nat.add_zero, z]; simp⟩) e'⟩
  · rintro it it' ⟨c, out⟩ u e h
    exact ⟨_, by simp only [tables.rows_loop.body, e, bind_tc_ok, uncurry_apply_pair], hn ▸ h⟩

theorem first_sim (fair zeros : Slice B) {z : List B} (hz : zeros.val = z) (i : Usize) (hi : i.val < fair.val.length)
    (hl : z.length = fair.val.length) : Sim (tables.first G c fair zeros i)
      ((if i.val = 0 then pure fair.val[0]! else (calls G).sum [z[i.val - 1]!, z[i.val]!] false : StateT C Result B) c) Eq := by
  subst hz
  unfold tables.first
  by_cases e : i.val = 0
  · rw [if_pos e, if_pos (UScalar.eq_of_val_eq e), run_pure]
    refine .last ?_
    step as ⟨x, hx⟩
    rw [hx, index_eq]
  · rw [if_neg e, if_neg (fun h => e (by simp [h]))]
    refine .step (P := fun n => n.val = i.val - 1) (by step*) fun a ha => ?_
    refine .step (P := fun n => n.val = i.val + 1) (by step*) fun b hb => ?_
    refine .step (P := fun s => s.val = [zeros.val[i.val - 1]!, zeros.val[i.val]!])
      (by step as ⟨s, e, _⟩; rw [e, ha, hb]; exact slice_two _ _ (by omega) (by omega)) fun s hs => ?_
    exact sum_sim G c s hs false

theorem group_sim (T : Table) (top : Usize) (all fair : Slice B) {l d : List B} (hl : all.val = l) (hd : fair.val = d) (below : Value B)
    (w : ℕ) (h : Fit T w) (ha : l.length = 2 ^ w) (h1 : 1 ≤ d.length) (ht : d.length ≤ top.val + 1) (h64 : top.val < 64) :
    Sim (tables.group G c (T, top) all fair below) (group (calls G) T top.val l d below c) Eq := by
  subst hl hd
  have h7 : 2 ^ w ≤ 128 := Nat.pow_le_pow_right (by norm_num) h.cells.2.2
  have hc := h.cells.1
  unfold tables.group group
  simp only [uncurry_apply_pair, run_bind]
  refine .bind' (prefixes_sim G c fair h1) ?_
  rintro ⟨zeros, c2⟩ ⟨z, _⟩ ⟨e3, e4, rfl⟩
  simp only [List.map_id] at e3 e4
  subst e3
  simp only [uncurry_apply_pair]
  refine .step (new_spec _) fun t ht => ?_
  rw [foldlM_run, List.range_eq_range']
  refine .bind' (R := fun a b => Built 64 (a.2, a.1) b)
    (Sim.loop _ _ (fun k s t => Built k (s.2, s.1) t) _ fair.len ?_ ?_ _ 0#usize _ _ (by simp) ⟨ht.1, ht.2, rfl⟩) ?_
  · rintro i it it' ⟨c, t⟩ ⟨u, c'⟩ hi e ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    subst e1 e3
    have hi : i.val < fair.val.length := by simpa using hi
    simp only [tables.group_loop.body, e, bind_tc_ok, uncurry_apply_pair, ite_bind, run_map, run_bind]
    refine .bind' (first_sim G c fair _ (deref_val zeros) i hi e4) ?_
    rintro ⟨x, c1⟩ _ rfl
    simp only [uncurry_apply_pair]
    refine .step (P := fun n => n.val = top.val - i.val) (by step*) fun a ha' => ?_
    refine .step (thresholds_spec T a (by omega) (by omega)) fun y hy => ?_
    refine .bind' (function_sim G c1 all y _ w h.cells.2.2 ha fun j hj => by rw [hy j (by omega), ha']) ?_
    rintro ⟨s, c2⟩ _ ⟨rfl, -⟩
    refine .last ?_
    simp only [uncurry_apply_pair]
    step with add_spec _ t (.Bits x) s i.val e2 (by omega) as ⟨t', a1, a2⟩
    exact ⟨_, rfl, a1, a2, rfl⟩
  · rintro it it' ⟨c, t⟩ u e h
    exact ⟨_, by simp only [tables.group_loop.body, e, bind_tc_ok, uncurry_apply_pair], h.1, h.2.1.mono (by simp; omega), h.2.2⟩
  rintro ⟨c, t⟩ ⟨_, _⟩ ⟨rfl, s, rfl⟩
  simp only [uncurry_apply_pair]
  refine .step (P := fun n => n.val = fair.val.length - 1) (by step*) fun a ha' => ?_
  refine .step (P := fun x => x = zeros.val[fair.val.length - 1]!) (by step as ⟨x, e⟩; rw [e, index_eq, ha']) fun x hx => ?_
  refine .step (add_spec _ t (.Bits x) below 64 s (by norm_num)) fun t' h' => ?_
  rw [← hx, ← h'.1]
  exact end_sim G c t' (h'.2.2.trans_lt (by norm_num))

theorem keeps_sim (T : Table) (all fair : Slice B) {l : List B} (hl : all.val = l) (w : ℕ) (h : Fit T w) (ha : l.length = 2 ^ w)
    (hf : fair.val.length = T.bits.val) : Sim (tables.keeps G c T all fair) (keeps (calls G) T w l fair.val c) Eq := by
  obtain ⟨f1, f2⟩ := sizes_facts T.bits.val T.bits.val (Nat.clog 2 w + 1) le_rfl (by omega)
  have h64 := h.bits
  unfold tables.keeps keeps
  refine .step (groups_spec T w h) fun v hv => ?_
  rw [← hv] at f1 f2 ⊢
  rw [run_map, foldlM_index, foldlM_run, nats_length]
  refine Sim.right (R := fun a b => a.1 = b.1.1 ∧ a.2 = b.2) (Sim.loop _ _
    (fun k s t => s.1 = t.2 ∧ s.2.1 = t.1.1 ∧ s.2.2.val = t.1.2 ∧ t.1.2 = ((nats v.val).drop k).sum) _ v.len ?_ ?_ _ 0#usize _ _ (by simp)
      ⟨rfl, rfl, rfl, by simpa using f2.symm⟩) fun a b r => ⟨_, rfl, Prod.ext r.1 r.2⟩
  · rintro i it it' ⟨c, below, n⟩ ⟨⟨_, _⟩, _⟩ hi e ⟨rfl, rfl, rfl, e3⟩
    have hi : i.val < v.val.length := by simpa using hi
    have hi' : i.val < (nats v.val).length := by simpa using hi
    have e4 : n.val = (nats v.val)[i.val]! + ((nats v.val).drop (i.val + 1)).sum := by
      rw [← index_eq _ _ hi', ← List.sum_cons, ← List.drop_eq_getElem_cons]; exact e3
    have e5 : n.val ≤ T.bits.val := by rw [← f2, ← List.sum_take_add_sum_drop _ i.val]; dsimp only at e3; omega
    have e6 : 1 ≤ (nats v.val)[i.val]! := by rw [← index_eq _ _ hi']; exact f1 _ (List.getElem_mem _)
    simp only [tables.keeps_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun x => x.val = (nats v.val)[i.val]!) (by step as ⟨x, e⟩; simp [e, nats, hi]) fun x hx => ?_
    rw [← hx] at e4 e6 ⊢
    refine .step (P := fun a => a.val = n.val - x.val) (by step*) fun a ha' => ?_
    refine .step (P := fun a => a.val = T.bits.val - 1) (by step*) fun b hb => ?_
    refine .step (P := fun d => d.val = T.bits.val - 1 - (n.val - x.val))
      (by have : a.val ≤ b.val := by omega
          step as ⟨d, e, _⟩; omega) fun d hd => ?_
    refine .step (P := fun s => s.val = (fair.val.take n.val).drop (n.val - x.val))
      (by have : a.val ≤ n.val ∧ n.val ≤ fair.length := by simp only [Slice.length]; omega
          step as ⟨s, e, _⟩; rw [e, ha', List.slice, List.drop_take]) fun s hs => ?_
    rw [← hd]
    refine .bind' (group_sim G c T d all s hl hs below w h ha (by simp; omega) (by simp; omega) (by omega)) ?_
    rintro ⟨y, c1⟩ _ rfl
    exact .ret ⟨_, rfl, rfl, rfl, ha', by dsimp only; omega⟩
  · rintro it it' ⟨c, below, n⟩ u e h
    exact ⟨(below, c), by simp only [tables.keeps_loop.body, e, bind_tc_ok, uncurry_apply_pair], h.2.1, h.1⟩

theorem alias_sim (T : Table) (functions : Slice U128) (index fair : Slice B) (h : Fit T index.val.length)
    (hf : fair.val.length = T.bits.val) :
    Sim (tables.alias G c T functions index fair) («alias» (calls G) T (functions.val.map (·.val.testBit)) index.val fair.val c)
      (Made functions.val.length fun t => other T 0 = 0 → (∀ φ ∈ functions.val, φ.val.testBit 0 = false) → t.one = false) := by
  unfold tables.alias «alias»
  rw [run_bind]
  refine .bind' (products_sim G c index h.cells.2.1 h.cells.2.2) ?_
  rintro ⟨all, c1⟩ ⟨l, _⟩ ⟨e1, e2, rfl⟩
  simp only [List.map_id] at e1 e2
  subst e1
  simp only [uncurry_apply_pair, run_bind]
  refine .bind' (keeps_sim G c1 T _ fair (deref_val all) _ h e2 hf) ?_
  rintro ⟨R, c2⟩ _ rfl
  simp only [uncurry_apply_pair]
  rw [mapM_eq, List.foldlM_map, foldlM_index, foldlM_run]
  refine Sim.loop _ _ (fun k (s : C × _) t => Made k (fun t => other T 0 = 0 → (∀ φ ∈ functions.val, φ.val.testBit 0 = false) → t.one = false)
    (s.2, s.1) t) _ functions.len ?_ ?_ _ 0#usize _ _ (by simp) (by simp [Made, Same])
  · rintro i it it' ⟨c, out⟩ ⟨u, c'⟩ hi e hm
    obtain rfl : c = c' := hm.1.2.2
    have ho : out.val.length = i.val := hm.1.2.1
    have hi : i.val < functions.val.length := by simpa using hi
    have ha : all.deref.val.length = 2 ^ index.val.length := by rw [deref_val, e2]
    simp only [tables.alias_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map, run_bind, bind_assoc]
    refine .step (P := fun x => x = functions.val[i.val]!) (by step as ⟨x, e⟩; rw [e, index_eq]) fun φ hφ => ?_
    refine .step (aliased_spec T φ _ h) fun y hy => ?_
    refine .step (new_spec _) fun t ht => ?_
    refine .step (P := fun x => x = φ) (by step as ⟨x, e⟩; rw [e, hφ, index_eq]) fun _ e => ?_
    subst e
    simp only [lift, bind_tc_ok]
    rw [← hφ, ← deref_val all]
    refine .bind' (function_sim G c _ _ _ _ h.cells.2.2 ha fun j hj => by rw [UScalar.val_xor, Nat.testBit_xor, hy j hj]) ?_
    rintro ⟨gap, c1⟩ _ ⟨rfl, g1⟩
    simp only [uncurry_apply_pair]
    refine .bind' (function_sim G c1 _ _ _ _ h.cells.2.2 ha hy) ?_
    rintro ⟨x, c2⟩ _ ⟨rfl, g2⟩
    refine .last ?_
    simp only [uncurry_apply_pair]
    step with add_spec _ t R gap 0 ht.2 (by omega) as ⟨t1, a1, a2⟩
    step with add_spec _ t1 (.Fixed true) x 1 a2 (by omega) as ⟨t2, a3, a4⟩
    step as ⟨out', e'⟩
    rw [a1, ht.1] at a3
    refine ⟨_, rfl, a3 ▸ hm.push (a4.mono (by norm_num)) (fun h0 h1 => ?_) e'⟩
    have z : (functions.val[i.val]!).val.testBit 0 = false := h1 _ (by rw [← index_eq _ _ hi]; exact List.getElem_mem _)
    rw [show t2.one = (form t2).one from rfl, a3]
    simp only [coeff_zero, h0, hφ, z] at g1 g2
    split at g1 <;> split at g2 <;> (obtain ⟨_, rfl⟩ := g1; obtain ⟨_, rfl⟩ := g2)
    all_goals cases R <;> simp [Form.add, Form.zero] <;> split <;> rfl
  · rintro it it' ⟨c, out⟩ u e h
    exact ⟨_, by simp only [tables.alias_loop.body, e, bind_tc_ok, uncurry_apply_pair], h⟩

theorem ends_sim (terms : alloc.vec.Vec (Terms B)) (h : ∀ t ∈ terms.val, Short t 256) :
    Sim (tables.ends G c terms) ((terms.val.map form).mapM (settle (calls G)) c) (Same id terms.val.length) := by
  let : Inhabited (Terms B) := ⟨⟨.new _, .new _, false⟩⟩
  unfold tables.ends
  rw [mapM_eq, List.foldlM_map, foldlM_index, foldlM_run]
  refine Sim.loop _ _ (fun k (s : C × alloc.vec.Vec (Terms B) × _) t => s.2.1.val.length = terms.val.length ∧
    (∀ j, k ≤ j → s.2.1.val[j]? = terms.val[j]?) ∧ Same id k (s.2.2, s.1) t) _ terms.len ?_ ?_ _ 0#usize _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by simp [Same, alloc.vec.Vec.with_capacity]⟩
  · rintro i it it' ⟨c, v, out⟩ ⟨u, c'⟩ hi e ⟨k1, k2, e1, e2, e3⟩
    simp only [List.map_id] at k1 k2 e1 e2 e3
    subst e1 e3
    have hi : i.val < terms.val.length := by simpa using hi
    simp only [tables.ends_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun x => x.1 = terms.val[i.val]! ∧ ∀ y, (x.2 y).val = v.val.set i.val y) ?_ ?_
    · step as ⟨x, a1, a2⟩
      have := k2 _ le_rfl
      simp_all
    rintro ⟨t, back⟩ ⟨a1, a2⟩
    dsimp only at a1 a2
    simp only [uncurry_apply_pair]
    refine .step (new_spec _) fun t0 _ => ?_
    simp only [core.mem.replace, uncurry_apply_pair]
    rw [← a1]
    refine .bind' (end_sim G c t ((h t (by rw [a1, ← index_eq _ _ hi]; exact List.getElem_mem _)).2.trans_lt (by norm_num))) ?_
    rintro ⟨x, c1⟩ _ rfl
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨out', e'⟩
    refine ⟨_, rfl, by simp [a2, k1], fun j hj => ?_, by simp [Same, e', e2]⟩
    rw [← k2 j (by omega)]
    exact (congrArg (·[j]?) (a2 t0)).trans (List.getElem?_set_ne (by omega))
  · rintro it it' ⟨c, v, out⟩ u e h
    exact ⟨_, by simp only [tables.ends_loop.body, e, bind_tc_ok, uncurry_apply_pair], h.2.2⟩

theorem cells_sim (all : Slice B) {l : List B} (hl : all.val = l) (w : ℕ) (h1 : 1 ≤ w) (hw : w ≤ 7) (ha : l.length = 2 ^ w) :
    Sim (tables.cells G c all) ((List.range (2 ^ w)).mapM (fun x => function (calls G) l (· = x)) c)
      fun a b => Same id (2 ^ w) a b ∧ ∀ x ∈ a.1.val, ∃ y, x = .Bits y := by
  subst hl
  have h7 : 2 ^ w ≤ 128 := Nat.pow_le_pow_right (by norm_num) hw
  have h2 : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
  unfold tables.cells
  rw [mapM_eq, foldlM_run, List.range_eq_range']
  refine Sim.loop _ _ (fun k (s : C × _) t => Same id k (s.2, s.1) t ∧ ∀ x ∈ s.2.val, ∃ y, x = Value.Bits y) _ all.len ?_ ?_ _ 0#usize _ _
    (by simp [ha]) (by simp [Same, alloc.vec.Vec.with_capacity])
  · rintro i it it' ⟨c, out⟩ ⟨u, c'⟩ hi e ⟨⟨e1, e2, e3⟩, k⟩
    simp only [List.map_id] at e1 e2 e3 k
    subst e1 e3
    have hi : i.val < 2 ^ w := by simpa [ha] using hi
    simp only [tables.cells_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun y => y.val = 2 ^ i.val) ?_ fun y hy => ?_
    · step as ⟨y, a, _⟩
      rw [a, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by rw [U128.size, U128.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (by simp; omega))]
    refine .bind' (function_sim G c all y _ w hw ha fun j _ => by rw [hy, Nat.testBit_two_pow]; simp [eq_comm]) ?_
    rintro ⟨x, c1⟩ _ ⟨rfl, g⟩
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨out', e'⟩
    refine ⟨_, rfl, by simp [Same, e', e2], fun z hz => ?_⟩
    rcases List.mem_append.1 (e' ▸ hz) with m | m
    · exact k z m
    · rw [if_neg] at g
      · exact List.mem_singleton.1 m ▸ g
      · rw [List.map_eq_nil_iff, List.filter_eq_nil_iff, ha]
        exact fun f => f (2 ^ w - 1) (List.mem_range'_1.2 (by omega)) (coeff_cell w (by omega) _ hi)
  · rintro it it' ⟨c, out⟩ u e h
    exact ⟨(out, c), by simp only [tables.cells_loop.body, e, bind_tc_ok, uncurry_apply_pair], by simpa [ha] using h⟩

omit [Inhabited B] in
theorem linear_add (t : Form B) (x) (h : t.linear ≠ []) : (t.add x).linear ≠ [] := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp only [Form.add] <;> (try split) <;> simp [h]
omit [Inhabited B] in
theorem verdict_linear (hot above : List (Value B)) (k j : ℕ) (h : ∀ x ∈ hot, ∃ y, x = .Bits y) (h0 : 0 < hot.length) :
    (verdict hot above k j).linear ≠ [] := by
  obtain ⟨y, e⟩ := h _ (List.getElem_mem (Nat.mod_lt (j + k) h0))
  simp only [verdict, List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ h0), e]
  simp [Form.add]

theorem verdicts_sim (T : Table) (k : Usize) (cell index fair : Slice B) (h : Fit T index.val.length)
    (hf : fair.val.length = T.bits.val) (hc : cell.val.length = index.val.length) (hk : k.val < 2 ^ index.val.length) :
    Sim (tables.verdicts G c T k cell (index, fair)) (verdictsBy (calls G) (fun p x c => G.last c (vector p) x) T k.val cell.val index.val fair.val c)
      (Same id (2 ^ index.val.length)) := by
  obtain ⟨hl, w1, w7⟩ := h.cells
  have h7 : 2 ^ index.val.length ≤ 128 := Nat.pow_le_pow_right (by norm_num) w7
  unfold tables.verdicts verdictsBy
  simp only [uncurry_apply_pair, run_bind, hc]
  refine .step (P := fun n => n.val = 2 ^ index.val.length - k.val) (by step*) fun n hn => ?_
  refine .step (least_spec T.cells.len n (by simp; omega) (by simp; omega) (by simp; omega)) fun v hv => ?_
  have hv' : v.deref.val.map (·.val.testBit) = (List.range' 1 (2 ^ index.val.length - k.val - 1)).map
      fun i x => decide (i ≤ x ∧ x < 2 ^ index.val.length) := by rw [deref_val, hv, hn]; simp [hl]
  have hv2 : v.deref.val.length = 2 ^ index.val.length - k.val - 1 := by simpa using congrArg List.length hv'
  rw [← hv']
  refine .bind' (alias_sim G c T _ index fair h hf) ?_
  rintro ⟨terms, c1⟩ ⟨_, _⟩ ⟨⟨rfl, e2, rfl⟩, e3⟩
  simp only [uncurry_apply_pair]
  refine .bind' (ends_sim G c1 terms fun t ht => (e3 t ht).1) ?_
  rintro ⟨above, c2⟩ ⟨_, _⟩ ⟨rfl, e4, rfl⟩
  simp only [uncurry_apply_pair]
  refine .bind' (products_sim G c2 cell (by omega) (by omega)) ?_
  rintro ⟨all, c3⟩ ⟨_, _⟩ ⟨rfl, e5, rfl⟩
  simp only [uncurry_apply_pair, List.map_id] at e2 e4 e5 ⊢
  refine .bind' (cells_sim G c3 _ (deref_val all) _ w1 w7 (by rw [e5, hc])) ?_
  rintro ⟨hot, c4⟩ ⟨_, _⟩ ⟨⟨rfl, e6, rfl⟩, e7⟩
  simp only [uncurry_apply_pair, List.map_id] at e6 e7 ⊢
  rw [mapM_eq, foldlM_run, List.range_eq_range']
  refine Sim.loop _ _ (fun k (s : C × _) t => Same id k (s.2, s.1) t) _ T.cells.len ?_ ?_ _ 0#usize _ _ (by simp [hl]) (by simp [Same])
  · rintro i it it' ⟨c, out⟩ ⟨u, c'⟩ hi e ⟨e1, e8, e9⟩
    simp only [List.map_id] at e1 e8 e9
    subst e1 e9
    have hi : i.val < 2 ^ index.val.length := by simpa [hl] using hi
    simp only [tables.verdicts_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (verdict_spec _ _ _ k i (by rw [deref_val]; omega) (by rw [deref_val]; omega) (by rw [deref_val]; omega)
      (by simp only [deref_val]; omega)) fun t ht => ?_
    simp only [deref_val] at ht
    rw [← ht.1, kept, run_bind, bind_assoc]
    refine .bind' (form_sim G c t none (ht.2.2.trans_lt (by norm_num)) fun _ => .inr (.inl ?_)) ?_
    · exact (congrArg Form.linear ht.1).trans_ne (verdict_linear _ _ _ _ e7 (by omega))
    rintro ⟨⟨p, l⟩, c1⟩ _ rfl
    refine .bind' (keep_sim { G with keep := G.last } c1 p rfl l) ?_
    rintro ⟨x, c2⟩ _ rfl
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨out', e'⟩
    exact ⟨_, rfl, by simp [Same, e', e8]⟩
  · rintro it it' ⟨c, out⟩ u e h
    exact ⟨(out, c), by simp only [tables.verdicts_loop.body, e, bind_tc_ok, uncurry_apply_pair], by simpa [hl] using h⟩

theorem scripts_holds : Scripts := fun _ _ _ G c index fair =>
  ⟨fun t x h h1 => (form_sim G c t x h h1).eq,
   fun table h => ((rows_sim G c table index fair h).mono fun _ _ r => Prod.ext r.1.1 r.1.2.2).eq,
   fun T h hf => ⟨fun φ => ⟨((alias_sim G c T φ index fair h hf).mono fun _ _ r => Prod.ext r.1.1 r.1.2.2).eq,
      fun h0 h1 _ e => (alias_sim G c T φ index fair h hf).of_ok (P := fun r => ∀ t ∈ r.1.val, t.one = false)
        (fun _ _ r t ht => (r.2 t ht).2 h0 h1) e⟩,
    fun k cell hc hk => ((verdicts_sim G c T k cell index fair h hf hc hk).mono fun _ _ r => Prod.ext (by simpa using r.1) r.2.2).eq⟩⟩

end Refine.Frazil.Tables.Proof
