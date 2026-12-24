import Refine.PingoHelped.Proof.Ahead.DeskBase
/-! # Helpers ahead: sums of deposits, place by place -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
variable {Γ : Family}

section Lists
variable {R α β ε : Type} [AddCommMonoid R]
/-- A with W added from its start on. -/
def plus (A W : List R) : List R := A.mapIdx fun x a => a + W.getD x 0
theorem plus_length (A W : List R) : (plus A W).length = A.length := by simp [plus]
theorem plus_nil (A : List R) : plus A [] = A := List.ext_getElem (by simp [plus]) fun _ _ _ => by simp [plus]
theorem zip_plus {A W : List R} (h : W.length = A.length) : List.zipWith (· + ·) A W = plus A W :=
  List.ext_getElem (by simp [plus, h]) fun i h1 h2 => by
    have : i < W.length := by simp at h1; omega
    simp [plus, this]
theorem splice {A W v : List R} {j : ℕ} (hj : j = W.length + v.length) (h : j ≤ A.length) :
    (plus A W).setSlice! W.length (List.zipWith (· + ·) (List.slice W.length j (plus A W)) v) = plus A (W ++ v) := by
  subst hj
  have lz : (List.zipWith (· + ·) (List.slice W.length (W.length + v.length) (plus A W)) v).length = v.length := by simp [List.slice, plus_length]; omega
  refine List.ext_getElem? fun i => ?_
  simp only [List.setSlice!, lz, plus_length, show min v.length (A.length - W.length) = v.length by omega]
  rw [List.take_of_length_le lz.le]
  rcases Nat.lt_or_ge i W.length with c | c
  · rw [List.append_assoc, List.getElem?_append_left (by simp [plus_length]; omega), List.getElem?_take_of_lt c]
    simp [plus, List.getElem?_append_left c]
  have l0 : (List.take W.length (plus A W)).length = W.length := by simp [plus_length]; omega
  rcases Nat.lt_or_ge i (W.length + v.length) with d | d
  · rw [List.getElem?_append_left (by rw [List.length_append, l0, lz]; exact d), List.getElem?_append_right (by omega), l0]
    have : i < A.length := by omega
    have : i - W.length < v.length := by omega
    simp [plus, List.slice, List.getElem?_zipWith, List.getElem?_take, List.getElem?_append_right c, List.getElem?_eq_none c, *]
  · rw [List.getElem?_append_right (by rw [List.length_append, l0, lz]; exact d), List.length_append, l0, lz, List.getElem?_drop,
      show W.length + v.length + (i - (W.length + v.length)) = i by omega]
    simp [plus, List.getElem?_eq_none c, List.getElem?_eq_none (show (W ++ v).length ≤ i by simpa using d)]
theorem sums_snoc (n : ℕ) (l : List (List R)) (w : List R) : plus (sums n l) w = sums n (l ++ [w]) :=
  List.ext_getElem (by simp [plus, sums]) fun _ _ _ => by simp [plus, sums]
theorem sums_nil (n : ℕ) : sums n ([] : List (List R)) = .replicate n 0 := by simp [sums]
theorem sums_length (n : ℕ) (l : List (List R)) : (sums n l).length = n := by simp [sums]
theorem map_splice (f : α → β) (l s : List α) (i : ℕ) : (l.setSlice! i s).map f = (l.map f).setSlice! i (s.map f) := by
  simp [List.setSlice!, List.map_take, List.map_drop]
theorem map_slice (f : α → β) (l : List α) (i j : ℕ) : (List.slice i j l).map f = List.slice i j (l.map f) := by
  simp [List.slice, List.map_take, List.map_drop]
theorem each_snoc {f : α → Except ε β} {l : List α} {j : ℕ} (hj : j < l.length) {X y} (h : (l.take j).mapM f = .ok X) (e : f l[j] = .ok y) :
    (l.take (j + 1)).mapM f = .ok (X ++ [y]) := by
  rw [List.take_succ_eq_append_getElem hj, List.mapM_append, h, List.mapM_cons, e]; rfl
theorem each_stop {f : α → Except ε β} {l : List α} {j : ℕ} (hj : j < l.length) {X a} (h : (l.take j).mapM f = .ok X) (e : f l[j] = .error a) :
    l.mapM f = .error a := by
  rw [← List.take_append_drop j l, List.mapM_append, h, List.drop_eq_getElem_cons hj, List.mapM_cons, e]; rfl
theorem ends_each {p : P β} (h : Ends p) (l : List α) : Ends (l.mapM fun _ => p) := by
  induction l with
  | nil => exact ends_pure _
  | cons a l ih => rw [List.mapM_cons]; exact h.bind fun _ => ih.bind fun _ => ends_pure _
end Lists
theorem holds_splice {l s A S} (h : Holds l A) (g : Holds s S) (i : ℕ) : Holds (l.setSlice! i s) (A.setSlice! i S) := by
  refine ⟨fun x hx => ?_, by rw [map_splice, h.2, g.2]⟩
  simp only [List.setSlice!, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  exacts [h.1 x (List.mem_of_mem_take hx), g.1 x (List.mem_of_mem_take hx), h.1 x (List.mem_of_mem_drop hx)]
theorem holds_slice {l A} (h : Holds l A) (i j : ℕ) : Holds (List.slice i j l) (List.slice i j A) :=
  ⟨fun x hx => h.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), by rw [map_slice, h.2]⟩
theorem ends_pair (τ : Tower) (n n' : ℕ) : Ends (pair τ n n') := fun s => by rw [pair_run]; nofun

theorem add_each_spec (hw : Words64) (τ : Tower) (x : Slice (alloc.vec.Vec U8)) (a : Slice field.Fe) (b : Slice binary.Big) {A C} (ha : Holds a.val A)
    (hb : HoldsL τ b.val C) (l1 : A.length < 2 ^ 40) (l2 : C.length < 2 ^ 40) : coordinator.add_each x a b ⦃ r a' b' => Res (fun _ y =>
      Holds a'.val (plus A (sums A.length (y.map (·.1)))) ∧ HoldsL τ b'.val (plus C (sums C.length (y.map (·.2))))) r
      ((owned x.val).mapM (front · (pair τ A.length C.length))) ⦄ := by
  have step {R : Type} [AddCommMonoid R] (A : List R) (l : List (List R)) (w : List R) : plus (plus A (sums A.length l)) w = plus A (sums A.length (l ++ [w])) :=
    List.ext_getElem (by simp [plus]) fun i h1 _ => by
      have : i < A.length := by simpa [plus] using h1
      simp [plus, sums, this, add_assoc]
  have zero {R : Type} [AddCommMonoid R] (A : List R) : plus A (sums A.length []) = A :=
    List.ext_getElem (by simp [plus]) fun i h1 h2 => by simp [plus, sums, h2]
  unfold coordinator.add_each coordinator.add_each_loop
  refine span_loop stepsSize _ (fun k (u : Slice field.Fe × Slice binary.Big) => ∃ y, ((owned x.val).take k).mapM (front · (pair τ A.length C.length)) = .ok y ∧
    Holds u.1.val (plus A (sums A.length (y.map (·.1)))) ∧ HoldsL τ u.2.val (plus C (sums C.length (y.map (·.2))))) _ _ _ _
    ⟨[], rfl, by simpa [zero] using ha, by simpa [zero] using hb⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ - hi e ⟨y, h1, h2, h3⟩
    have hi : i.val < x.val.length := by simpa using hi
    have hi' : i.val < (owned x.val).length := by simpa using hi
    simp only [coordinator.add_each_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨q, hq⟩
    step with reader_new_spec as ⟨r, _, hr⟩
    rw [show bytes q.deref.val = (owned x.val)[i.val] by simp [owned, hq]] at hr
    refine spec_bind (add_spec hw τ hr u v h2 h3 (by rwa [plus_length]) (by rwa [plus_length])) ?_
    rintro ⟨o, r', u', v'⟩ ⟨w, e1, e2⟩
    rw [plus_length, plus_length] at e1
    rcases o with _ | er <;> rcases w with ez | w <;> try exact e2.elim
    · obtain ⟨-, g1, g2, g3, g4⟩ := e2
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, _, each_snoc hi' h1 (y := w.1) (by rw [front, e1]; rfl), ?_, ?_⟩
      · rw [List.map_append, List.map_singleton, ← step, ← zip_plus g1]; exact g3
      · rw [List.map_append, List.map_singleton, ← step, ← zip_plus g2]; exact g4
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, by rw [each_stop hi' h1 (a := ez) (by rw [front, e1]; rfl)]; exact e2⟩
  · rintro it it' ⟨u, v⟩ e ⟨y, h1, h2⟩
    simp only [coordinator.add_each_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1
    exact ⟨_, rfl, by rw [h1]; exact h2⟩

theorem tags_spec (hw : Words64) (p : Usize) {r s} (h : Left r s) (out : Slice (alloc.vec.Vec U8)) {n : ℕ} (ln : out.val.length = n)
    (hs : 32 * (if p.val < n then n - 1 else n) ≤ s.length) {L : ℕ} (hL : L < 2 ^ 40) (ho : ∀ o ∈ owned out.val, o.length ≤ L) :
    coordinator.tags p r out ⦃ y r' out' => y = .Ok () ∧ Left r' (s.drop (32 * if p.val < n then n - 1 else n)) ∧ owned out'.val =
      (owned out.val).mapIdx fun a o => if a = p.val then o else o ++ (s.drop (32 * if a < p.val then a else a - 1)).take 32 ⦄ := by
  have := hw.max
  unfold coordinator.tags coordinator.tags_loop
  refine index_loop _ (fun k (u : wire.Reader × Slice (alloc.vec.Vec U8)) => Left u.1 (s.drop (32 * if p.val < k then k - 1 else k)) ∧ owned u.2.val =
    (owned out.val).mapIdx fun a o => if a = p.val ∨ k ≤ a then o else o ++ (s.drop (32 * if a < p.val then a else a - 1)).take 32) _ _ _ _ (by simp)
    ⟨by simpa using h, List.ext_getElem (by simp) fun _ _ _ => by simp⟩ ?_ ?_
  · rintro a it it' ⟨r, u⟩ ha e ⟨h1, h2⟩
    have ha : a.val < n := by simpa [ln] using ha
    dsimp only at h1 h2
    have lu : u.val.length = n := by simpa [ln] using congrArg List.length h2
    simp only [coordinator.tags_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : a.val ≠ p.val := by scalar_tac
      step as ⟨v, back, hv, hback⟩
      have ev : bytes v.val = (owned out.val)[a.val]'(by simp; omega) := by
        have := congrArg (·[a.val]?) h2
        simpa [owned, hv, lu, ln, ha] using this
      have lv : v.val.length ≤ L := by rw [← bytes_length, ev]; exact ho _ (List.getElem_mem _)
      refine spec_bind (take_spec h1 32#usize) ?_
      rintro ⟨r1, r2⟩ ⟨-, h3⟩
      have c : (32#usize).val ≤ (s.drop (32 * if p.val < a.val then a.val - 1 else a.val)).length := by
        rw [List.length_drop]; show 32 ≤ _; split_ifs at hs ⊢ <;> omega
      simp only [c, if_true] at h3
      rcases r1 with t | er <;> try exact h3.1.elim
      obtain ⟨et, h4⟩ := h3
      have et : bytes t.val = (s.drop (32 * if p.val < a.val then a.val - 1 else a.val)).take 32 := et
      have lt : t.val.length ≤ 32 := by rw [← bytes_length, et]; simp
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step with extend_spec v t (by omega) as ⟨w, hw'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [List.drop_drop] at h4
        convert h4 using 2; show _ = _ + 32; split_ifs <;> omega
      · rw [hback, Slice.set_val_eq, owned, List.map_set, ← owned, h2, hw', bytes_append, ev, et]
        refine List.ext_getElem (by simp) fun j j1 j2 => ?_
        rw [List.getElem_set]
        split
        · subst j
          rw [List.getElem_mapIdx, if_neg (show ¬ (a.val = p.val ∨ a.val + 1 ≤ a.val) by omega),
            show (if p.val < a.val then a.val - 1 else a.val) = if a.val < p.val then a.val else a.val - 1 by split_ifs <;> omega]
        · simp only [List.getElem_mapIdx]; congr 1; apply propext; omega
    · have q : a.val = p.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, by convert h1 using 3; split_ifs <;> omega, h2.trans (List.ext_getElem (by simp) fun j j1 j2 => ?_)⟩
      simp only [List.getElem_mapIdx]; congr 1; apply propext; omega
  · rintro it it' ⟨r, u⟩ e ⟨h1, h2⟩
    simp only [coordinator.tags_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have m : out.len.val = n := by simp [ln]
    rw [m] at h1 h2
    refine ⟨_, rfl, rfl, h1, h2.trans (List.ext_getElem (by simp) fun j j1 j2 => ?_)⟩
    have : j < n := by simpa [ln] using j1
    simp only [List.getElem_mapIdx]; congr 1; apply propext; omega

variable (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) {Z : Form} {z : Sizes} (hz : IsSizes z Γ Z) (τ : Tower)
include hw hd hz
theorem add_series_spec {r s} (h : Left r s) (a : Slice field.Fe) (b : Slice binary.Big) {A C W} (ha : Holds a.val A) (hb : HoldsL τ b.val (plus C W))
    (l1 : A.length = Z.series * Z.ofSeries Γ) (l2 : 1 + Z.series * (1 + Γ.row.active) ≤ C.length) (l3 : W.length = 1) :
    coordinator.add_series z r a b ⦃ y r' a' b' => ∃ w, (many Z.series (pair τ (Z.ofSeries Γ) (1 + Γ.row.active)) s).run = some w ∧
      Res (fun _ v => Left r' v.2 ∧ (v.1.flatMap (·.2)).length = Z.series * (1 + Γ.row.active) ∧ Holds a'.val (plus A (v.1.flatMap (·.1))) ∧
        HoldsL τ b'.val (plus C (W ++ v.1.flatMap (·.2)))) y w ⦄ := by
  have := hw.max; have f := row_facts hd
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := id hz
  have os := (sizes_spec hw hd hz).2.2.2.1
  have ob : Z.ofSeries Γ ≤ 17 * 344 := by
    unfold Form.ofSeries Form.places; exact Nat.mul_le_mul (by omega) (by split <;> omega)
  have key := mapM_loop (fun x => coordinator.add_series_loop.body z.coin z.series z.blocks z.attempts z.holders z.signers x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun _ => pair τ (Z.ofSeries Γ) (1 + Γ.row.active))
    (fun ys t (u : wire.Reader × Slice field.Fe × Slice binary.Big) => Left u.1 t ∧ (ys.flatMap (·.1)).length = ys.length * Z.ofSeries Γ ∧
      (ys.flatMap (·.2)).length = ys.length * (1 + Γ.row.active) ∧ Holds u.2.1.val (plus A (ys.flatMap (·.1))) ∧ HoldsL τ u.2.2.val (plus C (W ++ ys.flatMap (·.2))))
    (fun y w => Res (fun _ v => Left y.2.1 v.2 ∧ (v.1.flatMap (·.2)).length = Z.series * (1 + Γ.row.active) ∧ Holds y.2.2.1.val (plus A (v.1.flatMap (·.1))) ∧
      HoldsL τ y.2.2.2.val (plus C (W ++ v.1.flatMap (·.2)))) y.1 w) z.series (r, a, b) s
    ⟨h, by simp, by simp, by simpa [plus_nil] using ha, by simpa using hb⟩ ?_ ?_
  · rw [z2] at key
    rcases e : (many Z.series (pair τ (Z.ofSeries Γ) (1 + Γ.row.active)) s).run with _ | w
    · exact absurd e (ends_each (ends_pair τ _ _) _ s)
    · unfold many at e
      rw [e] at key
      exact spec_mono (show _ ⦃ _ ⦄ from key) fun y hy => ⟨w, rfl, hy⟩
  · rintro k it it' ⟨r, u, v⟩ ys t hk e ly ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h4 h5
    rw [z2] at hk
    have lu : u.val.length = Z.series * Z.ofSeries Γ := by rw [h4.length, plus_length, l1]
    have lv : v.val.length = C.length := by have := congrArg List.length h5; simpa [plus_length] using this
    have m1 : (k.val + 1) * Z.ofSeries Γ ≤ Z.series * Z.ofSeries Γ := Nat.mul_le_mul_right _ hk
    have m2 : (k.val + 1) * (1 + Γ.row.active) ≤ Z.series * (1 + Γ.row.active) := Nat.mul_le_mul_right _ hk
    have m3 : Z.series * Z.ofSeries Γ ≤ 2 ^ 16 * (17 * 344) := Nat.mul_le_mul z7.1.le ob
    have m4 : Z.series * (1 + Γ.row.active) ≤ 2 ^ 16 * 18 := Nat.mul_le_mul z7.1.le (by omega)
    rw [Nat.succ_mul] at m1 m2
    have one : coordinator.add_one z k r u v ⦃ y r' a' b' => ∃ w, (pair τ (Z.ofSeries Γ) (1 + Γ.row.active) t).run = some w ∧
        Res (fun _ q => Left r' q.2 ∧ q.1.1.length = Z.ofSeries Γ ∧ q.1.2.length = 1 + Γ.row.active ∧ Holds a'.val (plus A (ys.flatMap (·.1) ++ q.1.1)) ∧
          HoldsL τ b'.val (plus C (W ++ ys.flatMap (·.2) ++ q.1.2))) y w ⦄ := by
      unfold coordinator.add_one
      step as ⟨each, e0⟩
      rw [z6] at e0
      step with os as ⟨i, ei⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with os as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      rw [ei] at e1
      rw [e2, e3, Nat.succ_mul] at e4
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i1, i4⟩ u (by scalar_tac) (by show i4.val ≤ u.val.length; omega)) ?_
      rintro ⟨s1, b1⟩ ⟨c1, -, c3⟩
      simp only [uncurry_apply_pair]
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      rw [e0] at e5
      rw [e7, e0, Nat.succ_mul] at e8
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i6, i9⟩ v (by scalar_tac) (by show i9.val ≤ v.val.length; omega)) ?_
      rintro ⟨s2, b2⟩ ⟨d1, -, d3⟩
      simp only [uncurry_apply_pair]
      dsimp only at c1 c3 d1 d3
      have p1 : i1.val = (ys.flatMap (·.1)).length := by rw [h2, ly, e1]
      have p2 : i6.val = (W ++ ys.flatMap (·.2)).length := by rw [List.length_append, h3, ly, l3]; omega
      have n1 : (List.slice i1.val i4.val (plus A (ys.flatMap (·.1)))).length = Z.ofSeries Γ := by simp [List.slice, plus_length]; omega
      have n2 : (List.slice i6.val i9.val (plus C (W ++ ys.flatMap (·.2)))).length = 1 + Γ.row.active := by simp [List.slice, plus_length]; omega
      refine spec_bind (add_spec hw τ h1 s1 s2 (c1 ▸ holds_slice h4 _ _) (by rw [HoldsL, d1, map_slice, h5]) (by rw [n1]; omega) (by rw [n2]; omega)) ?_
      rintro ⟨y, r', a', b'⟩ ⟨w, g1, g2⟩
      rw [n1, n2] at g1 g2
      refine (spec_ok _).2 ⟨w, g1, ?_⟩
      rcases y with _ | _ <;> rcases w with _ | w <;> try exact g2
      obtain ⟨g2, g3, g4, g5, g6⟩ := g2
      refine ⟨g2, g3, g4, ?_, ?_⟩
      · rw [c3, Slice.setSlice!_val, ← splice (j := i4.val) (by omega) (by omega), ← p1]; exact holds_splice h4 g5 _
      · rw [HoldsL, d3, Slice.setSlice!_val, map_splice, h5, g6, p2]; exact splice (by omega) (by omega)
    simp only [coordinator.add_series_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨⟨y, r', a', b'⟩, e1, w, g1, g2⟩ := spec_imp_exists one
    rw [show (⟨z.coin, z.series, z.blocks, z.attempts, z.holders, z.signers⟩ : Sizes) = z from rfl, e1, g1]
    rcases y with _ | er <;> rcases w with ez | w <;> try exact g2.elim
    · obtain ⟨g2, g3, g4, g5, g6⟩ := g2
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact Runs.ok ⟨_, rfl, g2, by simp [h2, g3, Nat.succ_mul], by simp [h3, g4, Nat.succ_mul], by simpa using g5, by simpa using g6⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨_, rfl, g2⟩
  · rintro it it' ⟨r, u, v⟩ ys t e ly ⟨h1, -, h3, h4⟩
    simp only [coordinator.add_series_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by rw [h3, ly, z2], h4⟩

end Refine.PingoHelped.Ahead
