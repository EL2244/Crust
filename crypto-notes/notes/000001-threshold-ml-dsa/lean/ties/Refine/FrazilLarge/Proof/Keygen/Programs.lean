import Refine.FrazilLarge.Statement.Keygen
import Refine.FrazilLarge.Proof.Batch.Layout
/-! # The programs of key generation follow their scripts -/
noncomputable section
namespace Refine.FrazilLarge.Generation
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical Script
open frazil_large.profile (Profile)
open frazil_large.batch (Builder)
open frazil_large.keygen (First)
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire)
open seed_engine (Abort)
open Refine.Frazil.Tables (Form slice calls other «alias» coeff function form)
open Refine.Frazil.Tables.Proof
open Refine.LargeEngine.Build (word_eq vec_eq word_of_val vec_of_val)
open ControlFlow

theorem linear_eq (w : Wire) : keygen.linear w = ok (linear w) := by rw [keygen.linear, no_form, bind_tc_ok, linear]
theorem into_eq {α : Type} {l : List α} (h : l.length < 2 ^ 30) : (alloc.slice.Slice.into_vec (slice l)).val = l := by
  have := usize_big
  simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, slice]; omega
theorem sum_eq (c : Builder) (l : List Wire) : Builder.Insts.FrazilTablesGatesWire.sum c (slice l) true = sum (l.map (·, 1)) 1 c :=
  congrFun (congrFun (congrFun (congrArg (·.sum) calls_eq) l) true) c
theorem ite_left {α β γ : Type} {c : Prop} [Decidable c] (x : Calls α) (y : α → Calls β) (z : Calls β) (f : β → Calls γ) :
    (if c then x >>= fun a => y a >>= f else z >>= f) = (if c then x >>= y else z) >>= f := by split <;> simp
theorem ite_right {α β γ : Type} {c : Prop} [Decidable c] (x : Calls α) (y : α → Calls β) (z : Calls β) (f : β → Calls γ) :
    (if c then z >>= f else x >>= fun a => y a >>= f) = (if c then z else x >>= y) >>= f := by split <;> simp
theorem masks_sim (n : Usize) (c : Program) (v : alloc.vec.Vec Wire) (h : v.val.length = 2) :
    Sim (keygen.first_loop2 ⟨0#usize, 4#usize⟩ c n v) ((List.replicate 4 ()).mapM (fun _ => chosen .Q .Lanes n.val) c)
      fun a s => a.1 = s.2 ∧ a.2.val = v.val ++ s.1 ∧ s.1.length = 4 := by
  have big := usize_big
  refine (map_loop Eq _ _ _ 0#usize 4#usize c v rfl (by simp; omega) (fun i it it' c w _ _ nx l => ?_) fun it it' c w nx => ?_).mono
    fun a s ⟨h1, m, h2, h3, h4⟩ => by obtain rfl : m = s.1 := by simpa using h3
                                      exact ⟨h1, h2, h4⟩
  · simp only [keygen.first_loop2.body, nx, bind_tc_ok, uncurry_apply_pair, chosen, word_of_val]
    exact .left (.refl _) fun ⟨x, c'⟩ _ e => e ▸ spec_bind (push_ok w x l) fun w' hw => (spec_ok _).2 ⟨x, w', rfl, hw, rfl⟩
  · simp only [keygen.first_loop2.body, nx, bind_tc_ok, uncurry_apply_pair]
theorem mapM_mem {ι β : Type} (l : List ι) (f : ι → Calls β) : ∀ c r, l.mapM f c = ok r → ∀ y ∈ r.1, ∃ i ∈ l, ∃ c c', f i c = ok (y, c') := by
  induction l with
  | nil => intro c r e; obtain rfl : ([], c) = r := by simpa [run_pure] using e
           nofun
  | cons i l ih =>
    intro c r e
    rw [List.mapM_cons, run_bind] at e
    obtain ⟨x, ex, e⟩ := bind_inv e
    obtain ⟨y, e', e⟩ := bind_inv (x := l.mapM f x.2) e
    obtain rfl : (x.1 :: y.1, y.2) = r := by simpa [run_pure] using e
    rintro z (_ | ⟨_, hz⟩)
    · exact ⟨i, List.mem_cons_self, c, x.2, ex⟩
    · exact (ih _ _ e' z hz).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
theorem grow_length {ι β : Type} (l : List ι) (g : List β → ι → Calls β) : ∀ u c r, l.foldlM (fun u i => (u ++ [·]) <$> g u i) u c = ok r →
    r.1.length = u.length + l.length := by
  induction l with
  | nil => intro u c r e; obtain rfl : (u, c) = r := by simpa [run_pure] using e
           rfl
  | cons i l ih =>
    intro u c r e
    rw [List.foldlM_cons, run_bind, run_map, bind_assoc] at e
    obtain ⟨x, -, e⟩ := bind_inv e
    rw [bind_tc_ok] at e
    rw [ih _ _ _ e]; simp; omega
/-- A function that is not constant on the aliases gives a form with a linear part. -/
theorem alias_linear {T fs index fair c s} (e : «alias» gates T fs index fair c = ok s)
    (h : ∀ φ ∈ fs, (List.range' 1 (2 ^ index.length - 1)).filter (coeff fun j => φ (other T j)) ≠ []) : ∀ t ∈ s.1, t.linear ≠ [] := by
  simp only [«alias», run_bind] at e
  obtain ⟨all, ea, e⟩ := bind_inv e
  obtain ⟨R, -, e⟩ := bind_inv e
  have la := grow_length _ _ _ _ _ ea
  intro t ht
  obtain ⟨φ, hφ, c, c', e⟩ := mapM_mem _ _ _ _ e t ht
  rw [run_bind] at e
  obtain ⟨gap, -, e⟩ := bind_inv e
  rw [function, Frazil.Tables.total, show all.1.length - 1 = 2 ^ index.length - 1 by rw [la]; simp, if_neg (by simpa using h φ hφ), Functor.map_map, run_map] at e
  obtain ⟨x, -, e⟩ := bind_inv e
  obtain ⟨rfl, -⟩ : _ = t ∧ _ := by simpa using e
  simp [Form.add]
theorem nine_cells : keygen.NINE ⦃ a => nine.cells.val = a.val ⦄ ∧ Frazil.Tables.Fit nine 4 ∧
    ∀ i < 4, (List.range' 1 (2 ^ 4 - 1)).filter (coeff fun j => decide (other nine j < 2 ^ 4 ∧ (other nine j).testBit i)) ≠ [] := by
  obtain ⟨l, this, rfl⟩ : ∃ l, nine.cells.val = l ∧ l = [(855175710492#u64, 7#u8), (855175710492#u64, 7#u8), (855175710492#u64, 7#u8),
      (855175710492#u64, 8#u8), (855175710492#u64, 8#u8), (855175710492#u64, 8#u8), (855175710492#u64, 7#u8), (977343669134#u64, 8#u8), (0#u64, 8#u8),
      (0#u64, 0#u8), (0#u64, 1#u8), (0#u64, 2#u8), (0#u64, 3#u8), (0#u64, 4#u8), (0#u64, 5#u8), (0#u64, 6#u8)] := by
    have := usize_big
    exact ⟨_, rfl, by rw [nine, LargeEngine.vec, dif_pos (by simp; omega), alloc.vec.Vec.from_val]; rfl⟩
  refine ⟨?_, ⟨by simp [this], by simp [nine], ?_⟩, ?_⟩
  · rw [this]; simp [keygen.NINE, keygen.KEEP, Array.index_usize, Array.make]
  all_goals unfold other; rw [this]; decide +kernel

variable [W : Fact Words64]
theorem wires_spec (p : Profile) (hp : Seated p) : keygen.wires p ⦃ r => r.val = wiresOf p ∧ r.val ≤ 708 ⦄ := by
  have big := Build.umax
  have V := hp.values
  have top : upTo 2816 (valuesOf p) ≤ 704 := by
    unfold upTo
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  unfold keygen.wires wiresOf
  cases p.absent <;> simp only [Std.lift, bind_tc_ok]
  all_goals
    have one : (UScalar.cast_fromBool .Usize true).val = 1 ∧ (UScalar.cast_fromBool .Usize false).val = 0 := by simp
    obtain ⟨_, _⟩ := one
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp at ha
    simp [ha] at hb
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    replace hc : c.val = upTo 2816 (valuesOf p) := by rw [hc, hv, Calls.BOTH_val]; rfl
    step as ⟨d, hd⟩
    rw [hb] at hd
    have : d.val * b.val ≤ 708 := by rw [hb]; omega
    step as ⟨r, hr⟩
    simp only [Bool.false_eq_true, if_false, if_true, ← hc]
    refine ⟨?_, by omega⟩
    rw [hr, hd, hb]; simp [upTo, Nat.mul_comm]

theorem first_eq (p : Profile) (hp : Seated p) : keygen.first p = (Program.new p.terms >>= ends (first p)) := by
  have big := Build.umax
  obtain ⟨n, en, hn, most⟩ := spec_imp_exists (wires_spec p hp)
  obtain ⟨⟨a, ea, ha⟩, fit, varies⟩ := And.imp_left spec_imp_exists nine_cells
  obtain ⟨f, ef, hf⟩ := spec_imp_exists (digits_spec 4#usize (by simp))
  obtain ⟨q, eq, hq⟩ := spec_imp_exists (Usize.div_spec profile.BOTH (y := 4#usize) (by simp))
  replace hq : q.val = 704 := by rw [hq, Calls.BOTH_val]; rfl
  have tests : keygen.TESTS = word 12 := word_eq (by simp [keygen.TESTS])
  refine Sim.to_eq ?_
  unfold keygen.first
  refine .bind' (.refl _) ?_
  rintro c _ rfl
  simp only [en, ea, ef, Std.lift, bind_tc_ok, Build.toVec_eq (BuiltinClone _) fun _ => rfl, to_slice_val, ← ha, vec_of_val, Script.ends, first, ← hn, run_bind,
    bind_assoc, ite_left, linear_eq, no_form, keep_eq, make_slice, Calls.PLACES_zero, Calls.PLACES_one, core.num.U64.wrapping_neg, tests]
  refine .bind' (bits_sim c 44#usize n (by simp; omega)) ?_
  rintro ⟨x, c⟩ ⟨_, _⟩ ⟨rfl, lx, rfl⟩
  replace lx : x.val.length = 44 := lx
  refine .step (P := fun s => s.val = x.val.take 4) (by step as ⟨s, hs, _⟩; simpa [List.slice] using hs) fun s1 h1 => ?_
  refine .step (P := fun s => s.val = x.val.drop 4) (by step as ⟨s, hs, _⟩; exact hs) fun s2 h2 => ?_
  refine .bind' ((digit_forms_sim c nine 4#usize s1 s2 fit lx h1 h2 hf).also (fun a => ∀ t ∈ a.1.val.map form, t.linear ≠ [])
    (fun s => ∀ t ∈ s.1, t.linear ≠ []) (fun a s h => by rw [h.1.1]) fun s e => alias_linear e fun φ hφ => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
    rw [width_eq fit] at hi ⊢
    rw [List.length_take, lx]
    exact varies i (List.mem_range.1 hi)
  rintro ⟨sums, c⟩ ⟨_, _⟩ ⟨⟨⟨rfl, ls, rfl⟩, short⟩, lin⟩
  refine .bind' (lift_sim c .Wide 0#usize n sums none _ (by simp [bitsOf]) (fun t ht => ⟨(short t ht).1, fun _ => .inl (lin _ (List.mem_map_of_mem ht))⟩)
    (by simp [bitsOf] at ls ⊢; omega) (by simp)) ?_
  rintro ⟨c, ps⟩ ⟨_, _⟩ ⟨rfl, e, -⟩
  obtain rfl : ps.val = _ := e
  iterate 2 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
  refine .bind' (R := Eq) (of_eq (by rw [Script.part, Build.word_zero, ← word_eq Calls.BOTH_val])) ?_
  rintro ⟨equal, c⟩ _ rfl
  refine .bind' (R := Eq) (of_eq ?_) ?_
  · unfold keygen.lasting
    split
    · simp only [linear_eq, eq, bind_tc_ok, pair_eq, run_bind, Script.part, Build.word_zero, ← word_eq hq]; rfl
    · rfl
  rintro ⟨stored, c⟩ _ rfl
  simp only [uncurry_apply_pair, sum, Script.part, join, byValues, Script.star, List.map_cons, List.map_nil, long_one, long_zero, Build.word_zero,
    ← long_eq (x := 12#u64) (n := 12) rfl, ← word_eq (x := 1280#usize) (n := 1280) rfl, ← word_eq (x := 1536#usize) (n := 1536) rfl,
    ← word_eq (x := 256#usize) (n := 256) rfl, ← word_eq (x := 11#usize) (n := 11) rfl, ← word_eq Calls.GAMMA_val,
    ← long_eq (x := ⟨-(4#u64).bv⟩) (n := 2 ^ 64 - 4) rfl]
  iterate 7 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
  refine .bind' (map_loop Eq _ _ _ 1#usize profile.GAMMA _ _ (by simp) (by simp; omega) ?_ ?_) ?_
  · intro i it it' c v lo hi nx l
    replace lo : 1 ≤ i.val := lo
    rw [Calls.GAMMA_val] at hi
    rw [show (List.range' 1 127)[i.val - (1#usize).val]! = i.val by rw [getElem!_pos _ _ (by simp; omega)]; simp; omega]
    simp only [keygen.first_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, run_map, Script.part, word_of_val, Build.word_one]
    refine .bind' (.refl _) ?_
    rintro ⟨x, c'⟩ _ rfl
    exact .step (push_ok v _ l) fun v' hv => .ret ⟨_, v', rfl, hv, rfl⟩
  · intro it it' c w nx
    simp only [keygen.first_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
  rintro ⟨c, squares⟩ ⟨_, _⟩ ⟨rfl, m, h1, h2, -⟩
  obtain rfl : squares.val = m := h1
  obtain rfl : squares.val = _ := by simpa using h2
  simp only [uncurry_apply_pair, Script.products, vec_of_val]
  iterate 2 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
  rw [mapM_eq (List.range 64), List.range_eq_range', foldlM_run]
  let I (n : ℕ) (s : Builder × alloc.vec.Vec (Wire × Wire) × alloc.vec.Vec Wire) (t : List (Wire × Wire × Wire) × Program) : Prop :=
    s.1 = t.2 ∧ s.2.1.val = t.1.map (·.2) ∧ s.2.2.val = t.1.map (·.1) ∧ t.1.length = n
  refine .bind' (Sim.loop _ _ I (I 64) 64#usize ?_ ?_ _ 0#usize _ _ rfl ⟨rfl, rfl, rfl, rfl⟩) ?_
  · rintro i it it' ⟨c, u, v⟩ ⟨t, _⟩ hi nx ⟨rfl, h1, h2, h3⟩
    replace hi : i.val < 64 := hi
    dsimp only at h1 h2 h3
    have : u.val.length ≤ 64 ∧ v.val.length ≤ 64 := by rw [h1, h2]; simp; omega
    simp only [keygen.first_loop1.body, nx, bind_tc_ok, uncurry_apply_pair, run_map]
    exact .right (drawn_sim (R := fun r s => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' (t ++ [s.1], s.2)) c i 1#usize hi _ fun l x c =>
      spec_bind (push_ok u x (by omega)) fun u' hu => spec_bind (push_ok v l.bit (by omega)) fun v' hv =>
        (spec_ok _).2 ⟨_, rfl, rfl, by simp [hu, h1], by simp [hv, h2], by simp [h3]⟩) fun _ _ h => ⟨_, rfl, h⟩
  · rintro it it' ⟨c, u, v⟩ t nx h
    exact ⟨_, by simp only [keygen.first_loop1.body, nx, bind_tc_ok, uncurry_apply_pair], h⟩
  rintro ⟨c, ps, bs⟩ ⟨drawn, _⟩ ⟨rfl, e1, e2, -⟩
  rw [← vec_eq e1, ← vec_eq e2, show ([(Ring.Wide, false), (.Wide, true), (.Q, false), (.Q, false), (.Q, false), (.Q, false), (.Q, true)] : List (Ring × Bool)) =
    (.Wide, false) :: (.Wide, true) :: ((List.replicate 4 ()).map (fun _ => (.Q, false)) ++ [(.Q, true)]) from rfl]
  simp only [List.mapM_cons, List.mapM_append, List.mapM_map, List.mapM_nil, run_bind, bind_assoc, run_pure, bind_tc_ok, Function.comp_def, if_true,
    Bool.false_eq_true, if_false]
  refine .bind' (.refl _) ?_
  rintro ⟨ρ, c⟩ _ rfl
  refine .bind' (R := Eq) (of_eq (by rw [chosen, word_of_val])) ?_
  rintro ⟨w1, c⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro ⟨w2, c⟩ _ rfl
  refine .bind' (masks_sim n c _ (by rw [into_eq (by simp)]; rfl)) ?_
  rintro ⟨c, ms⟩ ⟨l, _⟩ ⟨rfl, e3, ll⟩
  rw [into_eq (by simp)] at e3
  refine .bind' (.refl _) ?_
  rintro ⟨w3, c⟩ _ rfl
  refine .step (push_ok ms w3 (by rw [show ms.val = _ from e3]; simp at ll ⊢; omega)) fun ms' e4 => ?_
  refine .bind' (R := Eq) (of_eq (by rw [source, ← word_eq Calls.WHOLE_val])) ?_
  rintro ⟨seed, c⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro (P | e) _ rfl <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] <;> refine .ret ?_
  · rw [vec_eq (e4.trans (by rw [show ms.val = _ from e3]))]; rfl
  · rfl

omit W in
theorem levels_loop_eq (c lt eq h) : keygen.second_loop c lt eq h = keygen.second_loop.body c lt eq h >>= fun r => match r with
    | cont x => keygen.second_loop x.1 x.2.1 x.2.2.1 x.2.2.2
    | done x => ok x := by
  unfold keygen.second_loop
  rw [loop.eq_def]
  exact bind_congr (m := Result) fun r => by cases r <;> rfl
omit W in
theorem levels_sim : ∀ (k : ℕ) (h : Usize) c lt eq, h.val = 2 ^ k →
    Sim (keygen.second_loop c lt eq h) (levels ((List.range k).reverse.map fun i => 2 ^ (i + 1)) lt eq c) fun a s => a = (s.2, s.1) := by
  intro k
  induction k with
  | zero =>
    intro h c lt eq e
    rw [levels_loop_eq]
    simp only [keygen.second_loop.body, if_neg (show ¬ h > 1#usize by scalar_tac), bind_tc_ok]
    exact .ret rfl
  | succ k ih =>
    intro h c lt eq e
    have pos := Nat.two_pow_pos k
    obtain ⟨g, eg, hg⟩ := spec_imp_exists (Usize.div_spec h (y := 2#usize) (by simp))
    rw [levels_loop_eq, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, ← e, levels]
    rw [pow_succ] at e
    simp only [keygen.second_loop.body, if_pos (show h > 1#usize by scalar_tac), eg, Std.lift, make_slice, keep_eq, into_eq (l := [_]) (by simp), bind_tc_ok,
      bind_assoc_eq, bind_assoc, run_bind, Script.part, word_of_val, Build.word_zero, ite_right, Build.unc']
    iterate 4 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
    refine .bind' (R := fun a s => a = (s.2, s.1)) ?_ ?_
    · rcases k with _ | k
      · rw [if_neg (by scalar_tac)]; exact .ret rfl
      · rw [if_pos (by rw [pow_succ] at e; have := Nat.two_pow_pos k; scalar_tac), if_neg (by simp [List.range_succ]), run_bind]
        simp only [Script.part, word_of_val, Build.word_zero]
        refine .bind' (.refl _) ?_
        rintro ⟨_, _⟩ _ rfl
        exact .left (.refl _) fun _ _ e => (spec_ok _).2 (e ▸ rfl)
    · rintro _ ⟨same, c⟩ rfl
      exact ih g c _ same (by scalar_tac)
theorem second_eq (p : Profile) (hp : Seated p) : (fun | .Ok x => .Ok (x.1.val, x.2) | .Err e => .Err e) <$> keygen.second p =
    (Program.new p.terms >>= ends (second p)) := by
  have big := Build.umax
  obtain ⟨n, en, hn, most⟩ := spec_imp_exists (wires_spec p hp)
  obtain ⟨m, em, hm⟩ := spec_imp_exists (Usize.mul_spec (x := 4#usize) (y := n) (by simp; omega))
  replace hm : m.val = 4 * wiresOf p := hn ▸ hm
  obtain ⟨T, eT, hT⟩ := spec_imp_exists (Calls.Profile.turns_spec p hp)
  refine Sim.eq ?_
  unfold keygen.second
  refine .bind' (.refl _) ?_
  rintro c _ rfl
  simp only [en, em, eT, Std.lift, bind_tc_ok, Script.ends, second, run_bind, bind_assoc, ite_left, linear_eq, keep_eq, make_slice, sum_eq, given, ← word_eq hm,
    ← word_eq hT, ← word_eq (x := 128#usize) (n := 128) rfl, into_eq (l := [_]) (by simp), run_pure]
  iterate 5 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
  refine .bind' (R := Eq) (of_eq ?_) ?_
  · unfold keygen.turned
    split
    · simp only [linear_eq, Calls.PLACES_zero, bind_tc_ok, pair_eq, run_bind, Script.part, Build.word_zero, ← word_eq (x := 1280#usize) (n := 1280) rfl]; rfl
    · exact turns_eq _ _ _ _ hp
  rintro ⟨_, _⟩ _ rfl
  iterate 3 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
  refine .bind' (levels_sim 6 64#usize _ _ _ rfl) ?_
  rintro _ ⟨_, _⟩ rfl
  refine .bind' (.refl _) ?_
  rintro (P | e) _ rfl <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] <;> exact .ret rfl

omit W in
theorem programs : Programs := fun W p hp => have := Fact.mk W; ⟨first_eq p hp.seated, second_eq p hp.seated⟩

end Refine.FrazilLarge.Generation
