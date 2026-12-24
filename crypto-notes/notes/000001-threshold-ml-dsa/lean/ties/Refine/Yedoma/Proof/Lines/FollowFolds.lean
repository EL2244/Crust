import Refine.Yedoma.Proof.Lines.FollowChain
/-! # The folds, the nonce, the flag, digits, masks and the bits of the key follow their steps -/
namespace Refine.Yedoma.Proof.Follow
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}

theorem mapM_all {α β : Type} {g : α → Does σ β} {l : List α} {m : List β} (P : β → Prop) (run : l.mapM g s = some (m, t))
    (h : ∀ a s b t, g a s = some (b, t) → P b) : ∀ b ∈ m, P b := by
  rw [mapM_as_fold] at run
  refine foldlM_keeps (fun _ a _ => ∀ b ∈ a, P b) run nofun fun i _ a s b t hp e => ?_
  obtain ⟨x, _, e', e⟩ := run_map.1 e
  cases e
  intro b m
  rcases List.mem_append.1 m with m | m
  · exact hp b m
  · cases List.mem_singleton.1 m; exact h _ _ _ _ e'
theorem columnsOf_push {α : Type} {v o : alloc.vec.Vec (alloc.vec.Vec α)} {x y z} (hv : columnsOf v.val = y) (ho : o.val = v.val ++ [x])
    (hx : x.val = z) : columnsOf o.val = y ++ [z] := by simp [ho, ← hv, ← hx, columnsOf]
theorem columnsOf_set {α : Type} {v : alloc.vec.Vec (alloc.vec.Vec α)} {i : Usize} {x : alloc.vec.Vec α} {y z} (hv : columnsOf v.val = y)
    (h : i.val < v.val.length) (hx : x.val = v.val[i.val].val ++ z) : columnsOf (v.set i x).val = y.modify i.val (· ++ z) := by
  subst hv
  apply List.ext_getElem <;> simp [columnsOf, List.getElem_set, List.getElem_modify]
  intro j _
  split <;> simp_all
theorem join_ite {α β : Type} (p : Prop) [Decidable p] (x y : Does σ α) (f : α → Does σ β) :
    (if p then x >>= f else y >>= f) = (if p then x else y) >>= f := by split <;> rfl

include T
theorem complement_f (h : R c s) (a : Slice (Member W)) (i : Usize) {x k y} (ha : a.val = x) (hi : i.val = k)
    (run : G.complement x k s = some (y, t)) : lines.complement I c a i ⦃ r c' => r = y ∧ R c' t ⦄ := by
  subst ha hi
  unfold lines.complement
  unfold Gates.complement at run
  simp only
  split
  · have : i.val < a.val.length := by scalar_tac
    step as ⟨b, hb⟩
    exact no_f T h (by simpa [this, hb] using run)
  · have : a.val.length ≤ i.val := by scalar_tac
    simp only [List.getElem?_eq_none this, Option.elim_none, run_pure] at run
    cases run; exact (spec_ok _).2 ⟨rfl, h⟩

theorem fold_long_f (h : R c s) (x : lines.Word W) (keep : Usize) {k y} (hk : keep.val = k) (hk' : k ≤ 64)
    (run : G.foldLong (wordOf x) k s = some (y, t)) :
    lines.fold_long I c x keep ⦃ r c' => r.val = y ∧ y.length = k ∧ 23 ≤ x.digits.val.length ∧ R c' t ⦄ := by
  simp only [Gates.foldLong, run_bind, run_need, run_map, wordOf] at run
  obtain ⟨_, _, ⟨⟨l1, l2⟩, e⟩, all, u, run, z, _, run', e'⟩ := run
  cases e; cases e'
  unfold lines.fold_long lines.fold_long_loop
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  have : i.val ≤ 126 := by rw [hi, Nat.shiftRight_eq_div_pow]; exact l2
  step
  have lp := map_follows (fun p => lines.fold_long_loop.body I x.digits a p.1 p.2.1 p.2.2) _ _
    (fun p y t => R p.1 t ∧ columnsOf p.2.val = y) (fun p => R p.1 u ∧ columnsOf p.2.val = all) keep (c, alloc.vec.Vec.new _)
    (by simp [hk]) run ⟨h, rfl⟩ (by
      rintro i it it' ⟨c1, v⟩ y t z u hi e hl ⟨h1, hv⟩ run
      simp only [lines.fold_long_loop.body, e, bind_tc_ok]
      simp only [join_ite, run_bind, run_entry, run_pure, List.getElem_range] at run hv h1
      obtain ⟨o, u1, run, _, _, ⟨li, e1⟩, e2⟩ := run
      cases e1; cases e2
      have first : (if i < 13#usize then do
            let (other1, c2) ← lines.complement I c1 a i
            ok (c2, other1)
          else do
            let i1 ← i - 13#usize
            let other1 ← lines.digit_or_zero I.coremarkerCopyInst a i1
            ok (c1, other1)) ⦃ c2 o' => o' = o ∧ R c2 u ⦄ := by
        rw [run_ite] at run
        split
        · rw [if_pos (by scalar_tac)] at run
          step with complement_f T h1 a i ha rfl run as ⟨o', c2, ho, h2⟩
          exact ⟨ho, h2⟩
        · rw [if_neg (by scalar_tac)] at run
          cases run
          step as ⟨j, hj⟩
          step as ⟨o', ho⟩
          exact ⟨by rw [ho, ha, hj], h1⟩
      step with first as ⟨c2, o', ho, h2⟩
      step as ⟨b, hb⟩
      step as ⟨w, hw⟩
      have : v.val.length = i.val := by simpa [columnsOf, hl] using congrArg List.length hv
      simp at hi
      step as ⟨v', hv'⟩
      exact ⟨(_, _), Eq.refl _, h2, columnsOf_push hv hv' (by simp [into_vec_val, hw, hb, ho])⟩) (by
      rintro it it' ⟨c2, v⟩ e hJ
      simp only [lines.fold_long_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hJ⟩)
  step with lp as ⟨c1, v, h1, hv⟩
  step with add_f T h1 v.deref keep (by simpa using hv) hk hk' (mapM_all (·.length < 2 ^ 16) run (by
    intro a s b t e
    simp only [join_ite, run_bind, run_pure] at e
    obtain ⟨_, _, _, _, _, _, e⟩ := e
    cases e; simp)) run' as ⟨a, b, c2, ha, _, h2⟩
  exact ⟨ha, add_length run', l1, h2⟩

theorem fold_short_f (h : R c s) (x : lines.Word W) (keep : Usize) {k y} (hk : keep.val = k) (hk' : k ≤ 64)
    (run : G.foldShort (wordOf x) k s = some (y, t)) : lines.fold_short I c x keep ⦃ r c' => r.val = y ∧ y.length = k ∧ R c' t ⦄ := by
  simp only [Gates.foldShort, run_bind, run_need, run_map, wordOf] at run
  obtain ⟨_, _, ⟨⟨l1, l2⟩, e⟩, z, _, run, e'⟩ := run
  cases e; cases e'
  unfold lines.fold_short
  step as ⟨i, hi⟩
  have : i.val ≤ 19 := by rw [hi, Nat.shiftRight_eq_div_pow]; exact l2
  step
  have l1' : 10 ≤ x.digits.deref.val.length := by simpa using l1
  step as ⟨v, hv⟩
  step with add_f T h v.deref keep (by rw [deref_val, hv, deref_val]; rfl) hk hk' (by
    intro a m
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    split_ifs <;> simp) run as ⟨a, b, c2, ha, _, h2⟩
  exact ⟨ha, add_length run, h2⟩

theorem ripple_f (h : R c s) (f : Usize) (all : Slice (lines.Word W)) {l y} (hf : f.val ≤ 3) (hl : wordsOf all.val = l) (len : l.length ≤ 4)
    (run : G.ripple f.val l s = some (y, t)) :
    lines.ripple I c f all ⦃ r c' => r.1.val = y.1 ∧ r.2.val = y.2 ∧ y.1.length = 21 ∧ y.2.length ≤ 23 ∧ R c' t ⦄ := by
  subst hl
  simp only [Gates.ripple, run_bind, run_need, run_pure] at run
  unfold lines.ripple
  obtain ⟨cut, e0, hcut⟩ : ∃ cut : Usize, (if f < 3#usize then ok 18#usize else ok 17#usize) = ok cut ∧
      cut.val = if f.val < 3 then 18 else 17 := by
    split
    · exact ⟨_, rfl, by rw [if_pos (by scalar_tac)]; rfl⟩
    · exact ⟨_, rfl, by rw [if_neg (by scalar_tac)]; rfl⟩
  rw [← hcut] at run
  have b1 : 17 ≤ cut.val ∧ cut.val ≤ 18 := by rw [hcut]; split <;> omega
  obtain ⟨⟨up, sp⟩, u1, run1, _, _, ⟨⟨l1, l2, l3⟩, e⟩, oth, u2, run2, z, u3, run3, e'⟩ := run
  cases e; cases e'
  simp only [e0, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  step with add_f T h v.deref i (by simpa using hv) hi (by omega) (fun a m => (columns_short _ _ _ a m).trans_lt (by omega)) run1
    as ⟨upper, spill, c1, hu, hs, h1⟩
  have ls : spill.val.length = f.val := by rw [hs, l2]
  step
  have := usize_big
  have p : 2 ^ cut.val ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) b1.2
  step as ⟨i2, hi2⟩
  have : cut.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨i3, hi3⟩
  have hi3' : i3.val = 2 ^ cut.val := by
    rw [hi3, Nat.shiftLeft_eq, one_mul]; apply Nat.mod_eq_of_lt; scalar_tac
  step as ⟨i4, hi4⟩
  have : i2.val * i4.val = (f.val + 1) * (2 ^ cut.val + 8191) := by rw [hi2, hi4, hi3']
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have : 20 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨i8, hi8⟩
  have hi8' : i8.val = 2 ^ 20 := by
    rw [hi8, Nat.shiftLeft_eq, one_mul]; apply Nat.mod_eq_of_lt; scalar_tac
  step
  step as ⟨rest, hr⟩
  have lr : rest.val.length = cut.val := by simpa [columnsOf, columns] using congrArg List.length hr
  have lu : upper.val.length = 23 - cut.val := by rw [hu, l1]
  have lp0 := push_loop (fun p => lines.ripple_loop0.body cut upper p.1 p.2) (·.val) (fun i => [up[i - cut.val]!]) cut 21#usize rest
    (by simp; omega) (by
      intro i it it' v h1 h2 e hl
      simp only [lines.ripple_loop0.body, e, bind_tc_ok]
      simp at h2
      step as ⟨j, hj⟩
      step as ⟨b, hb⟩
      step as ⟨w, hw⟩
      step as ⟨o, ho⟩
      exact ⟨o, _, rfl, ho, by rw [into_vec_val, hw, ← hj, ← show upper.val = up from hu, getElem!_pos _ _ (by omega)]; simp [hb]⟩)
    (by intro it it' v e; simp [lines.ripple_loop0.body, e])
  unfold lines.ripple_loop0 lines.ripple_loop1
  step with lp0 as ⟨rest1, hr1⟩
  have hr1' : columnsOf rest1.val = columns (wordsOf all.val) 0 cut.val ++ (up.take (21 - cut.val)).map ([·]) := by
    rw [columnsOf, hr1, ← show columnsOf rest.val = _ from hr]
    congr 1
    have : up.length = 23 - cut.val := l1
    apply List.ext_getElem <;> simp
    · omega
    · intro i _ _; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have short : ∀ a ∈ columnsOf rest1.val, a.length ≤ 4 := by
    intro a m
    rw [hr1'] at m
    rcases List.mem_append.1 m with m | m
    · exact (columns_short _ _ _ a m).trans len
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp
  have lr1 : (columnsOf rest1.val).length = 21 := by rw [hr1']; simp [columns, show up.length = _ from l1]; omega
  rw [← hr1'] at run3
  generalize hb : columnsOf rest1.val = base at short lr1 run3
  have bound : ∀ (a b : List (Member W)), ∀ x ∈ (base.modify 0 (· ++ a)).modify 13 (· ++ b), x.length ≤ 4 + a.length + b.length := by
    intro a b x m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := short base[i]! (by simp at hi; simp [hi])
    simp at hi
    simp only [List.getElem_modify, hi, getElem!_pos] at this ⊢
    split_ifs <;> simp <;> omega
  have lp1 := map_follows (fun p => lines.ripple_loop1.body I spill p.1 p.2.1 p.2.2) _ _
    (fun p y t => R p.1 t ∧ columnsOf p.2.val = (base.modify 0 (· ++ y)).modify 13 (· ++ sp.take y.length))
    (fun p => R p.1 u2 ∧ columnsOf p.2.val = (base.modify 0 (· ++ oth)).modify 13 (· ++ sp)) f (c1, rest1)
    (show f.val = sp.length from l2.symm) run2 ⟨h1, by rw [hb]; apply List.ext_getElem <;> simp [List.getElem_modify]⟩ (by
      rintro i it it' ⟨c2, v⟩ y t z u hi e hl ⟨h2, hv⟩ run
      simp only [lines.ripple_loop1.body, e, bind_tc_ok]
      simp only at hv h2
      have lv : v.val.length = 21 := by simpa [columnsOf, lr1] using congrArg List.length hv
      have hi' : i.val < spill.val.length := by rw [show spill.val = sp from hs]; exact hi
      have small : ∀ x ∈ v.val, x.val.length ≤ 10 := fun x m => by
        have := bound y (sp.take y.length) x.val (by rw [← hv]; exact List.mem_map_of_mem m)
        have : sp.length = f.val := l2
        simp at *; omega
      step as ⟨b, hb⟩
      step with no_f T h2 (show G.no b t = _ by simpa [hb, show spill.val = sp from hs] using run) as ⟨o, c3, ho, h3⟩
      step as ⟨x, back, hx, hback⟩
      have := small x (by simp [hx])
      step as ⟨x1, hx1⟩
      have l13 : (back x1).val.length = 21 := by simp [hback, lv]
      step as ⟨x2, back1, hx2, hback1⟩
      step as ⟨b1, hb1⟩
      have : x2.val.length ≤ 10 := small x2 (by simp [hx2, hback])
      step as ⟨x3, hx3⟩
      refine ⟨(_, _), Eq.refl _, h3, ?_⟩
      have e1 : columnsOf (back x1).val = _ := hback ▸ columnsOf_set hv (by simp [lv]) (by simpa [hx] using hx1)
      have e2 : columnsOf (back1 x3).val = _ := hback1 ▸ columnsOf_set e1 (by simp [l13]) (by simpa [hx2] using hx3)
      simp only [e2, List.length_append, List.length_singleton, hl, List.take_succ_eq_append_getElem hi, ho, hb1, show spill.val = sp from hs]
      apply List.ext_getElem <;> simp [List.getElem_modify]
      intro j _
      split_ifs <;> first | omega | simp) (by
      rintro it it' ⟨c2, v⟩ e ⟨h2, hv⟩
      simp only [lines.ripple_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h2, by rwa [mapM_length run2, List.take_length] at hv⟩)
  step with lp1 as ⟨c2, rest2, h2, hr2⟩
  have lo : oth.length = f.val := by rw [mapM_length run2]; exact l2
  have lsp : sp.length = f.val := l2
  have lv : rest2.val.length = 21 := by simpa [columnsOf, lr1] using congrArg List.length hr2
  step as ⟨x, back, hx, hback⟩
  have : x.val.length ≤ 10 := by
    have := bound oth sp x.val (by rw [← hr2]; exact List.mem_map_of_mem (by simp [hx]))
    omega
  step as ⟨x1, hx1⟩
  have e1 : columnsOf (back x1).val = _ := hback ▸ columnsOf_set hr2 (by simp [lv]) (by simpa [hx] using hx1)
  step with add_f T h2 (back x1).deref 21#usize (by simp [e1, List.modify_modify_eq, Function.comp_def]) rfl (by simp)
    (fun a m => by have := bound oth (sp ++ [.One]) a (by simpa using m); simp at this; omega) run3 as ⟨a, b, c3, ha, _, h3⟩
  step as ⟨j, hj⟩
  step as ⟨d, hd⟩
  step with to_vec_m T as ⟨o, ho⟩
  exact ⟨ha, by rw [ho, hd, hj, show upper.val = up from hu], add_length run3, by simp [show up.length = _ from l1]; omega, h3⟩

end Refine.Yedoma.Proof.Follow
