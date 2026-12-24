import Refine.Yedoma.Proof.Lines.FollowFolds
/-! # The rounding follows its steps -/
namespace Refine.Yedoma.Proof.Follow
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}
theorem empty_val (α : Type) : (Std.Array.empty α).val = [] := List.eq_nil_of_length_eq_zero (Std.Array.empty α).property
include T

/-- The first three calls of a circuit read the lanes of its lines. -/
theorem lanes_f (h : R c s) (words : Slice (alloc.vec.Vec W)) {n} (run : G.linesOf (columnsOf words.val) s = some (n, t)) {β : Type}
    {f : Usize → Result β} {post : β → Prop} (hf : ∀ m : Usize, m.val = n → n < lanes → t = s → f m ⦃ post ⦄) :
    (do let v ← Slice.index_usize words 0#usize
        let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice W) v 0#usize
        let m ← I.count c w
        f m) ⦃ post ⦄ := by
  simp only [Gates.linesOf, run_bind, run_entry] at run
  obtain ⟨_, _, ⟨l1, e1⟩, _, _, ⟨l2, e2⟩, run⟩ := run
  cases e1; cases e2
  simp only [columnsOf, List.length_map, List.getElem_map] at l1 l2 run
  obtain ⟨e, hc⟩ := count_f T h run
  step as ⟨v, hv⟩
  subst hv
  step as ⟨w, hw⟩
  step with (hw ▸ hc) as ⟨m, hm, hl⟩
  exact hf m hm hl e

theorem upper_f (h : R c s) (x : lines.Word W) (l : 23 ≤ x.digits.val.length) {y} (run : G.upper (wordOf x) s = some (y, t)) :
    lines.upper I c x ⦃ r c' => r.val = [y.1, y.2.1, y.2.2.1, y.2.2.2] ∧ R c' t ⦄ := by
  simp only [Gates.upper, run_bind, run_pure, run_need, run_entry, wordOf] at run
  obtain ⟨_, _, ⟨lk, e0⟩, low, u1, r1, _, _, ⟨l1, e1⟩, same, u2, r2, ends, u3, r3, full, u4, r4, t0, u5, r5, d, u6, r6, left, u7, r7,
    right, u8, r8, fits, u9, r9, below, u10, r10, both, u11, r11, z, u12, r12, e⟩ := run
  cases e0; cases e1; cases e
  unfold lines.upper
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ha' : a.val = x.digits.val.take 23 := by simp [ha, List.slice]
  obtain ⟨k, e0, hk⟩ : ∃ k : Usize, (if b.len < 2#usize then ok 2#usize else ok b.len) = ok k ∧ k.val = max 2 (x.digits.val.drop 23).length := by
    rw [← hb]
    split
    · exact ⟨_, rfl, by rw [max_eq_left (by scalar_tac)]; rfl⟩
    · exact ⟨_, rfl, by rw [max_eq_right (by scalar_tac)]; simp⟩
  have k2 : 2 ≤ k.val := by omega
  simp only [← hk] at lk l1 r1 r2 r3 r5 r6 r7 r8 r9 r10 ⊢
  simp only [e0, bind_tc_ok]
  have la : a.val.length = 23 := by simp [ha', l]
  step
  have : 13 + k.val ≤ a.val.length := by omega
  step as ⟨all, hall⟩
  step as ⟨k1, hk1⟩
  step with add_f T h all.deref k1 (by
      rw [deref_val, hall, hb]
      refine List.map_congr_left fun i hi => ?_
      simp at hi
      simp [ha', show 13 + i < 23 by omega]) hk1 (by omega) (by
      intro a m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp) r1 as ⟨lo, hi, c1, hlo, _, h1⟩
  have ll : lo.val.length = k.val + 1 := by rw [show lo.val = low.1 from hlo, add_length r1]
  simp only [← show lo.val = low.1 from hlo, ← ha'] at l1 r2 r3 r5 r6 r7 r8 r9 r10 ⊢
  step as ⟨j, hj⟩
  step as ⟨u, hu⟩
  simp only [← hj, ← hu] at r2 r3 r6 r7 r8
  have lu : u.val.length = 10 - k.val := by simp [hu, la]; omega
  step as ⟨carry, hcarry⟩
  step as ⟨first, hfirst⟩
  step as ⟨i4, hi4⟩
  step as ⟨last, hlast⟩
  step as ⟨i5, hi5⟩
  step as ⟨sigma, hsigma⟩
  have e1 : u.val[0]! = first := by rw [hfirst, getElem!_pos]
  have e2 : u.val[9 - k.val]! = last := by rw [hlast, getElem!_pos _ _ (by omega)]; congr 1; simp at hi4; omega
  have e3 : lo.val[k.val - 1]! = sigma := by rw [hsigma, getElem!_pos _ _ (by omega)]; congr 1; omega
  simp only [e1, e2, e3, ← hcarry] at r3 r5 r6 r7 r8 r9 ⊢
  step as ⟨s1, hs1⟩
  step with equal_f T h1 s1 (by simp [hs1]) (by simp; omega) r2 as ⟨y2, c2, e, h2⟩
  subst e
  step with mul_f T h2 r3 as ⟨y3, c3, e, h3⟩
  subst e
  step with mul_f T h3 r4 as ⟨y4, c4, e, h4⟩
  subst e
  step with mul_f T h4 r5 as ⟨y5, c5, e, h5⟩
  subst e
  step as ⟨i6, hi6⟩
  have : i6.val = x.top.val / 2 ^ 23 := by rw [hi6, Nat.shiftRight_eq_div_pow]
  have : x.top.val < 2 ^ 64 := x.top.hBounds
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have : 2 ^ k.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) lk
  have hi8' : i8.val = 2 ^ k.val := by rw [hi8, Nat.shiftLeft_eq, one_mul]; apply Nat.mod_eq_of_lt; scalar_tac
  have e4 : (if i7 < i8 then ok gates.Bit.Zero else ok first) =
      ok (if x.top.val / 2 ^ 23 + 1 < 2 ^ k.val then gates.Bit.Zero else first) := by
    split
    · rw [if_pos (by scalar_tac)]
    · rw [if_neg (by scalar_tac)]
  simp only [e4, bind_tc_ok]
  step as ⟨p1, hp1⟩
  step as ⟨q1, hq1⟩
  step with place_f T h5 p1 q1 (by simp [hp1]) (by simp [hq1, empty_val]) (by simp) (by simp) r6 as ⟨y6, c6, e, h6⟩
  subst e
  step as ⟨p4, hp4⟩
  step with sum_f T h6 p4 (by simp [hp4]) (by simp) r7 as ⟨y7, c7, e, h7⟩
  subst e
  step as ⟨p5, hp5⟩
  step with sum_f T h7 p5 (by simp [hp5]) (by simp) r8 as ⟨y8, c8, e, h8⟩
  subst e
  step as ⟨p2, hp2⟩
  step as ⟨q2, hq2⟩
  step with place_f T h8 p2 q2 (by simp [hp2]) (by simp [hq2, empty_val]) (by simp) (by simp) r9 as ⟨y9, c9, e, h9⟩
  subst e
  step as ⟨s8, hs8⟩
  step with equal_f T h9 s8 (by rw [hs8, List.slice, ← List.drop_one, List.drop_take]) (by simp; omega) r10 as ⟨y10, c10, e, h10⟩
  subst e
  step with mul_f T h10 r11 as ⟨y11, c11, e, h11⟩
  subst e
  step with mul_f T h11 r12 as ⟨y12, c12, e, h12⟩
  subst e
  step as ⟨b1, hb1⟩
  exact ⟨by simp [hb1, ll], h12⟩

theorem lower_f (h : R c s) (x : lines.Word W) (l : 23 ≤ x.digits.val.length) (plus : Bool) (t0) {y}
    (run : G.lower (wordOf x) plus t0 s = some (y, t)) :
    lines.lower I c x plus t0 ⦃ r c' => r.1.val = y.1 ∧ r.2 = y.2 ∧ y.1.length = 14 ∧ R c' t ⦄ := by
  simp only [Gates.lower, join_ite, run_bind, run_pure, run_entry, wordOf] at run
  obtain ⟨all, u1, r1, a0, u2, r2, carry, u3, r3, low, u4, r4, _, _, ⟨l1, e1⟩, beta, u5, r5, e⟩ := run
  cases e1; cases e
  unfold lines.lower lines.lower_loop
  step as ⟨a, ha⟩
  have lp := map_follows (fun p => lines.lower_loop.body I x.digits plus a p.1 p.2.1 p.2.2) _ _
    (fun p y t => R p.1 t ∧ columnsOf p.2.val = y) (fun p => R p.1 u1 ∧ columnsOf p.2.val = all) 13#usize (c, alloc.vec.Vec.new _)
    (by simp) r1 ⟨h, rfl⟩ (by
      rintro i it it' ⟨c1, v⟩ y t z u hi e hl ⟨h1, hv⟩ run
      simp only [lines.lower_loop.body, e, bind_tc_ok]
      simp only [run_bind, run_pure, List.getElem_range] at run hv h1
      obtain ⟨o, u1, run, e2⟩ := run
      cases e2
      have first : (if plus then ok (c1, gates.Bit.Zero) else do
            let (other1, c2) ← lines.complement I c1 a i
            ok (c2, other1)) ⦃ c2 o' => o' = o ∧ R c2 u ⦄ := by
        rw [run_ite] at run
        split
        · rw [if_pos ‹_›] at run
          cases run; exact (spec_ok _).2 ⟨rfl, h1⟩
        · rw [if_neg ‹_›] at run
          step with complement_f T h1 a i ha rfl run as ⟨o', c2, ho, h2⟩
          exact ⟨ho, h2⟩
      step with first as ⟨c2, o', ho, h2⟩
      simp at hi
      step as ⟨b, hb⟩
      step as ⟨w, hw⟩
      have : v.val.length = i.val := by simpa [columnsOf, hl] using congrArg List.length hv
      step as ⟨v', hv'⟩
      exact ⟨(_, _), Eq.refl _, h2, columnsOf_push hv hv' (by rw [getElem!_pos _ _ (by omega)]; simp [into_vec_val, hw, hb, ho])⟩) (by
      rintro it it' ⟨c2, v⟩ e hJ
      simp only [lines.lower_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hJ⟩)
  step with lp as ⟨c1, v, h1, hv⟩
  have two : ∀ b ∈ all, b.length = 2 := mapM_all (·.length = 2) r1 (by
    intro a s b t e
    simp only [run_bind, run_pure] at e
    obtain ⟨_, _, _, e⟩ := e
    cases e; simp)
  have lv : v.val.length = 13 := by simpa [columnsOf, mapM_length r1] using congrArg List.length hv
  have small : ∀ b ∈ all.modify 0 (· ++ [carry]), b.length < 2 ^ 16 := by
    intro b m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := two all[i]! (by simp at hi; simp [hi])
    simp at hi
    simp only [List.getElem_modify, hi, getElem!_pos] at this ⊢
    split_ifs <;> simp <;> omega
  have := usize_big
  have l0 : v.val[0].val.length = 2 := two _ (hv ▸ List.mem_map_of_mem (by simp))
  have e0 : u2 = u1 ∧ (if plus then Slice.index_usize a 0#usize else ok t0) ⦃ z => z = a0 ⦄ := by
    rw [run_ite] at r2
    split
    · rw [if_pos ‹_›] at r2
      obtain ⟨l2, e⟩ := run_entry.1 r2
      cases e
      have : 0 < a.val.length := ha ▸ l2
      refine ⟨rfl, ?_⟩
      step as ⟨z, hz⟩
      simp [hz, ha]
    · rw [if_neg ‹_›] at r2
      cases r2; simp
  obtain ⟨rfl, e0⟩ := e0
  step with e0 as ⟨z, hz⟩
  subst hz
  step with no_f T h1 r3 as ⟨y, c2, e, h2⟩
  subst e
  step as ⟨w, back, hw, hback⟩
  step as ⟨w1, hw1⟩
  have e1 : columnsOf (back w1).val = _ := hback ▸ columnsOf_set hv (by simp [lv]) (by simpa [hw] using hw1)
  step with add_f T h2 (back w1).deref 14#usize (by simpa using e1) rfl (by simp) small r4 as ⟨lo, hi, c3, hlo, _, h3⟩
  have ll : lo.val.length = 14 := by rw [show lo.val = low.1 from hlo, add_length r4]
  rw [← apply_ite ok, bind_tc_ok]
  step as ⟨b, hb⟩
  step as ⟨p, hp⟩
  step with sum_f T h3 p (by simp [hp, hb, show lo.val = low.1 from hlo]) (by simp) r5 as ⟨y, c4, e, h4⟩
  exact ⟨hlo, e, add_length r4, h4⟩

theorem borrows_f (h : R c s) (low ends : Slice W) {x near j side y} (hl : low.val = x) (len : x.length = 13) (he : ends.val = [near, j, side])
    (run : G.borrows x near j side s = some (y, t)) :
    lines.borrows I c low ends ⦃ r c' => r.w1.val = y.1 ∧ r.flag = y.2.1 ∧ r.payload.val = y.2.2 ∧ R c' t ⦄ := by
  subst hl
  simp only [Gates.borrows, run_bind, run_pure] at run
  obtain ⟨⟨fa, w1⟩, u1, r1, b, u2, r2, e⟩ := run
  cases e
  have le : ends.val.length = 3 := by simp [he]
  unfold lines.borrows lines.borrows_loop
  step as ⟨e0, he0⟩
  step as ⟨e1, he1⟩
  have := usize_big
  have lp := list_follows (fun p => lines.borrows_loop.body I low p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) _ _
    (fun k p y t => R p.1 t ∧ (p.2.1, p.2.2.1) = y.1 ∧ p.2.2.2.val = y.2 ∧ y.2.length = k)
    (fun p => R p.1 u1 ∧ (p.2.1, p.2.2.1) = fa ∧ p.2.2.2.val = w1) 0#usize 4#usize (c, e0, e1, alloc.vec.Vec.new _)
    (by simp [len]) r1 ⟨h, by simp [he0, he1, he], rfl, rfl⟩ (by
      rintro i it it' ⟨c1, p, q, v⟩ ⟨f, w⟩ t z u - hi e ⟨h1, hf, hv, lw⟩ _ run
      simp only [lines.borrows_loop.body, e, bind_tc_ok]
      simp only [run_bind, run_pure] at run hv h1 hf lw
      obtain ⟨d, s1, o1, b, s2, o2, n, s3, o3, e⟩ := run
      cases e; subst hf hv
      simp at hi o1 o2 o3
      step as ⟨y, hy⟩
      step as ⟨x1, hx1⟩
      step with T.keepTop _ _ (alloc.slice.Slice.into_vec y) (some x1) h1 _ _ (by simpa [into_vec_val, hy, hx1] using o1) as ⟨d', c2, e, h2⟩
      subst e
      step as ⟨v', hv'⟩
      step as ⟨x2, hx2⟩
      step with T.xor _ _ d' x2 h2 _ _ (hx2 ▸ o2) as ⟨b', c3, e, h3⟩
      subst e
      step as ⟨x3, hx3⟩
      step with T.not _ _ x3 h3 _ _ (hx3 ▸ o3) as ⟨n', c4, e, h4⟩
      subst e
      exact ⟨(_, _, _, _), Eq.refl _, h4, by simp [hv', lw]⟩) (by
      rintro it it' ⟨c2, p, q, v⟩ e hJ
      simp only [lines.borrows_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hJ.1, hJ.2.1, hJ.2.2.1⟩)
  step with lp as ⟨c1, p, q, v, h1, hf, hv⟩
  subst hf
  step as ⟨z, hz⟩
  step with to_vec_f T as ⟨o, ho⟩
  step as ⟨y, hy⟩
  step with T.keep _ _ (alloc.slice.Slice.into_vec y) none h1 _ _ (by simpa [into_vec_val, hy] using r2) as ⟨b', c2, e, h2⟩
  subst e
  have lo : o.val.length = 9 := by simp [ho, hz, len]
  step as ⟨o1, ho1⟩
  step as ⟨e2, he2⟩
  have lo1 : o1.val.length = 10 := by simp [ho1, lo]
  step as ⟨o2, ho2⟩
  step as ⟨e3, he3⟩
  simp [hv, he3, ho2, ho1, ho, hz, he2, he, h2]

omit T in
theorem plus_eq {code k} (hc : IsCode code k) :
    profile.Code.Insts.CoreCmpPartialEqCode.eq code (.Leaders 1#usize) = ok (decide (k = .leaders 1)) := by
  cases code with
  | Leaders f =>
    cases hc
    unfold profile.Code.Insts.CoreCmpPartialEqCode.eq
    simp only
    rw [if_pos (by rfl)]
    simp [lift, UScalar.eq_equiv]
  | Circulant x =>
    rw [hc.2]
    unfold profile.Code.Insts.CoreCmpPartialEqCode.eq
    simp only
    rw [if_neg (fun e => by have : (1#isize).val = (0#isize).val := congrArg IScalar.val e; simp at this)]
    simp

omit T in
theorem join_two {α β γ : Type} (p : Prop) [Decidable p] (x : Does σ γ) (g : γ → Does σ α) (y : Does σ α) (f : α → Does σ β) :
    (if p then x >>= fun a => g a >>= f else y >>= f) = (if p then x >>= g else y) >>= f := by split <;> simp

theorem rounding_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) :
    Follows (lines.rounding I c code words) (G.rounding k (columnsOf words.val) s)
      (fun x y => x.w1.val = y.1 ∧ x.flag = y.2.1 ∧ x.payload.val = y.2.2) R := by
  intro y t run
  simp only [Gates.rounding, join_two, run_bind, run_need] at run
  obtain ⟨n, u0, r0, w, u1, r1, _, _, ⟨l, e⟩, ⟨eq, sigma, h0, t0⟩, u2, r2, ⟨low, beta⟩, u3, r3, differ, u4, r4, agree, u5, r5, g, u6, r6,
    j, u7, r7, near, u8, r8, side, u9, r9, low', u10, r10, near', u11, r11, j', u12, r12, side', u13, r13, r14⟩ := run
  cases e
  unfold lines.rounding
  refine lanes_f T h words r0 fun m hm hl e => ?_
  subst e
  step as ⟨f, hf⟩
  step with line_f T h hc hk words len f (by simp [hf, empty_val]) (by simp [hf, empty_val]) r1 as ⟨x, c1, hw, _, h1⟩
  subst hw
  simp only [wordOf] at l
  step as ⟨a, ha⟩
  have ha' : a.val = x.digits.val.take 23 := by simp [ha, List.slice]
  have la : a.val.length = 23 := by simp [ha', l]
  simp only [plus_eq hc, bind_tc_ok]
  generalize decide (k = .leaders 1) = plus at *
  refine spec_bind (Pₘ := fun p => p.2.val = [eq, sigma, h0, t0] ∧ R p.1 u2) ?_ ?_
  · rw [run_ite] at r2
    split
    · rw [if_pos ‹_›] at r2
      simp only [run_bind, run_pure, wordOf] at r2
      obtain ⟨b, _, r2, e⟩ := r2
      cases e
      step as ⟨s1, hs1⟩
      step with equal_f T h1 s1 (by rw [hs1, ha']) (by simp; omega) r2 as ⟨b', c2, e, h2⟩
      step as ⟨b1, hb1⟩
      step as ⟨b2, hb2⟩
      exact ⟨by simp [e, hb1, hb2, ha', show 22 < x.digits.val.length by omega, show 13 < x.digits.val.length by omega], h2⟩
    · rw [if_neg ‹_›] at r2
      step with upper_f T h1 x l r2 as ⟨z, c2, hz, h2⟩
      exact ⟨hz, h2⟩
  rintro ⟨c2, z⟩ ⟨hz, h2⟩
  replace hz : z.val = _ := hz
  replace h2 : R c2 u2 := h2
  have lz : z.val.length = 4 := z.property
  step as ⟨z0, e0⟩
  step as ⟨z1, e1⟩
  step as ⟨z2, e2⟩
  step as ⟨z3, e3⟩
  simp only [hz, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3
  subst e0 e1 e2 e3
  step with lower_f T h2 x l plus _ r3 as ⟨lo, be, c3, hlo, hbe, ll, h3⟩
  subst hlo hbe
  step as ⟨p6, hp6⟩
  step with sum_f T h3 p6 (by simp [hp6]) (by simp) r4 as ⟨y4, c4, e, h4⟩
  subst e
  step with no_f T h4 r5 as ⟨y5, c5, e, h5⟩
  subst e
  step as ⟨p3, hp3⟩
  step as ⟨q3, hq3⟩
  step with place_f T h5 p3 q3 (by simp [hp3]) (by simp [hq3, empty_val]) (by simp) (by simp) r6 as ⟨y6, c6, e, h6⟩
  subst e
  step with mul_f T h6 r7 as ⟨y7, c7, e, h7⟩
  subst e
  step with mul_f T h7 r8 as ⟨y8, c8, e, h8⟩
  subst e
  step as ⟨p7, hp7⟩
  step with sum_f T h8 p7 (by simp [hp7]) (by simp) r9 as ⟨y9, c9, e, h9⟩
  subst e
  step as ⟨s5, hs5⟩
  step with wires_f T h9 s5 m (by simp [hs5, List.slice]) hm (by simp) r10 as ⟨y10, c10, e10, h10⟩
  step as ⟨s6, hs6⟩
  step with wires_f T h10 s6 m (x := [y8, y7, y9]) (y := [near', j', side']) (t := u13) (by simp [hs6]) hm (by simp) (by
    simp only [Gates.wires, run_mapM_cons, List.mapM_nil, run_pure]
    exact ⟨_, _, r11, _, _, ⟨_, _, r12, _, _, ⟨_, _, r13, _, _, rfl, rfl⟩, rfl⟩, rfl⟩) as ⟨y11, c11, e11, h11⟩
  exact borrows_f T h11 y10.deref y11.deref (by simpa using e10) (by rw [mapM_length r10]; simp [ll]) (by simpa using e11) r14

end Refine.Yedoma.Proof.Follow
