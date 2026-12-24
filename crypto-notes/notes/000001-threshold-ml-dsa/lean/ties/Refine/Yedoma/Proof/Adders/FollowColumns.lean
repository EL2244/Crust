import Refine.Yedoma.Proof.Adders.FollowAdd
/-! # The code of additions and of one-hot tables follows the steps -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}

omit T in
theorem top_eq (a b : gates.Top) : gates.Top.Insts.CoreCmpPartialEqTop.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [gates.Top.Insts.CoreCmpPartialEqTop.eq, read_discriminant, gates.Top.read_discriminant]
omit T in
theorem top_ne (a b : gates.Top) :
    core.cmp.PartialEq.ne.trait_default gates.Top.Insts.CoreCmpPartialEqTop a b = ok (!decide (a = b)) := ne_of_eq _ (top_eq a b)

omit T in
theorem sift_spec (k : core.marker.Copy W) (columns : Slice (alloc.vec.Vec (Member W))) (i : Usize) :
    gates.sift k columns i ⦃ v n => v.val = (Gates.live ((columnsOf columns.val).getD i.val [])).map .Is ∧
      n.val = Gates.ones ((columnsOf columns.val).getD i.val []) ⦄ := by
  unfold gates.sift gates.sift_loop
  dsimp only
  split
  · next q =>
    have q : i.val < columns.val.length := by scalar_tac
    have e0 : (columnsOf columns.val).getD i.val [] = (columns.val[i.val]).val := by simp [columnsOf, q]
    rw [e0]
    simp only [bind_assoc, bind_tc_ok]
    step as ⟨v, hv⟩
    rw [← hv]
    refine index_loop _ (fun j x => x.1.val = (Gates.live (v.val.take j)).map .Is ∧ x.2.val = Gates.ones (v.val.take j)) _ _ _ _
      (by simp) (by simp [Gates.live, Gates.ones]) ?_ ?_
    · rintro j it it' ⟨x, n⟩ hj e ⟨hx, hn⟩
      dsimp only at hx hn
      have hj : j.val < v.val.length := by simpa using hj
      have := v.property
      have l1 : x.val.length ≤ j.val := by rw [hx, List.length_map]; exact (List.length_filterMap_le ..).trans (by simp)
      have l2 : n.val ≤ j.val := by rw [hn]; exact List.countP_le_length.trans (by simp)
      simp only [gates.sift_loop.body, e, bind_tc_ok]
      step as ⟨v', hv'⟩
      rw [← hv] at hv'
      subst hv'
      step as ⟨a, ha⟩
      rw [List.take_succ_eq_append_getElem hj, ← ha]
      rw [ones_append, ← hn, Gates.live, List.filterMap_append, List.map_append, ← Gates.live, ← hx]
      cases a <;> dsimp only
      · exact spec_of_eq rfl ⟨_, rfl, by simp, by simp [Gates.ones]⟩
      · step as ⟨o, ho⟩
        exact ⟨_, rfl, by simp, by simp [Gates.ones, ho]⟩
      · step as ⟨o, ho⟩
        exact ⟨_, rfl, by simp [ho], by simp [Gates.ones]⟩
    · rintro it it' ⟨x, n⟩ e h
      simp only [gates.sift_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by simpa using h⟩
  · next q =>
    have q : ¬ i.val < columns.val.length := by scalar_tac
    have e0 : (columnsOf columns.val).getD i.val [] = [] := by simp [columnsOf, List.getD, List.getElem?_eq_none (not_lt.1 q)]
    rw [e0]
    simp only [bind_tc_ok]
    refine index_loop _ (fun _ x => x.1.val = [] ∧ x.2.val = 0) _ _ _ _ le_rfl (by simp) (fun j _ _ _ hj => by simp at hj) ?_
    rintro it it' ⟨x, n⟩ e h
    simp only [gates.sift_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa [Gates.live, Gates.ones] using h⟩

include T
theorem column_follows (h : R c s) (v : alloc.vec.Vec (Member W)) (one : Bool) (left : Usize) (top : gates.Top)
    (hv : v.val.length + 1 < 2 ^ 23) {y} (run : G.column v.val one left.val top s = some (y, t)) :
    gates.column I c v one left top ⦃ r c' => r.1 = y.1 ∧ r.2.val = y.2 ∧ R c' t ∧ y.2.length ≤ v.val.length ⦄ := by
  have := big
  unfold gates.column
  step as ⟨i1, h1⟩
  have h1 : i1.val = one.toNat := by cases one <;> simp [h1]
  have : one.toNat ≤ 1 := by cases one <;> simp
  step as ⟨size, hs⟩
  have hs : size.val = v.val.length + one.toNat := by simp [hs, h1]
  simp only [top_eq, top_ne, bind_tc_ok]
  unfold Gates.column at run
  rw [← hs] at run
  have plain (run : G.adders v.val.length v.val one [] s = some (y, t)) := adders_follows T h v one (by omega) run
  by_cases q1 : left.val = 1 ∧ top ≠ .Spilled
  · rw [if_pos q1] at run
    obtain ⟨_, u, e, run⟩ := run_bind.1 run
    obtain ⟨fits, e⟩ := run_need.1 e
    cases e
    obtain ⟨a, u', e', more⟩ := run_bind.1 run
    cases more
    rw [if_pos (by scalar_tac), if_pos (by simp [q1.2])]
    have pass : (if (!decide (top = .Whole)) = true then ok () else massert (size <= 2#usize)) ⦃ _ => True ⦄ := by
      split
      · simp
      · next q => simp at q; simp [massert]; rcases fits with f | f; exacts [(f q).elim, by simp [f]]
    step with pass
    cases one <;> simp only [gates.constant, Bool.false_eq_true, if_false, if_true, bind_tc_ok]
    all_goals
      step as ⟨v', hv'⟩
      step with xor_follows T h v'.deref ((deref_val _).trans hv') e' as ⟨b, c', hb, h'⟩
      exact ⟨hb, rfl, h', by simp⟩
  · rw [if_neg q1] at run
    by_cases q2 : left.val = 2 ∧ top = .Joined ∧ 3 < size.val
    · rw [if_pos q2] at run
      rw [if_neg (by scalar_tac), if_pos (by scalar_tac), if_pos (by simp [q2.2.1]), if_pos (by scalar_tac)]
      refine spec_mono (joined_follows T h v size (by omega) run) ?_
      rintro ⟨r, c'⟩ ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3, ?_⟩
      obtain ⟨_, _, _, run⟩ := run_bind.1 run
      obtain ⟨_, _, _, run⟩ := run_bind.1 run
      cases run
      simp; omega
    · rw [if_neg q2] at run
      have := plain run
      split_ifs with a b c d <;> try exact this
      · exact (q1 ⟨by scalar_tac, by simpa using b⟩).elim
      · exact (q1 ⟨by scalar_tac, by simpa using b⟩).elim
      · exact (q2 ⟨by scalar_tac, by simp_all, by scalar_tac⟩).elim
      · exact (q2 ⟨by scalar_tac, by simp_all, by scalar_tac⟩).elim

theorem add_follows (h : R c s) (columns : Slice (alloc.vec.Vec (Member W))) (n : Usize) (top : gates.Top) (hn : n.val ≤ 64)
    (hc : ∀ x ∈ columns.val, x.val.length < 2 ^ 16) {x y} (ex : columnsOf columns.val = x) (run : G.add x n.val top s = some (y, t)) :
    gates.add I c columns n top ⦃ r c' => r.1.val = y.1 ∧ r.2.val = y.2 ∧ R c' t ⦄ := by
  subst ex
  have := big
  obtain ⟨⟨out, up, count⟩, u, e, run⟩ := run_bind.1 run
  cases run
  have short (i : ℕ) : ((columnsOf columns.val).getD i []).length < 2 ^ 16 := by
    by_cases q : i < columns.val.length
    · simpa [columnsOf, q] using hc _ (List.getElem_mem q)
    · simp [columnsOf, List.getD, List.getElem?_eq_none (not_lt.1 q)]
  have loop : gates.add_loop0 I ⟨0#usize, n⟩ c columns n top (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      ⦃ c' o p k => R c' t ∧ o.val = out ∧ p.val = up ∧ k.val = count ∧ up.length ≤ 4194304 ∧ count < 131072 ⦄ := by
    unfold gates.add_loop0
    refine range_follows _ _ (fun j x y u => R x.1 u ∧ x.2.1.val = y.1 ∧ x.2.2.1.val = y.2.1 ∧ x.2.2.2.val = y.2.2 ∧
      y.1.length = j ∧ y.2.1.length ≤ j * 65535 ∧ y.2.2 < 131072) _ _ _ rfl e ⟨h, rfl, rfl, by simp, rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨c, o, p, k⟩ ⟨y1, y2, y3⟩ u z u' hi nx ⟨h, h1, h2, h3, h4, h5, h6⟩ more
      dsimp only at h h1 h2 h3 h4 h5 h6
      subst h1 h2 h3
      obtain ⟨⟨d, up'⟩, u2, e2, more⟩ := run_bind.1 more
      cases more
      simp only [gates.add_loop0.body, nx, bind_tc_ok]
      step with sift_spec as ⟨here, m, hh, hm⟩
      have s1 := short i.val
      have l1 : here.val.length ≤ ((columnsOf columns.val).getD i.val []).length := by rw [hh, List.length_map]; exact List.length_filterMap_le ..
      have l2 : m.val ≤ ((columnsOf columns.val).getD i.val []).length := by rw [hm]; exact List.countP_le_length
      step with extend_spec' _ (clone_member T.copy) here p.deref (by simp; omega) as ⟨all, ha⟩
      step as ⟨i1, hi1⟩
      step as ⟨k', hk'⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have la : all.val.length = here.val.length + p.val.length := by simp [ha]
      step with column_follows T h all (decide (i2 = 1#usize)) i3 top (by omega) (y := (d, up')) (t := u') (by
        rw [ha, hh, hi3, deref_val, show decide (i2 = 1#usize) = decide ((k.val / 2 + Gates.ones ((columnsOf columns.val).getD i.val [])) % 2 = 1) by
          rw [← hm, ← hi1, ← hk', ← hi2]; simp [UScalar.eq_equiv]]
        exact e2) as ⟨d', q', c', hd, hq, h', hl⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, h', by rw [ho, hd], hq, by rw [hk', hi1, hm], by simp [h4], by omega, by omega⟩
    · rintro it it' ⟨c, o, p, k⟩ nx ⟨h0, h1, h2, h3, -, h5, h6⟩
      simp only [gates.add_loop0.body, nx, bind_tc_ok]
      dsimp only at h5
      exact spec_of_eq rfl ⟨_, rfl, h0, h1, h2, h3, by omega, h6⟩
  unfold gates.add
  step with loop as ⟨c', o, p, k, h', ho, hp, hk, hu, hc⟩
  step as ⟨half, hh⟩
  have ones : gates.add_loop1 ⟨0#usize, half⟩ p ⦃ r => r.val = up ++ .replicate half.val .One ⦄ := by
    unfold gates.add_loop1
    refine index_loop _ (fun j x => x.val = up ++ .replicate j .One) _ _ _ _ (by simp) (by simp [hp]) ?_ ?_
    · rintro j it it' x hj nx hx
      simp only [gates.add_loop1.body, nx, bind_tc_ok]
      have : x.val.length < Usize.max := by rw [hx]; simp; omega
      step as ⟨x', hx'⟩
      exact ⟨_, rfl, by rw [hx', hx, List.replicate_succ', List.append_assoc]⟩
    · rintro it it' x nx hx
      simp only [gates.add_loop1.body, nx, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, hx⟩
  step with ones as ⟨p', hp'⟩
  exact ⟨ho, by rw [hp', hh, hk], h'⟩

end Refine.Yedoma.Proof
