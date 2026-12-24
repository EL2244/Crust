import Stateless.Steps.Proof.Realizes.Lock.Sign
/-! # The hooks of the two games give the same on steps 5 to 9 -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Stateless.Sessions (Item Poly Tag Book Session Claims Finals Values label send6 send7 send8 send9 Takes6 Takes7 Takes8
  Sound9 Starts)

variable {P : Setup} {X : Fix P} {b b' : Book} {x x' : Ctx} {o : Rounded} {m : Shown} {S : Session} {m6 m7 : Claims} {m8 : Finals}

/-- What the game of sessions shows at step 5, and its book after. -/
theorem pass_eq (v : x.sess.Valid) (y : x.me ≠ 0) (j : x.sess.party x.me ≠ X.J)
    (st : x.sess.kind = .attempts → Starts X.H X.pk X.J b x.sess.S) : ∃ b',
    (X.pass x).run b = (some (X.shown x.sess.blank (muOf X.H X.pk x.sess.S.msg)), b') ∧ Fuller b b' ∧ X.Through b' x.sess x.me ∧
      b'.approved ⊆ insert x.sess.S.msg b.approved ∧
      b'.passed ⊆ (if x.sess.kind = .attempts then insert x.sess.S b.passed else b.passed) := by
  obtain ⟨y', ⟨k, pl, S⟩, l, g, tags⟩ := x
  cases k
  · have a : (OptionT.mk (X.ask (.nonces S))).run b = _ := if_pos v.1
    refine ⟨_, (book_some a).trans (Prod.ext (congrArg some (Prod.ext ?_ rfl)) rfl),
      ⟨subset_rfl, Set.subset_insert _ _, Set.subset_union_left⟩, ⟨fun c => Kind.noConfusion c, fun _ i hi => .inr ⟨?_, j, rfl, _, rfl, ?_⟩⟩,
      subset_rfl, subset_rfl⟩
    · funext i k
      simp only [shown, Sess.blank]
      rcases (S.items i.1).eq_none_or_eq_some with e | ⟨r, e⟩ <;> simp [e]
    · exact (roles v.1 y).2.2.imp And.left And.left
    · obtain ⟨r, hr, -⟩ := Sess.mem_list.1 hi
      exact Option.isSome_iff_exists.2 ⟨r, hr⟩
  · have a : (OptionT.mk (X.ask (.attempts S))).run b = _ := if_pos (st rfl)
    refine ⟨_, (book_some a).trans (Prod.ext (congrArg some ?_) rfl),
      ⟨Set.subset_insert _ _, Set.subset_insert _ _, subset_rfl⟩, ⟨fun _ => Set.mem_insert _ _, fun c => Kind.noConfusion c⟩,
      subset_rfl, subset_rfl⟩
    rw [shown_attempts rfl]
    refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => ?_) <;> dsimp only <;>
      by_cases hi : S.Lists i <;> simp only [hi, if_true, if_false, Option.elim]
/-- The shift of the masks reads the session with no message, and `g` of the listed nonces alone. -/
theorem shiftTo_eq {g} (hg : x.sess.kind = .attempts → ∀ i ∈ x.sess.list, x.g i.1 = g i.1) :
    shiftTo X.A X.J X.n x o = shiftTo X.A X.J X.n ⟨x.me, x.sess.blank, x.l, g, 0⟩ o := by
  funext k i j
  by_cases u : x.sess.Uses k i
  · have e : publicPart X.A x.sess x.l (blank X.J X.n) x.g k i = publicPart X.A x.sess x.l (blank X.J X.n) g k i := by
      unfold publicPart
      split
      · rfl
      · next c => rw [hg c _ (by rw [Sess.item, List.getD_eq_getElem _ _ u.1]; exact List.getElem_mem _)]
    unfold shiftTo
    dsimp only
    rw [e]; rfl
  · exact (if_neg fun c => u c.1).trans (if_neg fun c => u c.1).symm

/-- **The hooks agree on steps 5 to 9.** -/
theorem signSpec (hX : X.Ok) : X.SignSpec where
  five b x V η t v y j l st := by
    intro r
    obtain ⟨b', e, k⟩ := pass_eq v y j fun c => (st c).1
    have : r = (some (X.two.um x.sess.blank (muOf X.H X.pk x.sess.S.msg) x.me V η t), b') := by
      refine (book_some e).trans ?_
      rw [shiftTo_eq fun c => (st c).2, l]
      exact (apply_ite (fun p : OptionT (StateM Book) _ => p.run b') ..).trans (apply_ite (some ·, b') ..).symm
    rw [this]; exact ⟨rfl, k⟩
  six b x x' o o' m h e := by
    obtain ⟨j, k⟩ := h.second hX e
    exact ⟨_, congrArg some k.send6, (sim6 (congrArg _ h.same.2.1)).trans (book_map (ask6 h.passed j)), _, rfl⟩
  seven b x x' o o' m m6 h e := by
    intro v S c r
    obtain ⟨j, k⟩ := h.first hX e
    have s : x'.sess.S = S := congrArg _ h.same.2.1
    rw [h.label]
    by_cases hJ : S.E₂ = X.J
    · rw [if_pos hJ] at k
      obtain ⟨a, a', a''⟩ := last7 rfl .rfl h.passed k j (if_pos hJ).symm (sim7_held s hJ : r = _)
      exact ⟨a, a', fun m7 hm => ⟨(a'' m7 hm).1, fun n => absurd hJ n⟩⟩
    rw [if_neg hJ] at k
    have hr : r = _ := (sim7 s hJ).trans (book_some (ask6 h.passed hJ))
    by_cases hm : m6 = send6 v S
    · have e6 := (moveClaims_zero m6).trans hm
      obtain ⟨a, a', a''⟩ := last7 rfl .rfl h.passed k j (e6.trans (if_neg hJ).symm) (hr.trans (book_some (want_pos hm)))
      exact ⟨a, a', fun m7 hm => ⟨(a'' m7 hm).1, fun _ => ⟨_, e6 ▸ (a'' m7 hm).2⟩⟩⟩
    · rw [hr.trans (book_none (want_neg hm))]
      refine ⟨(if_neg fun t => hm ?_).symm, .rfl, nofun⟩
      obtain ⟨d, rfl⟩ := c hJ
      exact (exact_values _).six (by rwa [k.takes6, moveClaims_zero] at t)
  eight b x x' o o' m m7 h e := by
    intro v S true7 c r
    obtain ⟨j, k⟩ := h.second hX e
    have s : x'.sess.S = S := congrArg _ h.same.2.1
    rw [h.label]
    by_cases hJ : S.E₁ = X.J
    · rw [if_pos hJ] at k
      obtain ⟨a, a', a''⟩ := last8 rfl .rfl h.passed k h.valid.1.2.2 j (if_pos hJ).symm (sim8_held s hJ : r = _)
      exact ⟨a, a', fun m8 hm => ⟨(a'' m8 hm).1, fun n => absurd hJ n⟩⟩
    rw [if_neg hJ] at k
    have hr : r = _ := (sim8 s hJ).trans
      (book_some ((ask7 h.passed hJ rfl (if_neg j).symm).trans (if_pos (exact_values _).takes6)))
    by_cases hm : m7 = true7
    · have e7 := (moveClaims_zero m7).trans hm
      obtain ⟨a, a', a''⟩ := last8 rfl (Cookied.give .rfl) h.passed k h.valid.1.2.2 j (e7.trans (if_neg hJ).symm)
        (hr.trans (book_some (want_pos hm)))
      rw [e7] at a''
      exact ⟨a, a', fun m8 hm => ⟨(a'' m8 hm).1, fun _ => ⟨(a'' m8 hm).2.1, _, (a'' m8 hm).2.2⟩⟩⟩
    · rw [hr.trans (book_none (want_neg hm))]
      refine ⟨(if_neg fun t => hm ?_).symm, .give .rfl, nofun⟩
      obtain ⟨d, rfl⟩ := c hJ
      exact (exact_values _).seven (by rwa [k.takes7, moveClaims_zero] at t)
  nine b x x' o o' m m6 m7 m8 h e := by
    intro v S true7 h7 w c r
    obtain ⟨j, k⟩ := h.first hX e
    have s : x'.sess.S = S := congrArg _ h.same.2.1
    have t : Takes6 (X.own x o) S m6 := by by_contra n; exact nomatch (if_neg n).symm.trans h7
    obtain rfl := Option.some.inj ((if_pos t).symm.trans h7)
    rw [h.label]
    by_cases hJ : S.E₂ = X.J
    · rw [if_pos hJ] at k
      exact last9 rfl .rfl h.passed k j (if_pos hJ).symm (if_pos hJ).symm t w (sim9_held s hJ)
    rw [if_neg hJ] at k
    obtain ⟨⟨d, e6⟩, t7, d', e8⟩ := c hJ
    obtain rfl : m6 = send6 v S := e6.trans ((exact_values _).six (by rwa [k.takes6, moveClaims_zero, e6] at t))
    have hr : r = _ := (sim9 s hJ).trans (book_some ((ask8 h.passed hJ rfl (if_neg j).symm).trans (if_pos t7)))
    by_cases hm : m8 = send8 v S true7
    · exact last9 rfl (Cookied.give .rfl) h.passed k j ((moveClaims_zero _).trans (if_neg hJ).symm)
        (by rw [if_neg hJ, moveFinals_zero, moveClaims_zero]; exact hm) t w (hr.trans (book_some (want_pos hm)))
    · rw [hr.trans (book_none (want_neg hm))]
      refine ⟨(if_neg fun t => hm ?_).symm, .give .rfl, nofun⟩
      have t8 := (k.takes8 _ _).1 t.1
      rw [moveClaims_zero, moveFinals_zero, e8] at t8
      exact e8.trans ((exact_values _).eight t8)
end Stateless.Steps.Ops.Fix
