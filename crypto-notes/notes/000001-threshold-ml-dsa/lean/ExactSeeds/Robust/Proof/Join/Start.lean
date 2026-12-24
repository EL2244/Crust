import ExactSeeds.Robust.Proof.Join.StartRel
/-! # The start of a batch keeps the two games side by side -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup Start

theorem stepStart_of (join : JoinRenamed) (usable : UsableStays) (marks : MarksStay) (tidy : TidyStays) : StepStart := by
  intro Γ G J h H E cap a s hid S S' c u v pick R _
  rcases c with _ | c
  · exact pick.elim
  cases c <;> try exact pick.elim
  rename_i i x
  have e' := request_numbers R (i := i) (x := x)
  cases e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) with
  | none =>
    rw [left_none H s hid e, right_none H E cap s hid (e'.trans (by rw [e]; rfl))]
    exact .pure (Or.inr ⟨rfl, R⟩)
  | some r =>
    rw [e, Option.map_some] at e'
    have e₂ : (J a.2).request x (v.1.books i).length (byName (v.1.books i)) = some r := by
      rw [byName_eq R, ← (R.party i).books.length_eq]; exact e
    have hl : ((u.1.st.party i).books.map (·.req)).length = (u.1.st.party i).books.length := List.length_map ..
    have rj := rules_join (J := J a.2) H a s i ((u.1.st.party i).books.map (·.req)) r (u.1.st.party i).mind
    rw [hl] at rj
    by_cases ht : ∃ y, Taken u.2.2.1 ((J a.2).holder i) x y
    swap
    · rw [right_untaken H E cap s hid e' e₂ fun y k => ht ⟨y, (taken_iff R _ y).1 k⟩]
      rcases rj with rj | ⟨rj, -⟩
      · rw [left_refused H s hid e rj]; exact .pure (Or.inr ⟨rfl, R⟩)
      · rw [left_untaken H s hid e rj fun y k => ht ⟨y, k⟩]; exact .pure (Or.inr ⟨rfl, R⟩)
    obtain ⟨y, ht⟩ := ht
    have R₁ := rel_named R e'
    have hx : x ∈ namesWith v.1.names x := by unfold namesWith; split_ifs with k <;> simp [k]
    have hi : (namesWith v.1.names x).idxOf x = v.1.names.idxOf x := by
      unfold namesWith; split_ifs with k
      · rfl
      · rw [List.idxOf_append_of_notMem k, List.idxOf_eq_length k]; simp
    set v₁ : Right J h a := ({ v.1 with names := namesWith v.1.names x }, idealWith v.1.names x (onBatch (numbers u v i x) r) v.2.1,
      v.2.2.1, ()) with hv
    obtain ⟨o, p', o', st', j1, j2, j3⟩ := join Γ G (J a.2) (rule J h) H cap a s (Empty ⊕ G.Hash)
      (Two (fun _ => Unit) Engine.Hash.Ans) (numbers u v₁ i x) ((u.1.st.party i).books.map (·.req)) i r (u.1.st.party i).mind v₁.2.1.2.1
      (hl ▸ minds_congr (fun _ => numbers_lt) (R₁.party i).minds) (holds_named R₁ hx e)
      (by rw [hl, numbers_self]; exact fun b l => numbers_lt (u := u) (v := v₁) (x := x) l ▸ number_new R₁ ht l)
    rw [hl] at j1 j2 j3
    rw [numbers_self, show v₁.1.names.idxOf x = v.1.names.idxOf x from hi] at j2
    have vd : voided v₁.2.1.1 (v.1.names.idxOf x) = v₁.2.1.1 := hi ▸ voided_eq R₁ ht hx
    rw [right_taken H E cap s hid e' e₂ ((taken_iff R _ y).2 ht) j2 (j3.imp (·.2.1) (·.2.1))]
    rcases j3 with ⟨rfl, rfl, M, -, hs⟩ | ⟨rfl, rfl, rfl⟩
    · rcases rj with rj | ⟨rj, hc, free⟩
      · cases j1.symm.trans rj
      cases j1.symm.trans rj
      have U (rid) : Usable ((joinedState u.1.st i x rid r).party i) := by
        have := usable Γ G (J a.2) H a s hid (moved hid) a.2 (.inr (.start i x)) u.1.st S S'
          (fun l => ⟨(R.party l).usable, _, _, (R.party l).minds⟩) fun l hl => by
            by_contra hb
            obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ hb
            obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
            exact ((R.party l).record n B hn).1 hl
        rw [host_done H s e rj] at this
        exact this (.started rid none) i
      have same := R.desks.same
      have cnt : v.1.inner.desk.state.1.count = u.2.2.1.desk.state.1.count :=
        (congrArg SeedEngine.Setting.Func.count same.2.2.2.2.2.2 :)
      rw [left_taken H s hid e rj ht, same.2.2.2.1]
      simp only [restLaw_congr ((J a.2).holder i) x ⟨same.1, same.2.1, same.2.2.1⟩ cnt]
      refine coupled_twice _ _ _ _ fun rid hr m hm => ?_
      have t := (tidy Γ G (J a.2) (h a.2) a.2 S (.inr (.start ((J a.2).holder i) x ())) u.2.2 _ (by
        rw [law_watch_taken ht]
        exact (PMF.mem_support_bind_iff _ _ _).2 ⟨rid, hr, (PMF.mem_support_map_iff _ _ _).2 ⟨m, hm, rfl⟩⟩)).2.2 R.tidy
      by_cases f : Free u.2.2.1.desk.state.1 ((J a.2).holder i) x y rid
      · have f' := (hollow_free same.2.2.2.2.2.2 _ x y rid).2 f
        simp only [innerAfter, if_pos f, if_pos f', hostAfter, rightAfter, if_true] at t ⊢
        rcases t with t | t | ⟨t, -⟩
        · exact Or.inl (Or.inl t)
        · exact Or.inl (Or.inr (Or.inl t))
        · refine Or.inr ⟨trivial, ?_⟩
          have jc (r w) : joinedClerk v₁.1 i x rid r w = joinedClerk v.1 i x rid r w := by
            have nm : namesWith v₁.1.names x = namesWith v.1.names x := if_pos hx
            simp only [joinedClerk, nm]; rfl
          have := rel_joined R₁ S S' marks E hid ht f hr hx hc e free M (U rid) _ _ t
          rw [jc] at this
          rw [vd, hs]
          exact this
      · simp only [innerAfter, if_neg f]
        exact Or.inl (Or.inl (clash_of_not_free R.tidy ht hr f))
    · rcases rj with rj | ⟨rj, -⟩
      swap
      · cases j1.symm.trans rj
      rw [left_refused H s hid e rj]
      refine coupled_point fun z hz => Or.inr ?_
      obtain ⟨rid, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      unfold innerAfter
      split_ifs
      · simp only [rightAfter, reduceCtorEq, if_false]
        rw [vd]
        exact ⟨trivial, R₁⟩
      · exact ⟨rfl, R⟩
end ExactSeeds.Robust.Join.Proof
