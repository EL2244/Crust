import MoulinHelped.Adaptive.Proof.LinkMatchTied
/-! # The match at the begin of round 4 -/
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags (Elt)
variable {G : Setup} {g : Oracles} {w : World G} {ds : List (Due G)} {C : Crowd G} {h : Held G} {Φ : Fam G} {u : Noise G} {γ : Gap G}
  {l : List Box.KeyState} {tk : ℕ → Elt} {pin pin' : ℕ → Option (Elt × Elt)} {c : ℕ} {r : Broadcast G} {o : Private G} {a : OnlineRun G}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

/-- The session in which round 4 begins, seen from the member that fits the gap δ. -/
theorem hand_member (hG : G.Ok) (W : Well w g h.s ds) (M : Members g w ds Φ h) (F : Fourth g w h.s ds c r o a C) (open' : C.no ∉ Φ.shut)
    (ht : C.t = .reshare S key ρ) (fit : Fit C) (H : @HidesHand _ ⟨tk, pin⟩ G w h.s C (γ C.no) key ρ l) {δ : Elt × Elt} (was : pin C.no = some δ)
    (now : pin' C.no = none) (d : Transcript G) (hd : d = (a.took r).transcript) (D : Elt) (hD : D = lack C d (boxKey l key.keyNo) (tk key.keyNo))
    (h4 : (nth u C.no).2 = D - δ.2)
    (h3 : (δ.1 + (nth u C.no).1) * (gapOf C d - D) + (Crowd.test C 3 + (nth u C.no).1) * D = 0) :
    @HidesHand _ ⟨tk, pin'⟩ G (Fam.world w Φ u) (Fam.held w Φ u h).s (moved (Φ.pre u C.no) C) (wider γ w Φ u C.no) key ρ l := by
  have hC := W.tidy.at_no F.run.2
  have ok := W.tidy.ok hC
  have free := not_stuck hG W hC F.reached (F.four.2 ▸ (UpTag.lag_lt le_rfl).2 (by decide))
  have B := (M.bumps C (List.mem_of_getElem? hC) F.four.1 open').1
  obtain ⟨τ, he, calm, row, st⟩ := B.test (nth u C.no)
  obtain ⟨t3, t4, t5⟩ := st.resolve_left free
  have old := B.old (nth u C.no)
  have first := B.first (nth u C.no)
  rw [← Fam.pre_open open'] at he old first
  have land : Tags.land C.t = ρ := by rw [ht]; rfl
  have gap (j) (hj : j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) : wider γ w Φ u C.no j = γ C.no j + fill C.t j 0 (Φ.pre u C.no j) :=
    congrArg (_ + ·) (M.post_eq W.owes hC hj)
  have seat {j} (hj : j ∈ C.t.receivers \ G.corrupt) := gap j (sdiff_subset_sdiff subset_union_right Subset.rfl hj)
  obtain ⟨olds, news, σ, test, coin, rest⟩ := H
  obtain ⟨mask, s0, s1, fits, op⟩ := rest.resolve_left free
  change (pin C.no).elim _ _ at op
  rw [was] at op
  obtain ⟨-, ⟨s3, s4⟩, prod⟩ := op
  obtain ⟨s2, s5⟩ := prod fit
  have rr := r_moved hG ok ht he calm
  have el (k) : element (σ + τ) k = element σ k + element τ k := element_add ..
  refine @HidesHand.mk _ ⟨tk, pin'⟩ _ _ _ _ _ _ _ _ (fun j hj => (olds j hj).imp_right fun e => ?_) (fun j hj => (news j hj).imp_right fun e => ?_)
    ⟨σ + τ, fun j hj => ?_, by rw [el, coin, calm 7 (by simp), add_zero], .inr ⟨fun j hj => ?_, by rw [el, s0, calm 0 (by simp), add_zero],
      by rw [el, rr, s1, calm 1 (by simp), add_zero], by rw [rr, UpTag.fit_add, row, add_zero]; exact fits, ?_⟩⟩
  · rwa [gap j (sdiff_subset_sdiff subset_union_left Subset.rfl hj), old j hj, add_zero]
  · show handSum C.t j ρ (C.E j + _ - _) = handSum C.t j ρ (C.E j + _)
    rw [seat hj, add_sub_add_right_eq_sub, e, ← land, first j hj]
  · rw [seat hj, Pi.add_apply, test j hj, (he j hj).1, land, smul_add]
  · rw [seat hj, Pi.add_apply, (he j hj).2, add_zero]; exact mask j hj
  · show (pin' C.no).elim _ _
    rw [now]
    have F' := F.member hG W M u
    refine ⟨a.party, d, hd ▸ F'.reached, hd ▸ F'.four.2, ?_, ?_⟩
    · rw [l_zero, record_moved hG ok ht he, test_moved hG ok ht he]
      simp only [el, calm 0 (by simp), calm 1 (by simp), calm 2 (by simp), add_zero, s2, s4, t4, h4, hD, lack, ← s1]
      ring
    · rw [y_eq, (gap_moved hG ok ht he calm 0 0).1, test_moved hG ok ht he]
      simp only [el, s5, s3, s4, t3, t4, t5 fit, h4]
      linear_combination h3

theorem matches_holds : Matches := by
  intro G g w ds h Φ c r o a C t hG M T F open'
  obtain ⟨-, -, W, -⟩ := T 0
  have hC := W.tidy.at_no F.run.2
  have mC := List.mem_of_getElem? hC
  obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, C.t = .reshare S key ρ := by have := F.four.1; revert this; cases C.t <;> simp
  obtain ⟨i, hi⟩ := honest_nonempty hG (W.tidy.ok hC)
  obtain ⟨x₁, hx₁, -⟩ := (Hand.holds_key W mC (.inr ⟨ρ, ht⟩)).2.2 i hi
  obtain ⟨-, C₀, h₀, made, x, hx, d₀, wr⟩ := Hand.anchor hG W _ _ hx₁ rfl
  by_cases bad : Lucky C C₀ (a.took r).transcript
  · exact .inl (all_dead hG W M F open' ht h₀ made hx wr bad)
  obtain ⟨fit, good⟩ := not_or.1 bad
  obtain ⟨φ, hφ⟩ := match_pair good (Crowd.test C 3)
  have lt : C.no < ds.length := crowds_length (w := w) ▸ (List.getElem?_eq_some_iff.1 hC).1
  let no : Fin G.maxRuns := ⟨C.no, lt.trans_le M.shut.2⟩
  have here (u : Noise G) (v) : nth (update u no v) C.no = v := (nth_fin _ no).trans (update_self ..)
  have there (u : Noise G) (v) {m : ℕ} (ne : m ≠ C.no) : nth (update u no v) m = nth u m := by
    rw [nth_eq, nth_eq]
    exact dite_congr rfl (fun _ => update_of_ne (fun e => ne (congrArg Fin.val e)) ..) fun _ => rfl
  refine .inr ⟨no, φ, rfl, fun d => ?_⟩
  intro Φ' z
  have zero (m : ℕ) (ne : m ≠ C.no) : Φ.pre (Pi.single no (φ d)) m = 0 := by
    refine Eq.trans ?_ (Fam.pre_zero M.base m)
    unfold Fam.pre; rw [Pi.single, there 0 _ ne]
  have add (u : Noise G) : Φ'.member u z = Φ.member (update u no (φ d)) (w, h) := member_add (fun m => by
    by_cases e : m = C.no
    · rw [e, Fam.pre_shut (Φ := Φ') (mem_insert_self ..), add_zero, Fam.pre_open open', Fam.pre_open open', here, Pi.single, here]
    · rw [zero m e, zero_add]
      unfold Fam.pre; rw [there _ _ e]; exact if_congr (by simp [Φ', e]) rfl rfl) _
  refine ⟨⟨fun u => ?_, M.base, fun m hm => M.zero m fun C₁ h₁ => hm (moved _ C₁) (Fam.crowd W.owes h₁), ⟨fun m hm => (mem_insert.1 hm).elim (· ▸ lt) (M.shut.1 m), M.shut.2⟩,
    fun C₁ h₁ hand op => ?_, M.ghosts⟩, add, fun δ => ?_⟩
  · rw [show Fam.world z.1 Φ' u = _ from congrArg Prod.fst (add u), show Fam.held z.1 Φ' u z.2 = _ from congrArg Prod.snd (add u)]
    exact M.well _
  · obtain ⟨C₂, h₂, rfl⟩ := crowd_back W h₁
    obtain ⟨ne, op⟩ := not_or.1 (mt mem_insert.2 op)
    rw [zero C₂.no ne, moved_zero] at hand ⊢
    obtain ⟨B, e⟩ := M.bumps C₂ (List.mem_of_getElem? h₂) hand op
    exact ⟨⟨B.old, B.first, B.test⟩, e⟩
  · obtain ⟨p, γ, -, J, N, e, B⟩ := T (update δ no d)
    obtain ⟨ρ₀, mk⟩ := made.make
    obtain ⟨-, -, -, -, -, -, -, -, ⟨k1, k2⟩, -⟩ := @Joined.make _ (Φ.side _ _) _ _ _ _ _ _ _ _ _ _ J (crowd_at h₀) _ mk
    rw [made.of] at k1 k2
    refine ⟨p, wider γ w Φ (Pi.single no (φ d)), M.well _, joined_member W zero M hC F.four.1 J (fun m ne => ?_) ?_,
      noted_member W zero hC F.four.1 N, e.trans (congrArg strip down_member.symm), buffered_member W zero hC F.four.1 B⟩
    · rw [there _ _ ne]; exact if_congr (by simp [Φ', ne]) rfl rfl
    · unfold Hides
      rw [show (moved (Φ.pre (Pi.single no (φ d)) C.no) C).t = _ from ht]
      refine hand_member hG W M F open' ht (not_not.1 fit) (@Joined.hand _ (Φ.side _ _) _ _ _ _ _ _ _ _ _ _ J hC _ _ _ ht) (δ := d)
        ((if_neg open').trans (congrArg some (here ..))) (if_pos (mem_insert_self ..)) _ rfl
        (lack C (a.took r).transcript (raised (C₀.tot .key)) (element (C₀.tot .macKeys) 1)) (congrArg₂ _ k1.symm k2.symm) ?_ ?_
      · rw [Pi.single, here]; exact (hφ d).1
      · rw [Pi.single, here]; exact (hφ d).2
end MoulinHelped.Adaptive.Link
