import MoulinHelped.Adaptive.Proof.LinkLiftBase
/-! # Before round 4 of the tag test a party sends the same messages in all members -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {h h₁ : Held G} {Φ : Fam G} {u : Noise G} {C : Crowd G}
  {a : OnlineRun G} {i : Party G} {d : Transcript G}

theorem hand_of (hb : C.t matches .reshare ..) : ∃ S key ρ, C.t = .reshare S key ρ := by
  rcases e : C.t with _ | _ | _ <;> rw [e] at hb
  exacts [absurd hb Bool.false_ne_true, absurd hb Bool.false_ne_true, ⟨_, _, _, rfl⟩]
/-- Where a party has come past the coin, each honest new party has passed its commit point. -/
theorem unstuck (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (re : s.Reached C i d) (hb : C.t matches .reshare ..)
    (late : C.lag 2 < C.at d) : ¬ Stuck w C := by
  rintro ⟨j, hj, new, k, hk, pt⟩
  obtain ⟨S, key, ρ, ht⟩ := hand_of hb
  have tg := UpTag.tagged_past (by simp [ht]) (by decide) re late (Task.testers_new new ▸ hj)
  have := unparted enters_holds hG W new (W.entered_of_tag hC tg (re.under.upto _) new) (mem_of_mem_erase hk) (ne_of_mem_erase hk)
  exact pt.elim this.1 this.2
/-- If no tag stands at round 4, no party has come past it. -/
theorem not_past (hG : G.Ok) (T : s.Tidy g (w.crowds ds)) (hC : (w.crowds ds)[C.no]? = some C) (re : s.Reached C i d) (hb : C.t matches .reshare ..)
    (no : ∀ j d, s.Tagged j d → C.Under d → C.at d ≠ C.lag 4) : C.at d ≤ C.lag 4 := not_lt.1 fun late => by
  obtain ⟨S, key, ρ, ht⟩ := hand_of hb
  have nb : ¬ C.t matches .batch .. := by simp [ht]
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (UpTag.testers_count hG (T.ok hC) nb))
  exact no j _ (UpTag.tagged_past nb (by decide) re late hj) (re.under.upto _) (Crowd.at_upto late.le)
theorem Members.early (M : Members g w ds Φ h) (hG : G.Ok) (W : Well w g h.s ds) (hC : (w.crowds ds)[C.no]? = some C) (re : h.s.Reached C i d)
    (hb : C.t matches .reshare ..) (op : C.no ∉ Φ.shut) (ne : C.at d ≠ C.lag 4) : C.at d < C.lag 4 := by
  rcases (M.bumps C (List.mem_of_getElem? hC) hb op).2 with st | e
  · refine not_le.1 fun c => unstuck hG W hC re hb (lt_of_lt_of_le ((UpTag.lag_lt le_rfl).2 (by decide)) c) st
  · exact lt_of_le_of_ne (not_past hG W.tidy hC re hb fun j d tg u => (e j d tg u).ne) ne

theorem blind_zero {P} (z : (Fam.gap w Φ u).post a.own.1 a.party = 0) : Tags.Blind g (Fam.gap w Φ u) a P := by
  refine ⟨fun key share _ => ?_, fun f k _ => by rw [Tags.gap_zero _ z], fun _ _ => z⟩
  rw [Tags.gap_zero _ z]
  exact ((congrArg _ (smul_zero _)).trans (add_zero _)).symm
theorem handSum_mask (t : Task G) (ρ : ℕ) (o : OutputShares) (x : Vals) : handSum t i ρ (o + Pi.single .wideMask x) = handSum t i ρ o := by
  have e (y : Output) (h : y ≠ .wideMask) : (o + Pi.single .wideMask x : OutputShares) y = o y := by simp [h]
  simp only [handSum, triples, e .key nofun, e .pad nofun, e .tagTest nofun]
theorem Members.blind (M : Members g w ds Φ h) (W : Well w g h.s ds) (hC : (w.crowds ds)[C.no]? = some C) (hn : a.own.1 = C.no)
    (own : C.at a.transcript = 0 → ∃ x, a.own.2 = C.E a.party + Pi.single .wideMask x)
    (early : C.t matches .reshare .. → C.no ∉ Φ.shut → C.at a.transcript < C.lag 4) :
    Tags.Blind g (Fam.gap w Φ u) a (C.flow g a.party a.transcript) := by
  by_cases z : (Fam.gap w Φ u).post a.own.1 a.party = 0
  · exact blind_zero z
  have hb : C.t matches .reshare .. := by_contra fun c => z (hn ▸ congrFun (M.post_zero hC c) _)
  have op : C.no ∉ Φ.shut := fun c => z (hn ▸ congrFun (Fam.post_of_pre (Fam.pre_shut c)) _)
  have post := Fam.post (Φ := Φ) (u := u) W.owes hC a.party
  have hj : a.party ∈ C.t.receivers \ G.corrupt := by_contra fun c => z (hn ▸ post.trans (if_neg c))
  rw [if_pos hj, Fam.pre_open op] at post
  have B := (M.bumps C (List.mem_of_getElem? hC) hb op).1
  obtain ⟨τ, h1, h2, h3, -⟩ := B.test (nth u C.no)
  replace h1 := h1 _ hj
  have first := B.first (nth u C.no) _ hj
  have own' : ((Fam.gap w Φ u).run a).own.2 = a.own.2 + fill C.t a.party 0 (Φ.Γ C.no (nth u C.no) a.party) := by
    rw [← post, ← hn]; rfl
  generalize fill C.t a.party 0 (Φ.Γ C.no (nth u C.no) a.party) = φ at h1 first own'
  replace early := early hb op
  obtain ⟨S, key, ρ, ht⟩ := hand_of hb
  have lag := Crowd.lag_hand ht
  have D := C.does g a.party a.transcript
  have test (k : ℕ) (hk : k ∈ [0, 1, 2, 7]) : element ((a.own.2 + φ) .tagTest) k = element (a.own.2 .tagTest) k := by
    rw [Pi.add_apply, element_add, h1.1, element_smul, h2 k hk, mul_zero, add_zero]
  refine ⟨fun key share m => ?_, fun f k e => ?_, fun b e => ?_⟩
  · generalize (C.flow g a.party a.transcript).head g = q, (C.flow g a.party a.transcript).asks g = y at D m
    cases D
    case fail h' => exact absurd (h' _ m) nofun
    case store _ h6 _ => rw [h6, lag, lag] at early; omega
    all_goals simp at m
  · rw [e] at D
    rw [own']
    generalize (C.flow g a.party a.transcript).asks g = y at D
    cases D with
    | @hand0 S' key' ρ' ht' h0 =>
      obtain ⟨x, hx⟩ := own h0
      obtain rfl : ρ' = Tags.land C.t := by rw [ht']; rfl
      refine congrArg (fun v => ({ sum := v } : Message G)) ?_
      rw [hx, add_right_comm, handSum_mask, handSum_mask, first]
    | @tag n _ hn' ha =>
      refine UpTag.list_congr fun _ => ?_
      rw [ha, lag, lag] at early
      obtain rfl | rfl : n = 2 ∨ n = 3 := by have := mem_Icc.1 hn'; omega
      · show entryCoin C.coinAt _ = entryCoin C.coinAt _
        rw [show C.coinAt = 7 by simp only [Crowd.coinAt, ht], entryCoin, test 7 (by simp)]; rfl
      · show entryKey (C.record _) C.more C.r _ = entryKey (C.record _) C.more C.r _
        have r1 : C.record a.transcript (a.own.2 + φ) = C.record a.transcript a.own.2 := by
          simp only [Crowd.record, ht, handShare, Pi.add_apply, h1.2, add_zero]
        have r2 : C.more C.r (a.own.2 + φ) = C.more C.r a.own.2 := by
          simp only [Crowd.more, ht]
          refine ((lin_handFit C.r).map_add ..).trans (add_eq_left.2 ?_)
          rw [h1.1, h1.2, ← smul_zero (vanishing (Tags.land C.t) a.party), cat_smul, ← fitSumL_apply, map_smul, fitSumL_apply, h3, smul_zero]
        rw [entryKey, entryKey, r1, r2, test 0 (by simp), test 1 (by simp)]
    | store => rfl
    | key0 h | key1 h | key2 h | key3 h | load0 h | load1 h | wave3 h | wave4 h | wave5 h | wave6 h | wave7 h | wave8 h => cases ht.symm.trans h
  · rcases done_cases e with ⟨c, -⟩ | ⟨_, _, _, c, -⟩
    · cases c
    · cases ht.symm.trans c
/-- The family stays when the state goes on and no new tag stands at round 4 of an open resharing. -/
theorem Members.step (M : Members g w ds Φ h) (hG : G.Ok) (W : Well w g h₁.s ds) (well : ∀ u, Well (Fam.world w Φ u) g (Fam.held w Φ u h₁).s ds)
    (tags : ∀ τ ∈ h₁.s.tags, τ ∈ h.s.tags ∨ ∀ C ∈ w.crowds ds, C.t matches .reshare .. → C.Under τ.2.1 → C.at τ.2.1 = C.lag 4 → C.no ∈ Φ.shut)
    (ghosts : ∀ a ∈ h₁.ghosts, a.party ∈ G.corrupt) : Members g w ds Φ h₁ := by
  refine ⟨well, M.base, M.zero, M.shut, fun C hC hb op => ⟨(M.bumps C hC hb op).1, (M.bumps C hC hb op).2.imp_right fun e => ?_⟩, ghosts⟩
  have no (j d) (tg : h₁.s.Tagged j d) (un : C.Under d) : C.at d ≠ C.lag 4 := fun c => by
    obtain ⟨τ, m, rfl, rfl⟩ := tg
    exact (tags τ m).elim (fun m => (e _ _ ⟨τ, m, rfl, rfl⟩ un).ne c) fun x => op (x C hC hb un c)
  rintro j d ⟨τ, m, rfl, rfl⟩ un
  exact lt_of_le_of_ne (not_past hG W.tidy (crowd_at hC) (Hand.tag_under W.tidy hC m un).1 hb no) (no _ _ ⟨τ, m, rfl, rfl⟩ un)
end MoulinHelped.Adaptive.Link
