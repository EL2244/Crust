import MoulinHelped.Probed.Proof.Plan
open Common.Hop
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {g : Oracles}

theorem link_step (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept')
    (quiet : Says) (stores : Stores) (befores : Befores) (shorts : ShortLinks) (bumps : Bumps) (make : FirstMake) (batch : FirstBatch)
    (hand : FirstHand) (hG : G.Ok) : ∀ (x : Move G) z z' F F', UpLinked g z z' → ¬ Void z → (∀ r s', Void s' → F (r, s') = 0) →
      (∀ r s' t', UpLinked g s' t' → F (r, s') ≤ F' (r, t')) →
      avg (step Task.plan (midMode g) x z) F ≤ avg (step Task.plan (simMode g) x z') F' := by
  rintro x ⟨w₀, s, b⟩ ⟨w', s', l⟩ F F' ⟨ds, p₀, p, γ, e0, P, e1, e2⟩ live dead rel
  dsimp only at P e0 e1 e2
  subst e0 e1 e2
  obtain ⟨w, q, rfl, rfl⟩ : ∃ (w : World G) (q : Passed' G), w₀ = { w with committed := q } ∧ p₀ = w.committed :=
    ⟨{ w₀ with committed := p₀ }, w₀.committed, rfl, rfl⟩
  change Paired g w s ds q p γ l at P
  obtain ⟨W, J, Y, M⟩ := id P
  obtain ⟨k1, k2, k3, k4⟩ := (kept G g hG).2 w s ds W
  have enter {w₁ : World G} {ds q p γ l a κ I} (f : Response G → x.Reply) (R : Ready w₁ g s ds a κ I) (P : Paired g w₁ s ds q p γ l) :
      avg (((laterOn G g midHooks).enter (World.entryAt { w₁ with committed := q } I a κ) (s, false)).map
        fun r => (f r.1, { w₁ with committed := q }, r.2)) F ≤
      avg (((onSign G g).enter (World.entryAt { w₁ with committed := p } I a κ) (s.less γ l, l)).map
        fun r => (f r.1, { w₁ with committed := p }, r.2)) F' := by
    rw [Up.mean_map, Up.mean_map]
    have e := mid_enter hG enters R P.mirrors
    refine (Up.mean_map ..).trans_le ((congrArg (avg · _) e).trans_le ((enter_link quiet stores befores hG P.joined P.sided enters R _ _
      fun r s' γ l m J Y => ?_).trans_eq (Up.mean_map ..).symm))
    exact rel _ _ _ ⟨ds, w₁.committed, p, γ, rfl, ⟨((kept G g hG).2 w₁ _ ds R.well).2.2.1 a κ I _ _ R _ m, J, Y, P.mirrors.later fun b hb =>
      let ⟨b', h1, h2, h3, _⟩ := (holds_enter (e ▸ m)).2 b hb; ⟨b', h1, h2, h3⟩⟩, rfl, rfl⟩
  refine (congrArg (avg · F) ((parts G).1 _ (midMode g) x { w with committed := q } (s, false) link_mid_plain)).trans_le (le_of_le_of_eq ?_
    (congrArg (avg · F') ((parts G).1 _ (simMode g) x { w with committed := p } (s.less γ l, l) sim_plain)).symm)
  rw [show (fun t j => (onSign G g).takes t j (s.less γ l, l)) = s.takes from less_takes, (parts G).2 w _ x p, (parts G).2 w _ x q]
  refine ((Up.mean_bind ..).trans (Up.mean_map ..)).trans_le
    (le_of_le_of_eq (Up.mean_mono _ fun y hy => ?_) ((Up.mean_bind ..).trans (Up.mean_map ..)).symm)
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  cases y with
  | said r w₁ =>
    exact (Up.mean_pure' ..).trans_le ((rel _ _ _ ⟨ds, w₁.committed, p, γ, rfl, ⟨k1 w₁ fr.1 fr.2.1, J.goes fr.2.1,
      crowds_congr fr.2.1.passed ▸ Y, M.goes fr.2.1.passed⟩, rfl, rfl⟩).trans_eq (Up.mean_pure' ..).symm)
  | late y f =>
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
    refine (Up.mean_map ..).trans_le ((late_link truth kept quiet stores befores shorts bumps hG P y _ _ fun r s γ l p₀ P => ?_).trans_eq
      (Up.mean_map ..).symm)
    exact rel _ _ _ ⟨ds, p₀, p, γ, rfl, P, rfl, rfl⟩
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I J.rids
    have look' : (q.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I M.rids
    simp only [MoveOutcome.put, MoveOutcome.rest, ps.run.2.2, Option.elim, look, look']
    refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (Up.mean_bind ..).symm)
    split_ifs at R ⊢ with c
    · refine (Up.mean_pure' ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure' ..).symm)
      exact enter f R ⟨R.well, J.goes ps.grows, crowds_congr ps.grows.passed ▸ Y, M.goes ps.grows.passed⟩
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
      rw [show (midMode g).firstCommit { w₁ with committed := q } a κ (s, false) = (midMode g).firstCommit w₁ a κ (s, false) from rfl]
      have len : ds.length = w₁.committed.length := ps.grows.passed ▸ W.owes.length
      by_cases sd : w₁.Sound Task.plan a.transcript
      · have first : FirstOn g fun t => t = a.transcript.task := fun w₀ w s ds p γ l a' κ I W J h0 h1 h2 h3 h4 h5 => by
          rcases ht : a'.transcript.task with _ | _ | _
          exacts [make firsts G g hG w₀ w s ds p γ l a' κ I W J h0 h1 h2 h3 h4 (by rw [ht]),
            batch firsts G g hG w₀ w s ds p γ l a' κ I W J h0 h1 h2 h3 h4 (by rw [ht]),
            hand firsts G g hG w₀ w s ds p γ l a' κ I W J h0 h1 h2 h3 h4 (by rw [ht])]
        have clen : (w.crowds ds).length = w.committed.length := crowds_length.trans W.owes.length
        refine (Up.mean_congr _ fun r hr => ?_).trans_le ((first w w₁ s ds p γ l a κ I W J (fun k hk dr => ?_) (fun h => live (.inr h)) ps
          (Option.not_isSome_iff_eq_none.1 c) sd rfl (R sd) (fun v => avg (((laterOn G g midHooks).enter
            (World.entryAt { w₁.with I v with committed := q ++ [(I, v)] } I a κ) (s, false)).map
              fun r => (f r.1, { w₁.with I v with committed := q ++ [(I, v)] }, r.2)) F) _ fun v v' l' dr => ?_).trans_eq (Up.mean_map ..).symm)
        · obtain ⟨v, z⟩ := r
          obtain rfl : z = (s, false) := (mid_first_state w₁ a κ _ _ hr).trans (if_pos sd)
          rfl
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 dr
          exact (Y.drawn.2 _ (pair_of_lookup hv) hk).ne clen.symm
        · obtain ⟨γ₀, J', e⟩ := joined_first hG W J ps.grows ps.run.2.2 dr (Y.extra.2 _ (ps.grows.passed ▸ clen.le))
          obtain ⟨⟨aim, π, u, rfl⟩, wd, -⟩ := dr
          have R' := R sd aim π u
          have T := R'.well.tidy
          have cs := crowds_with (I := I) (v := w₁.added a κ aim π + fun j => Pi.single .wideMask (u j)) (D := w₁.due a κ s) len
          have last := List.getElem?_concat_length (l := w₁.crowds ds)
            (a := (w₁.due a κ s).crowd w₁.committed.length (w₁.of w₁.committed.length) (w₁.added a κ aim π + fun j => Pi.single .wideMask (u j)))
          rw [← cs] at last
          have := enter f R' ⟨R'.well, J', cs ▸ Sided.first (crowds_congr ps.grows.passed ▸ Y) wd.grown hG (T.ok last)
            (fun C' hC' d u1 u2 => ?_) _ γ₀, (M.goes ps.grows.passed).first len⟩
          · rw [e] at this; exact this
          · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC'
            have lt := (List.getElem?_eq_some_iff.1 hn).1
            exact lt.ne (T.crowd_eq (cs ▸ (List.getElem?_append_left lt).trans hn) last u1 u2).1
      · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun r hr => ?_)) zero_le
        obtain ⟨v, z⟩ := r
        obtain rfl : z = (s, true) := (mid_first_state w₁ a κ _ _ hr).trans (if_neg sd)
        exact (Up.mean_map ..).trans_le (Up.mean_le _ fun y hy => (dead _ _ (void_enter (.inl rfl) y hy)).le)
theorem probed_less (s : State G) (γ : Gap G) (l : List Box.KeyState) (c r) : (s.less γ l).probed g c r = s.probed g c r := by
  unfold State.probed
  rcases h : s.runs[c]? with _ | a
  · rw [show (s.less γ l).runs[c]? = none by simp [State.less, h]]
  · rw [less_get h, show (s.less γ l).fast.waits = s.fast.waits from rfl]
    cases s.fast.waits.lookup c <;> rfl
theorem linksP : LinksP := by
  intro G g A hG
  refine val_le_live (UpLinked g) Void (fun _ _ d => if_pos d) (fun x z d r hr => ?_) (fun o z z' h => wins G g z z' o hG h)
    (fun x z z' F F' h live dead rel => ?_) A _ _
    ⟨[], [], [], ⟨0, 0, [], []⟩, rfl, ⟨(kept_holds G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩,
      ⟨⟨rfl, fun _ _ => rfl⟩, nofun, nofun, ⟨rfl, nofun⟩, nofun⟩, ⟨rfl, nofun⟩⟩, rfl, rfl⟩
  · by_cases e : ∃ c q, x = .online (.peek c q)
    · obtain ⟨c, q, rfl⟩ := e
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact d
    · exact void_stays parts x z d r (stepP_other (midMode g) (tests g) (fun c q u => e ⟨c, q, u⟩) z ▸ hr)
  · by_cases e : ∃ c q, x = .online (.peek c q)
    · obtain ⟨c, q, rfl⟩ := e
      refine (Up.mean_pure ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure ..).symm)
      have same : z'.2.1.probed g c q = z.2.1.probed g c q := by
        obtain ⟨_, _, _, γ, -, -, -, e⟩ := h
        rw [e, probed_less]
      exact (rel _ _ _ h).trans_eq (congrArg (fun y => F' (y, z')) same.symm)
    · refine (congrArg (avg · F) (stepP_other (midMode g) (tests g) (fun c q u => e ⟨c, q, u⟩) z)).trans_le (le_of_le_of_eq ?_
        (congrArg (avg · F') (stepP_other (simMode g) (tests g) (fun c q u => e ⟨c, q, u⟩) z').symm))
      exact link_step parts fronts_holds firsts_holds enters_holds truth kept_holds (says_of saysTags_holds) stores_holds befores
        shortLinks_holds bumps_holds firstMake firstBatch firstHand hG x z z' F F' h live dead rel
end MoulinHelped
