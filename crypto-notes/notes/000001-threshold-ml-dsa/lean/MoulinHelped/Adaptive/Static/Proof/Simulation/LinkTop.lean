-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkTop`.
import Common.Hops.Proof.LawSim
import MoulinHelped.Adaptive.Static.Proof.Fast.UpVoid
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkFirst
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkLate
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {g : Oracles}

theorem val_le_live {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (Dead : σ → Prop) (zero : ∀ a s, Dead s → fin a s = 0)
    (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → ¬ Dead s → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → Hop.val h fin p s ≤ Hop.val h' fin' p t := by
  have dead (p : Prog Q R α) : ∀ s, Dead s → Hop.val h fin p s = 0 := by
    induction p with
    | ret a => intro s d; rw [val_ret, zero a s d]
    | draw q k ih => intro s d; rw [val_draw]; exact le_zero_iff.1 (Up.mean_le _ fun b _ => (ih b s d).le)
    | ask x k ih => intro s d; rw [val_ask]; exact le_zero_iff.1 (Up.mean_le _ fun r hr => (ih r.1 r.2 (stays x s d r hr)).le)
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact Up.mean_mono _ fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r
    by_cases d : Dead s
    · rw [dead _ s d]; exact zero_le
    · rw [val_ask, val_ask]; exact step x s t _ _ r d (fun r s' d => dead _ s' d) fun r s' t' => ih r s' t'

theorem sim_plain : (simMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem lookup_isSome_fst {α β : Type} [BEq α] [LawfulBEq α] (a : α) : ∀ {x y : List (α × β)}, x.map (·.1) = y.map (·.1) →
    (x.lookup a).isSome = (y.lookup a).isSome
  | [], [], _ => rfl
  | (b, _) :: x, (b', _) :: y, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain rfl : b = b' := h.1
    rw [List.lookup_cons, List.lookup_cons]
    cases a == b
    exacts [lookup_isSome_fst a h.2, rfl]

variable {w : World G} {s : State G} {ds : List (Due G)} {q p : Passed' G} {γ : Gap G} {l : List Box.KeyState}
theorem Mirrors.later {s' : State G} (M : Mirrors w s ds q) (h : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, b'.party = b.party ∧ b'.own.1 = b.own.1) :
    Mirrors w s' ds q := ⟨M.rids, fun no D C y hD hC hy j hj f => M.due no D C y hD hC hy j hj fun b hb e =>
      let ⟨b', hb', e1, e2⟩ := h b hb; e2 ▸ f b' hb' (e1.trans e)⟩
theorem Mirrors.goes {w' : World G} (M : Mirrors w s ds q) (h : w'.committed = w.committed) : Mirrors w' s ds q :=
  ⟨h ▸ M.rids, crowds_congr h ▸ M.due⟩
theorem Mirrors.first {D : Due G} {I v} (M : Mirrors w s ds q) (len : ds.length = w.committed.length) :
    Mirrors (w.with I v) s (ds ++ [D]) (q ++ [(I, v)]) := by
  have plen : q.length = w.committed.length := by simpa using congrArg List.length M.rids
  refine ⟨by simp only [World.with, List.map_append, M.rids, List.map_cons, List.map_nil], fun no D' C y hD hC hy j hj hb => ?_⟩
  rw [crowds_with len] at hC
  rcases lt_trichotomy no ds.length with hn | rfl | hn
  · rw [List.getElem?_append_left hn] at hD
    rw [List.getElem?_append_left (crowds_length ▸ hn)] at hC
    rw [List.getElem?_append_left (by omega)] at hy
    exact M.due no D' C y hD hC hy j hj hb
  · rw [List.getElem?_concat_length] at hD
    rw [← crowds_length (w := w), List.getElem?_concat_length] at hC
    rw [len, ← plen, List.getElem?_concat_length] at hy
    obtain rfl := Option.some.inj hD; obtain rfl := Option.some.inj hC; obtain rfl := Option.some.inj hy
    rfl
  · rw [List.getElem?_eq_none (by simp; omega)] at hD; cases hD
def Brief' (y : OnlineMove G) : Prop := y matches .fastSign .. ∨ y matches .fastNext ..
theorem late_still (truth : Truth) (kept : Kept') (quiet : Says) (stores : Stores) (befores : Befores) (shorts : ShortLinks) (hG : G.Ok)
    (P : Paired g w s ds q p γ l) (y : OnlineMove G) (still : ∀ c r x a Q, y = .next c r x → s.runs[c]? = some a →
      a.take s.tags (fun _ => False) r x = some (.inr Q) → s.Undrawn g a.own.1 Q) (F F')
    (h : ∀ r s' γ l, Paired g w s' ds q p γ l → F (r, s') ≤ F' ((r, s'.less γ l), l)) :
    avg (fixed g (State.answer midHooks y s)) F ≤ avg (onBox G g (State.answer Sim.hooks y (s.less γ l)) l) F' := by
  have e : fixed g (State.answer midHooks y s) = fixed g (State.answer stillHooks y s) := mid_still y still
  have end' (r s' γ l) (m : (r, s') ∈ (fixed g (State.answer stillHooks y s)).support) (J : Joined g w s' ds p γ l)
      (Y : Sided g s' (w.crowds ds) γ l) : F (r, s') ≤ F' ((r, s'.less γ l), l) :=
    h r s' γ l ⟨((kept G g hG).2 w s ds P.well).2.2.2 y _ _ (fits_ideal g) _ m, J, Y, P.mirrors.later fun b hb =>
      let ⟨b', h1, h2, h3, _⟩ := (holds_answer (e ▸ m)).2 b hb; ⟨b', h1, h2, h3⟩⟩
  rcases Classical.em (Brief' y) with c | c
  · exact shorts G g w s ds q p γ l y hG P c F F' fun r s' γ l m => end' r s' γ l (e ▸ m)
  · exact e ▸ answer_link quiet stores befores hG P.well P.joined P.sided truth y c still F F' end'
theorem late_link (truth : Truth) (kept : Kept') (quiet : Says) (stores : Stores) (befores : Befores) (shorts : ShortLinks) (bumps : Bumps)
    (hG : G.Ok) (P : Paired g w s ds q p γ l) (y : OnlineMove G) (F F')
    (h : ∀ r s' γ l p₀, Paired g { w with committed := p₀ } s' ds q p γ l → F (r, s') ≤ F' ((r, s'.less γ l), l)) :
    avg (fixed g (State.answer midHooks y s)) F ≤ avg (onBox G g (State.answer Sim.hooks y (s.less γ l)) l) F' := by
  by_cases still : ∀ c r x a Q, y = .next c r x → s.runs[c]? = some a → a.take s.tags (fun _ => False) r x = some (.inr Q) →
      s.Undrawn g a.own.1 Q
  · exact late_still truth kept quiet stores befores shorts hG P y still F F' fun r s' γ l P' => h r s' γ l w.committed P'
  simp only [State.Undrawn, not_forall, not_or] at still
  obtain ⟨c, r, x, a, Q, rfl, ha, ht, f, k, hf, n, of, x₁, y₁, st, n2, nd⟩ := still
  have hm := List.mem_of_getElem? ha
  obtain ⟨C, hC, hC', hn, -⟩ := P.well.crowd hm
  rcases (truth G g s _ hG P.well.tidy a hm C hC).1 r x Q ht with rfl | ⟨rfl, re⟩
  · cases hf
  obtain ⟨nb, hk, hl, rfl⟩ := tag_step hf st
  obtain ⟨-, rfl, rfl, rfl⟩ := Step.tag.inj st
  have asks := tag_asks hf st
  have d : UpTag.Draws s a.own.1 n := not_or.2 ⟨n2, nd⟩
  have d' : UpTag.Draws (s.less γ l) (a.less γ).own.1 n := not_or.2 ⟨n2, mt (P.sided.drawn_iff _ _).1 nd⟩
  rw [UpTag.draws_mid ha ht hf asks st d, UpTag.draws_sim (less_get ha) ht hf asks st d', Up.mean_bind, Up.mean_bind]
  refine bumps G g w s ds q p γ l C (a.took r) a r _ k n hG P hC' hm hn rfl re hf st n2 (hn ▸ nd) _ _ fun s' p₀ γ' m P' => ?_
  refine late_still truth kept quiet stores befores shorts hG P' _ (fun c' r' x' a' Q' e ha' ht' => ?_) F F' fun r s γ l P => h r s γ l p₀ P
  cases e
  rw [st, retagging, UpTag.fixed_retag (a := a.took r) d] at m
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rw [UpTag.bumped, List.getElem?_map, ha] at ha'
  obtain rfl := Option.some.inj ha'
  obtain rfl := Sum.inr.inj (Option.some.inj (ht.symm.trans ((UpTag.lifted_take ..).symm.trans ht')))
  intro f' k' hf' n' _ _ _ st'
  obtain ⟨rfl, -⟩ := PartySteps.send.inj (hf.symm.trans hf')
  obtain ⟨rfl, -⟩ := Step.tag.inj (st.symm.trans st')
  rw [(UpTag.lifted_seat _).2.1]
  exact not_not.1 (UpTag.bumped_still (a := a.took r) _ _)

theorem links_of (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept')
    (quiet : Says) (stores : Stores) (befores : Befores) (shorts : ShortLinks) (bumps : Bumps) (make : FirstMake) (batch : FirstBatch)
    (hand : FirstHand) (wins : Wins) : Links := by
  intro G g A hG
  refine val_le_live (UpLinked g) Void (fun _ _ d => if_pos d) (void_stays parts) (fun o z z' h => wins G g z z' o hG h) ?_ A _ _
    ⟨[], [], [], ⟨0, 0, [], []⟩, rfl, ⟨(kept G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩,
      ⟨⟨rfl, fun _ _ => rfl⟩, nofun, nofun, ⟨rfl, nofun⟩, nofun⟩, ⟨rfl, nofun⟩⟩, rfl, rfl⟩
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
end MoulinHelped.Adaptive
