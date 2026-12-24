import RimeCapped.Witness.NearClaims
import RimeCapped.Witness.Steers
import RimeCapped.Witness.Twice
import RimeCapped.Witness.Apart
import RimeCapped.Witness.RowsSign
import RimeCapped.Witness.RowsLedger
/-! # The controls for any samplers and tests, and their runs at the rows -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Real Common Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall
variable {ρ : Row} {α : Type} {D : Draws ρ} {O : Ora D} {r : Rule} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {gid : Dig}

theorem not_accepts {C : Type} (coins : PMF C) {accept : ℝ → C → Bool} (h : ∀ θ v, accept θ v) {d} : ¬ Accepts d fun θ => accept θ <$> coins := fun k => by
  have e : accept (-1) <$> coins = PMF.pure true := by
    rw [show accept (-1) = Function.const _ true from funext (h _)]; exact PMF.map_const _ _
  have := (k (-1)).2.1
  simp only [e, PMF.pure_apply_self, ENNReal.toReal_one] at this
  exact absurd (this.trans (min_le_right _ _)) (not_le.2 (exp_lt_one_iff.2 (by norm_num)))
theorem outside : Outside := fun _ D _ _ S near => not_accepts D.coins S.tests.1 near.accept

/-! ## Commit and Open -/
theorem low_isSome (s : D.short = pure false) (f : O.Fits) (gid l sd) : (O.C (.low gid l sd)).2.isSome := padded_some (s ▸ f.1 (.low gid l sd))
theorem high_isSome (s : D.short' = pure false) (f : O.Fits) (gid l sd) : (O.C (.high gid l sd)).2.isSome := padded_some (s ▸ f.1 (.high gid l sd))
theorem Opens.commit (p : Opens D) (f : O.Fits) (l A gid tk) : O.commit l A gid tk ≠ none := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (isSome_every.2 fun j => p.nonce A (O.C (.draw tk 0 j)))
  obtain ⟨q, e'⟩ := Option.isSome_iff_exists.1 (low_isSome p.pads.1 f gid l (O.C (.seeds tk)).1)
  obtain ⟨q', e''⟩ := Option.isSome_iff_exists.1 (high_isSome p.pads.2 f gid l (O.C (.seeds tk)).2)
  simp [Ora.commit, e, e', e'']
theorem Opens.empty (p : Opens D) : Room (Books.empty : Books ρ) := ⟨(zero_add _).trans_le p.room.1, p.room.2⟩
theorem Opens.not_stuck {A s} (p : Opens D) (f : O.Fits) (k : Room s.books) : ¬ Stuck O i A gid s := by
  rintro (⟨tk, e⟩ | e | ⟨l, sd, e⟩ | ⟨l, sd, e⟩)
  exacts [p.commit f _ _ _ _ e, e k, by simpa [e] using low_isSome p.pads.1 f gid l sd, by simpa [e] using high_isSome p.pads.2 f gid l sd]

/-! ## The named set -/
theorem steered {e I hi lo v} (p : Opens D) (g : ρ.gain lo < ρ.gain hi) (sc : 6 * ρ.m * ρ.score hi + (1536 - 6 * ρ.m) * ρ.score lo ≤ ρ.S0)
    (f : O.Fits) (k : Ends O (without D i .lows) (steer D i gid e I hi lo) v) : ∃ u tk, v.state.sessions = [.refined u] ∧ ∀ j, ∃ y,
      D.nonce v.a.2 (O.C (.draw tk 0 j)) = some y ∧ u.kept j = (D.finer v.a.2 y I (O.C (.draw tk 1 j))).map fun z => ⟨e, I, y.1, y.2 + z⟩ := by
  obtain ⟨l, -, c⟩ := k.wire
  replace f := f.wire .lows
  have w (tk u j) : O.C (.draw tk u j) = (O.wire .lows).C (.draw tk u j) := rfl
  simp only [w]
  generalize O.wire .lows = O at c f
  obtain ⟨_, u1, c1, c2⟩ := Runs.bind (O := O) (r := .lows) c
  obtain ⟨_, c1', -⟩ := Runs.map c1
  obtain ⟨-, rfl⟩ := c1'.deal
  obtain ⟨_, u2, c3, c4⟩ := Runs.bind c2
  cases c3.name
  obtain ⟨_, ⟨s3, l3⟩, c5, c6⟩ := Runs.bind c4
  obtain ⟨rfl, rfl, -⟩ := c5.reads (.each fun _ => (Reads.ask _).map _)
  obtain ⟨_, u4, c7, c8⟩ := Runs.bind c6
  obtain ⟨_, c7', -⟩ := Runs.map c7
  obtain ⟨_, c8', -⟩ := Runs.map c8
  obtain ⟨-, fresh, tk, -, ⟨-, k, -⟩ | ⟨b, u, cm, -, -, e4⟩⟩ := c7'.begin rfl rfl
  · exact absurd (k.imp (fun k => ⟨_, k⟩) .inl) (p.not_stuck f p.empty)
  have lows : every (fun l => (O.C (.low gid l 0)).2) = some fun l => (O.C (.low gid l 0)).2.getD 0 := every_eq_some.2 <| funext fun l => by
    obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (low_isSome p.pads.1 f gid l 0); rw [e]; rfl
  obtain ⟨w, e5, e6⟩ := c8'.refine_lows (gid := gid) (by rw [e4]) (by rw [e4]; rfl) lows
  obtain ⟨-, -, rfl, -, -, -, y⟩ := commit_facts cm
  refine ⟨w, u.tk, e5, fun j => ⟨_, y j, ?_⟩⟩
  rw [e6, Ora.kept, Option.bind_some, places_steer (I := I) _ g sc fun p => ?_, Option.bind_some]
  · simp only [Ora.opened]
    cases D.finer v.a.2 (u.y j) I (O.C (.draw u.tk 1 j)) <;> rfl
  simp only [Ora.opened, low_pad, Pi.sub_apply, Finset.sum_apply]
  ring

/-! ## Sessions that answer -/
theorem of_test {p : Prop} [Decidable p] {u} (h : (if p then some () else none) = some u) : p := by
  by_contra n; rw [if_neg n] at h; cases h
theorem Trace.of_ready {s t msg e j v} (τ : Trace O r i a gid s) (hv : τ.ready x t msg e j = some v) : v.y.1 = (τ.u.y j).1 ∧ ρ.admits v.I v.c ∧
    (∃ w, v.input = O.mu (.of a t) msg ++ w1Encode w) ∧ v.c = sampleInBall (O.H (take 48 (O.H v.input))) := by
  simp only [Trace.ready, Ora.ready, Trace.revealed, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at hv
  obtain ⟨_, -, _, ⟨k, hk, rfl⟩, _, t, rfl⟩ := hv
  have ad := of_test t
  simp only [Trace.kept, Ora.kept, Option.bind_eq_some_iff, Option.some.injEq] at hk
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hk
  exact ⟨rfl, ad.1, ⟨_, rfl⟩, rfl⟩
theorem Runs.answered {s l u' h t msg e j z} (hr : r ≠ .lows) (g : s.gid = some gid) (key : s.key = some t) (len : s.sessions.length = h)
    (c : Runs O r i a x (Wit.lone D i r a t gid h msg e j).run (s, l) (some z) u') :
    ∃ fresh tk b u, ∃ v : Ready ρ, O.F (O.C (.token gid i fresh)) tk ∧ O.commit i a.2 gid tk = some (b, u) ∧
      z = (u.y j).1 + scale v.c (whole x).1 ∧ ρ.admits v.I v.c ∧ (∃ w, v.input = O.mu (.of a t) msg ++ w1Encode w) ∧
      v.c = sampleInBall (O.H (take 48 (O.H v.input))) ∧ v.input ∈ u'.1.flagged ∧ s.flagged ⊆ u'.1.flagged ∧ u'.1.gid = s.gid ∧ u'.1.key = s.key ∧
      u'.1.sessions.length = h + 1 ∧ u'.1.approved = msg :: s.approved ∧ s.books.next + j % ρ.ns ∈ (s.books.opened ρ.ns).slots ∧
      u'.1.books = ((s.books.opened ρ.ns).drawn ρ.K).answered (s.books.next + j % ρ.ns) v.I v.c := by
  rcases c.lone hr g key len with ⟨k, -⟩ | ⟨τ, k, -⟩
  · cases k
  rcases hv : τ.ready x t msg e j with _ | v
  · simp only [Trace.last, hv, Option.bind_none, State.took, Option.elim] at k; cases (Prod.mk.inj k).1
  by_cases may : (τ.signed x t msg e).books.MayAnswer (s.books.next + j % ρ.ns)
  swap
  · simp only [Trace.last, hv, Option.bind_some, if_neg may, State.took, Option.elim] at k; cases (Prod.mk.inj k).1
  simp only [Trace.last, hv, Option.bind_some, if_pos may, State.took, Option.elim] at k
  obtain ⟨e₁, k'⟩ := Prod.mk.inj k
  obtain ⟨y, ad, inp, ch⟩ := τ.of_ready hv
  refine ⟨τ.fresh, τ.tk, τ.reply, τ.u, v, τ.own, τ.commit, y ▸ Option.some.inj e₁, ad, inp, ch, ?_, ?_, ?_⟩ <;> rw [k']
  · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨_, (List.mem_ofFn ..).2 ⟨j, rfl⟩, by rw [hv]; rfl⟩)
  · exact List.subset_append_right _ _
  · exact ⟨rfl, rfl, by simp [Trace.signed, len], rfl, may.2, rfl⟩
/-- The run of two sessions, split at its moves. -/
theorem two_runs {msg msg' e j} {v : View ρ (List (Option (Vec 5 ℤ)))} (en : Ends O (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j) v) :
    let t := image v.a.2 (whole v.x)
    Asks (O.wire .fresh) v.a v.state ∧ ∃ o o' l s l₁, v.out = [o, o'] ∧
      Runs (O.wire .fresh) .fresh i v.a v.x (Wit.lone D i .fresh v.a t gid 0 msg e j).run (⟨some t, some gid, [], .empty, [], []⟩, l) o (s, l₁) ∧
      Runs (O.wire .fresh) .fresh i v.a v.x (Wit.lone D i .fresh v.a t gid 1 msg' e j).run (s, l₁) o' (v.state, v.log) := by
  obtain ⟨l, -, c⟩ := en.wire
  refine ⟨Runs.asks c ⟨nofun, nofun⟩, ?_⟩
  obtain ⟨_, w₁, c₁, c⟩ := Runs.bind c
  obtain ⟨rfl, rfl⟩ := c₁.deal
  obtain ⟨_, w₂, c₂, c⟩ := Runs.bind c
  obtain rfl := c₂.name
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, add_zero, Option.getD_some, zero_add] at c
  obtain ⟨o, ⟨s, l₁⟩, c₃, c⟩ := Runs.bind c
  obtain ⟨_, w₄, c₄, c⟩ := Runs.bind c
  obtain ⟨o', w₅, c₅, c₄⟩ := Runs.bind c₄
  obtain ⟨_, w₆, c₆, c₄⟩ := Runs.bind c₄
  obtain ⟨rfl, rfl⟩ := c₆.pure
  obtain ⟨rfl, rfl⟩ := c₄.pure
  obtain ⟨out, rfl⟩ := c.pure
  exact ⟨o, o', _, s, l₁, out, c₃, c₅⟩
theorem both_answered {msg msg' e j z z'} (f : O.Fits) {v : View ρ (List (Option (Vec 5 ℤ)))}
    (en : Ends O (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j) v) (out : v.out = [some z, some z']) :
    ∃ I I' c c', v.state.books.charged = [(I', c'), (I, c)] ∧ z - z' = scale (c - c') (whole v.x).1 ∧ (msg ≠ msg' →
      (∀ y ∈ O.dom, ∀ y' ∈ O.dom, y ≠ y' → take 48 (O.H y) ≠ take 48 (O.H y') ∧ sampleInBall (O.H y) ≠ sampleInBall (O.H y')) → c ≠ c') := by
  obtain ⟨asks, o, o', l, s, l₁, e₀, c₃, c₅⟩ := two_runs en
  have f := f.wire .fresh
  obtain ⟨rfl, e₁⟩ := List.cons.inj (out.symm.trans e₀)
  obtain ⟨rfl, -⟩ := List.cons.inj e₁
  obtain ⟨fr, tk, b, u, r, own, cm, rfl, -, ⟨w, inp⟩, ch, fl, -, g, key, len, ap, -, bk⟩ := c₃.answered (by decide) rfl rfl rfl
  simp only at g key len ap bk fl
  obtain ⟨fr', tk', b', u', r', own', cm', rfl, -, ⟨w', inp'⟩, ch', fl', sub, -, key', -, ap', -, bk'⟩ := c₅.answered (by decide) g key len
  simp only at key' ap' bk' fl' sub
  cases f.2 _ _ _ own (wire_token gid i fr fr' ▸ own')
  cases cm.symm.trans cm'
  refine ⟨r.I, r'.I, r.c, r'.c, by rw [bk', bk]; rfl, by rw [sub_scale, add_sub_add_left_eq_sub], fun ne free => ?_⟩
  obtain ⟨t, ht, m₁⟩ := asks.1 msg (by simp [ap', ap])
  obtain ⟨t', ht', m₂⟩ := asks.1 msg' (by simp [ap'])
  cases (key'.trans key).symm.trans ht
  cases (key'.trans key).symm.trans ht'
  have mu := (free _ m₁ _ m₂ fun e => ne (List.append_cancel_left e)).1
  have input : r.input ≠ r'.input := fun e => mu <| by
    have := congrArg (List.take 48) (List.append_inj_left (inp.symm.trans (e.trans inp')) (by simp only [Ora.mu, length_take64]))
    rwa [Ora.mu, Ora.mu, take_take, take_take] at this
  rw [ch, ch']
  exact (free _ (asks.2 _ (sub fl)).2 _ (asks.2 _ fl').2 (free _ (asks.2 _ (sub fl)).1 _ (asks.2 _ fl').1 input).1).2

/-! ## The two wins -/
theorem can_dealt {rest} {f : Unit → Lead D α} {u} (c : Can O.rel ((discard (call (Move.deal rest)) >>= f).serve (answer D i a x) start) u) :
    Can O.rel ((f ()).serve (answer D i a x) ⟨some (image a.2 (whole x) + rest), none, [], .empty, [], []⟩) u := by
  obtain ⟨w, d, c'⟩ := can_bind.1 (show Can O.rel (answer D i a x (.deal rest) start >>= fun w => (f ()).serve (answer D i a x) w.2) u from c)
  obtain rfl : w = (some (image a.2 (whole x)), ⟨some (image a.2 (whole x) + rest), none, [], .empty, [], []⟩) := by simpa [answer] using d
  exact c'
open Apart in
theorem approved_open (p : Opens D) (F : O.Fits) {y msg l u} (c : Can O.rel ((approved D i y gid msg (a, l)).serve (answer D i a x) start) u) :
    u.1 = O.blank a msg ∧ u.2.key = some (image a.2 (whole x) + -image a.2 (whole y)) ∧ u.2.approved = [msg] ∧ u.2.flagged = [] := by
  have c' := can_dealt c
  generalize image a.2 (whole x) + -image a.2 (whole y) = t at c' ⊢
  refine (?_ : Goes O i a x _ _ fun o s => o = O.blank a msg ∧ s.key = some t ∧ s.approved = [msg] ∧ s.flagged = []) u c'
  refine goes_bind (goes_is (v := ((), ⟨some t, some gid, [], .empty, [], []⟩)) ((Is.pure _).congr (by simp)) ?_)
  refine goes_bind (goes_bind (f := fun _ => pure ()) ?_)
  refine goes_obind (goes_obind (goes_call fun u c => ?_))
  obtain ⟨_, tk, -, rfl⟩ := can_answer_commit rfl c
  obtain ⟨⟨q, u⟩, e⟩ := Option.ne_none_iff_exists'.1 (p.commit F i a.2 gid tk)
  obtain ⟨e1, e2, -, -, e3, -⟩ := commit_facts e
  simp only [e, Option.map, Option.toList, List.nil_append]
  refine ⟨_, rfl, goes_obind (goes_reads (Reads.lift (.each fun _ => (Reads.ask _).bind ((Reads.ask _).bind (.pure _)))) ⟨_, rfl, ?_⟩)⟩
  refine goes_obind (goes_is (is_open O i a x (u := u) rfl rfl _ _) ?_)
  rw [if_pos ⟨by rw [update_self, e1, e2], p.empty⟩]
  refine ⟨_, rfl, goes_pure ⟨_, rfl, goes_obind (goes_is (is_answer_refine O i a x rfl rfl _ _) ?_)⟩⟩
  obtain ⟨lows, e4⟩ : ∃ lows, O.lows gid (update (fun l => ((O.C (.low gid l 0)).1, (O.C (.high gid l 0)).1)) i (q.1, q.2.1)) (update 0 i u.sd) = some lows :=
    Option.isSome_iff_exists.1 <| isSome_every.2 fun l => by
      rw [if_pos]; · exact low_isSome p.pads.1 F _ _ _
      by_cases h : l = i
      · subst h; rw [update_self, update_self, ← e3, e1]
      · rw [update_of_ne h, update_of_ne h]; rfl
  simp only [Ora.refine, e4, Option.bind, Option.map]
  refine ⟨_, rfl, goes_is (is_reveal O i a x rfl rfl _ _) ?_⟩
  rw [if_pos (by simp)]
  exact goes_pure (goes_reads (reads_blank a msg) ⟨rfl, rfl, rfl, rfl⟩)

theorem whenever : Whenever := fun ρ D i gid msg msg' e j => by
  refine ⟨⟨odds_zero fun O f v en c => ?_, fun ne hK => ?_⟩, fun p => ⟨fun I hi lo g sc => odds_zero fun O f v en c => ?_, fun x => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨z, z', o, n⟩ := of_eq_true (can_pure.1 c).symm
    obtain ⟨I, I', c, c', h⟩ := both_answered f en o
    exact n ⟨I, I', c, c', h.1, h.2.1⟩
  · rw [odds_eq]
    refine pr_rare (calls_watch hK gid msg msg' e j _) fun O f free k => ?_
    rcases can_watch.1 k with k | ⟨v, en, k⟩
    · simpa using k.2
    obtain ⟨z, z', I, I', c, o, ch⟩ := of_eq_true (can_pure.1 k).symm
    obtain ⟨_, _, _, _, h, -, n⟩ := both_answered f en o
    cases ch.symm.trans h
    exact n ne free rfl
  · obtain ⟨u, tk, s, k⟩ := steered p g sc f en
    refine of_eq_true (can_pure.1 c).symm ⟨u, s, fun j w m => ?_⟩
    obtain ⟨y, -, k⟩ := k j
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 (k.symm.trans m)
    rfl
  · rw [tied, odds_eq, Pr]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [watch, law_sample, bind_apply']
    refine le_mean _ fun a _ => ?_
    rw [law_sample, bind_apply', ← mean_ind]
    refine mean_mono _ fun o _ => ?_
    by_cases h : ∃ l, o = some (x, l)
    · obtain ⟨l, rfl⟩ := h
      refine (ind_le_one _).trans (ge_of_eq ((ENNReal.toReal_eq_one_iff _).1 (pr_one fun O F b c => ?_)))
      obtain ⟨⟨o, s, log⟩, c, c'⟩ := can_bind.1 c
      obtain ⟨e1, e2, -, e4⟩ := approved_open p F (unlog c)
      simp only [add_neg_cancel] at e1 e2 e4
      simp only [Verified, e1, e2, e4, Option.elim] at c'
      exact (can_blank c').2 (by simp)
    · rw [ind_neg h]; exact zero_le
  · rw [tied]
    refine odds_zero fun O F v k c => ?_
    obtain ⟨l, -, k⟩ := k.unlog
    obtain ⟨e1, e2, e3, -⟩ := approved_open p F k
    simp only at e1 e2 e3
    rw [Verified, e2, Option.elim] at c
    simpa [e1, e3, Ora.blank] using (of_eq_true ((is_forged O _ _ _).eq _ c).symm).2

/-! ## The path of zeros -/
theorem odds_pos' {h : Host D} {𝒜 : (Rho × Mat) × List ρ.Samples → Lead D α} {E : View ρ α → Prop} {C} (H f)
    (hC : ∀ c : Cell ρ, C c ∈ (c.law D).support) (a) {l}
    (m : some (x, l) ∈ (D.search 64).support) (k : ∀ o s log, Ends (.of H C f) h 𝒜 ⟨a, x, o, s, log⟩ → E ⟨a, x, o, s, log⟩) :
    0 < odds D h 𝒜 fun v => pure (E v) := by
  obtain ⟨⟨o, s, log⟩, c⟩ := can_exists (Ora.of_total H C f) ((𝒜 (a, l)).serve (logged (h a x)) (start, []))
  exact odds_pos hC (v := ⟨a, x, o, s, log⟩) ⟨l, m, c⟩ (eq_true (k o s log ⟨l, m, c⟩)).symm
/-- If each attempt of each trace is flagged, a session with room answers. -/
theorem Runs.lucky {s l u' h t msg e j o} (p : Opens D) (f : O.Fits) (hr : r ≠ .lows) (g : s.gid = some gid) (key : s.key = some t) (len : s.sessions.length = h)
    (ready : ∀ τ : Trace O r i a gid s, (τ.ready x t msg e j).isSome) (ns : 1 ≤ ρ.ns) (room : Room s.books) (res : s.books.res < ρ.Q)
    (c : Runs O r i a x (Wit.lone D i r a t gid h msg e j).run (s, l) o u') : ∃ z, o = some z := by
  rcases c.lone hr g key len with ⟨-, -, k⟩ | ⟨τ, k, -⟩
  · exact absurd k (p.not_stuck f room)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (ready τ)
  have may : (τ.signed x t msg e).books.MayAnswer (s.books.next + j % ρ.ns) :=
    ⟨res, mem_union_right _ (mem_Ico.2 ⟨le_self_add, Nat.add_lt_add_left (Nat.mod_lt _ ns) _⟩)⟩
  simp only [Trace.last, hv, Option.bind_some, if_pos may, State.took, Option.elim] at k
  exact ⟨_, (Prod.mk.inj k).1⟩
theorem sets_first {κ} (F : Fit ρ κ) {keys : ρ.Keys} (k : ∀ p, (keys p).val = p.modNat.val) (s : ρ.score 0 = 0) (e) :
    places (ρ := ρ) 0 0 keys e = some (first F.sizes.2.2.1) := by
  obtain ⟨I, e, k⟩ := places_first (ρ := ρ) F.sizes.2.2.1 (A := 0) (x := 0) (e := e) (b := 0) k (by simp [s]) fun p => by
    rw [moved, app_zero_mat, Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add,
      Nat.div_eq_of_lt (Nat.div_lt_self (dA_pos ((Dvd.intro _ rfl).trans F.sizes.2.2.2)) one_lt_two), Nat.cast_zero]
  have : I = first F.sizes.2.2.1 := Subtype.ext (Finset.ext fun p => (k p).trans (by simp only [first, mem_filter, mem_univ, true_and]))
  exact this ▸ e
theorem accepts_zero {n : ℕ} (h : n ≤ 2 ^ 16) : (1 / 2 ^ 57 : ℝ) ≤ min 1 (exp (-log (exp (n / 2 ^ 16)))) := by
  have : (n : ℝ) / 2 ^ 16 ≤ 1 := (div_le_one (by norm_num)).2 (by exact_mod_cast h)
  rw [log_exp, exp_neg]
  refine le_min (by norm_num) (le_trans (show (1 / 2 ^ 57 : ℝ) ≤ (exp 1)⁻¹ from ?_) (inv_anti₀ (exp_pos _) (exp_le_exp.2 this)))
  rw [one_div]; exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
theorem rows_two : ∀ r ∈ rows, (Books.empty : Books (r.row (widest r))).Holds (r.ns + r.ns) := fun r hr => by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨fun v => ?_, fun v => ?_⟩ <;>
    simp only [Books.empty, List.map_nil, List.sum_nil, zero_add, card_empty, Nat.cast_zero, Books.reserve1, Books.reserve2] <;>
    exact mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v)
theorem rows_values : ∀ r ∈ rows, (2 * r.K ≤ r.Qa ∧ 2 ≤ r.Q) ∧ r.edge (0 : ZMod r.L.toPNat').val < r.edge (1 : ZMod r.L.toPNat').val ∧
    min ((r.edge (0 : ZMod r.L.toPNat').val - r.d0) ^ 3) r.cap = 0 ∧ min ((r.edge (1 : ZMod r.L.toPNat').val - r.d0) ^ 3) r.cap = 0 := by decide +kernel
theorem played (p : Opens D) {l} (ms : some (0, l) ∈ (D.search 64).support) {v₀ v₁ v₂} (m₀ : v₀ ∈ D.coins.support) (m₁ : v₁ ∈ D.coins.support)
    (m₂ : v₂ ∈ D.coins.support) (h₀ : D.nonce 0 v₀ = some 0) (h₁ : ∀ I, D.finer 0 0 I v₁ = some 0) (h₂ : ∀ I c, D.accept (theta (ρ := ρ) I c (real 0) 0) v₂)
    {keys I₀ o} (sets : ∀ e, places (ρ := ρ) 0 0 keys e = some I₀) (ad : ρ.admits I₀ (sampleInBall o)) (pk : ∀ I c, ρ.admits I c → Peak ρ.P c)
    (led : ρ.Ledgered) (ns : 1 ≤ ρ.ns) (hK : 2 * ρ.K ≤ ρ.Qa) (hQ : 2 ≤ ρ.Q) (hH : (Books.empty : Books ρ).Holds (ρ.ns + ρ.ns))
    {hi lo} (gn : ρ.gain lo < ρ.gain hi) (sc : 6 * ρ.m * ρ.score hi + (1536 - 6 * ρ.m) * ρ.score lo ≤ ρ.S0) (i gid msg msg' e j) :
    (∀ I, 0 < odds D (without D i .lows) (steer D i gid e I hi lo) fun v => pure (∃ u, v.state.sessions = [.refined u] ∧ ∀ j, ∃ k ∈ u.kept j, k.I = I)) ∧
      (∀ k ∈ [Rule.tops, .seeds], 0 < odds D (without D i k) (sessions D i k gid [msg] e j) fun v => pure (v.state.flagged ≠ [])) ∧
      0 < odds D (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j) fun v => pure (∃ z z', v.out = [some z, some z']) := by
  let C : (c : Cell ρ) → c.Ans D := fun
    | .token .. | .view .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0) | .order .. => keys
    | .draw _ u _ => ![v₀, v₁, v₂] u
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  have hC c : C c ∈ (c.law D).support := by
    rcases c with _ | _ | _ | _ | _ | _ | ⟨_, u, _⟩
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    · rw [Cell.law, p.pads.1]; exact pd _
    · rw [Cell.law, p.pads.2]; exact pd _
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    fin_cases u; exacts [m₀, m₁, m₂]
  let O := Ora.of (fun _ => o) C 0
  have f : O.Fits := ⟨hC, fun _ _ _ e e' => e.trans e'.symm⟩
  have ready (k st t msg) (τ : Trace (O.wire k) k i (0, 0) gid st) : (τ.ready 0 t msg e j).isSome := by
    have y : τ.u.y j = 0 := Option.some.inj (((commit_facts τ.commit).2.2.2.2.2.2 j).symm.trans h₀)
    have lo : τ.lows = 0 := funext fun l => Option.some.inj (congrFun (every_eq_some.1 τ.low) l).symm
    have kept : τ.kept e j = some (steps I₀ 0 + τ.opened.fine j, ⟨e, I₀, 0, 0⟩) := by
      have st : places (ρ := ρ) 0 (Row.low (τ.opened.S j) - ∑ l, τ.lows l j) ((O.wire k).C (.order τ.opened.vw (seeds i τ.u.sd) j)) e = some I₀ := by
        rw [lo, show τ.opened.S j = 0 from rfl, low_zero]
        simp only [Pi.zero_apply, sum_const_zero, sub_zero]
        exact sets e
      have fi : D.finer 0 0 I₀ ((O.wire k).C (.draw τ.opened.tk 1 j)) = some 0 := h₁ _
      simp only [Trace.kept, Ora.kept, Option.bind_some, st, fi, show τ.opened.y j = 0 from y, Prod.fst_zero, Prod.snd_zero, add_zero]
    simp only [Trace.ready, Ora.ready, Trace.revealed, kept, Option.map_some, Option.bind_some]
    exact congrArg Option.isSome (test_bind ⟨ad, h₂ _ _⟩)
  refine ⟨fun I => odds_pos' (fun _ => o) 0 hC (0, 0) ms fun out st log en => ?_, fun k hk =>
    odds_pos' (fun _ => o) 0 hC (0, 0) ms fun out st log en => ?_,
    odds_pos' (fun _ => o) 0 hC (0, 0) ms fun out st log en => ?_⟩
  · obtain ⟨u, tk, e₁, k⟩ := steered p gn sc f en
    refine ⟨u, e₁, fun j => ?_⟩
    obtain ⟨y, e₂, e₃⟩ := k j
    cases e₂.symm.trans h₀
    exact ⟨_, e₃.trans (congrArg (Option.map _) (h₁ I)), rfl⟩
  · have ne : k ≠ .lows := by rintro rfl; simp at hk
    obtain ⟨_, -, c⟩ := en.wire
    obtain ⟨_, u1, c1, c2⟩ := Runs.bind (O := O.wire k) (r := k) c
    obtain ⟨rfl, rfl⟩ := c1.deal
    obtain ⟨_, u2, c3, c4⟩ := Runs.bind c2
    cases c3.name
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, Option.getD_some, pure_bind] at c4
    obtain ⟨z, u3, c5, c6⟩ := Runs.bind c4
    obtain ⟨-, rfl⟩ := Runs.pure c6
    obtain ⟨z, rfl⟩ := c5.lucky p (f.wire k) ne rfl (congrArg some (add_zero _)) rfl (ready k _ _ _) ns p.empty (show 0 < ρ.Q by omega)
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, fl, -⟩ := c5.answered ne rfl (congrArg some (add_zero _)) rfl
    exact List.ne_nil_of_mem fl
  · obtain ⟨-, z, z', _, s₁, l₁, e₀, c₃, c₅⟩ := two_runs en
    obtain ⟨z, rfl⟩ := c₃.lucky p (f.wire _) (by decide) rfl rfl rfl (ready _ _ _ _) ns p.empty (show 0 < ρ.Q by omega)
    obtain ⟨_, _, _, _, v, -, -, -, ad, -, -, -, -, g, key, len, -, slot, bk⟩ := c₃.answered (by decide) rfl rfl rfl
    simp only at g key len bk
    obtain ⟨z', rfl⟩ := c₅.lucky p (f.wire _) (by decide) g key len (ready _ _ _ _) ns
      (bk ▸ ⟨show 0 + ρ.K + ρ.K ≤ ρ.Qa by omega, ((hH.open led).drawn _).answer led slot _ (pk _ _ ad)⟩) (by rw [bk]; exact show 0 + 1 < ρ.Q by omega)
    exact ⟨_, _, e₀⟩
theorem rowsPlayed : RowsPlayed := fun r hr => by
  intro ρ
  have F : Fit ρ _ := Rows.rowsFit r hr _ (widest_sound r) (1 / 2 ^ 60) 0
  obtain ⟨⟨hK, hQ⟩, vals⟩ := rows_values r hr
  have led := rows_ledgered r hr
  have hH := rows_two r hr
  obtain ⟨D, total, near, pc, s, s', rate, h₀, h₁, v₂, m₂, h₂⟩ := samplers_total ρ (r.choice (1 / 2 ^ 60) 0) (by simp [Ints.choice]; positivity)
    (by simp [Ints.choice]) (by simp [Ints.choice]) (by simp [Ints.choice]) {0}
  have p : Opens D := ⟨total, ⟨s, s'⟩, show r.K ≤ r.Qa by omega, hH.fewer led le_self_add⟩
  have hm : r.m ≤ 256 := F.sizes.2.2.1
  have piece := zero_mem_piece hr _ (widest_sound r)
  obtain ⟨l, hl, x, hx⟩ := check_of_rate (rate 0 piece _ (fun _ => ⟨(first hm, flat), Option.mem_def.2 rfl, flat_ball⟩) (widest_check r _))
  have ms : some (0, [l]) ∈ (D.search 64).support := search_mem (pc ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨0, piece, rfl⟩) hl (widest_down r x l hx)
  refine ⟨vals, D, near, p, event_ne_zero_iff.2 ⟨_, ⟨_, rfl⟩, ms⟩, ?_⟩
  obtain ⟨v₀, m₀, h₀⟩ := h₀ 0 0 (mem_singleton_self _) (zero_nonce F 0)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) 0 (fun _ => some 0) (zero_finer F 0)
  obtain ⟨o, ho⟩ := sample_onto flat_ball
  refine played p ms m₀ m₁ m₂ h₀ h₁ (fun I c => h₂ _ ?_) (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num [ρ])⟩) (o := o)
    (sets_first F (fun _ => rfl) vals.2.1) (ho ▸ rowsAdmit r hr hm) (fun _ _ h => h.1.2) led F.sizes.1 hK hQ hH vals.1 ?_
  · rw [zero_theta]; exact accepts_zero (rows_plain r hr).2
  · rw [show ρ.score 1 = 0 from vals.2.2, show ρ.score 0 = 0 from vals.2.1]; simp
end RimeCapped.Wit
