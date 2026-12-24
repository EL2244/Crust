import SeedEngine.Proof.Game.MidFollowName
/-! A preparer takes a view: on the main view, ahead of it, or off it. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem private_zero {Tb : Tb G} {P : G.Program} {rid : G.Dg} {v : G.View} (w : Leads X Tb P rid v) {p : G.Place}
    (hp : (P.target p).isSome) : P.replies v.seen p = 0 := by
  unfold Program.replies Program.reply
  generalize P.when (.prog p) = r
  induction w with
  | base => unfold Seen.step; split_ifs <;> rfl
  | @step v e m a o z _ _ _ _ _ _ ih =>
    by_cases hr : r ≤ v.len
    · have := Agree.append v.seen [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩ : G.Step)] r
        (by simpa [View.seen, View.len] using hr)
      simp only [View.seen, List.map_append, List.map_cons, List.map_nil] at this ih ⊢
      rw [this]; exact ih
    · simp only [View.seen, View.len, Seen.step, List.map_append, List.map_cons, List.map_nil] at *
      rw [if_neg (by omega), List.getElem?_append_right (by simp; omega)]
      rcases e : r - 1 - (List.map Prod.fst v.steps).length with _ | k
      · show P.keep _ m (.prog p) = 0
        unfold Program.keep
        rw [if_neg fun q => by rw [q.2.2.2 p rfl] at hp; cases hp]
      · rfl

theorem truth_privs (ok : G.Ok) (hP : B.req.prog.Shape X) (hJ : B.Joined) {p : G.Place} (hp : B.req.prog.Formed p) (W : G.Hand)
    (x x' : G.Priv) (e : G.Replies) : B.req.prog.truth W (B.privs x) e p = B.req.prog.truth W (B.privs x') e p := by
  have fit := (hP.places p).1
  unfold Program.Formed at hp
  cases hr : B.req.prog.role p with
  | input j a =>
    simp only [Program.Fitted, hr] at fit hp
    simp only [Program.truth, hr, privs_eq hJ (hP.preparers.1 fit.2) (fun c => hp (ok.within c)) x x']
  | _ => simp only [Program.truth, hr]

theorem opens_of_asks {P : G.Program} {p : G.Place} (hf : P.Formed p) (ha : P.Asks False p) : ∃ how, P.Opens p how :=
  ha.elim (fun a => ⟨_, a⟩) fun a => a.2.resolve_left (not_loose_of_formed hf)

theorem matched_of_not_asks {P : G.Program} {p : G.Place} (hf : P.Formed p) (ha : ¬ P.Asks False p) : P.Matched p := by
  unfold Program.Formed at hf
  unfold Program.Matched
  cases hr : P.role p with
  | opened S φ how => exact absurd (.inr ⟨not_false, .inr ⟨how, S, φ, hr⟩⟩) ha
  | _ => simp only [hr] at hf ⊢ <;> exact hf

theorem not_asks_of_matched {P : G.Program} {p : G.Place} (hf : P.Formed p) (hm : P.Matched p) (hc : ¬ P.Opens p .covered) :
    ¬ P.Asks False p := fun ha => by
  obtain ⟨how, S, φ, hr⟩ := opens_of_asks hf ha
  unfold Program.Matched at hm
  cases how <;> simp only [hr] at hm
  exact hc ⟨S, φ, hr⟩

/-- A live preparer takes the view `v`. -/
structure Taking (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G)
    (B : G.Record) (T : G.Track) (v : G.View) : Prop where
  hs : Inv X M m Γ none
  hh : Γ.hist i n = some h
  hl : m.1.runs i n = .live (copy h.L)
  hB : m.2.1.F.records h.rid = some B
  hT : m.1.tracks h.rid = some T
  hp : i ∈ h.P.preparers
  lt : h.v.len < h.P.last
  t : Took h v
  leads : Leads X m.2.2.tab h.P h.rid v

/-- The number of named rounds and the named values after the step. -/
def nameK (P : G.Program) (T : G.Track) (v : G.View) : ℕ := if T.stage < v.len ∧ v.len ≤ P.span then T.stage + 1 else T.stage
def nameE (P : G.Program) (T : G.Track) (v : G.View) : G.Replies :=
  if T.stage < v.len ∧ v.len ≤ P.span then
    fun p => if P.round p = T.stage + 1 ∧ P.target p = none then P.replies v.seen p else T.named p
  else T.named

/-- The places of the round that the record takes early. -/
abbrev newAt (P : G.Program) (T : G.Track) (v : G.View) (p : G.Place) : Prop :=
  P.round p = v.len ∧ P.Formed p ∧ T.record (.prog p) = none

namespace Taking
variable {v : G.View} {y : G.Entry} (c : Taking X M m Γ i n h B T v)
include c

theorem run : RunOk X m none i n h B T := c.hs.runAt c.hh c.hB c.hT
theorem name : NameOk X M m Γ h.rid B T := c.hs.nameAt c.hB c.hT
theorem prog : h.P = B.req.prog := by unfold Past.P; rw [c.run.record.2.1]
theorem sent : h.sent = h.v.len + 1 := by
  have st := c.run.state
  rw [c.hl] at st
  have s0 : h.sent ≠ 0 := by simpa using st.2.1
  simpa [s0] using c.run.count
theorem joined : B.Joined := c.run.joined (.inl (by rw [c.sent]; omega))
theorem not_first : B.first = none := c.hs.not_first c.hh c.hp (by have := c.lt; rw [c.sent]; omega) c.hB
theorem other {j n' h'} (hj : Γ.hist j n' = some h') (e : h'.rid = h.rid) : RunOk X m none j n' h' B T :=
  c.hs.runAt hj (e ▸ c.hB) (e ▸ c.hT)

theorem k_ge : min v.len B.req.prog.span ≤ nameK B.req.prog T v ∧ T.stage ≤ nameK B.req.prog T v := by
  have a := (c.run.main c.hp).1
  have b := c.t.len
  rw [c.prog] at a
  unfold nameK; split_ifs <;> omega

theorem k_stage : nameK B.req.prog T v ≤ B.req.prog.span ∧ (∀ p, nameK B.req.prog T v < B.req.prog.round p ∨
    B.req.prog.round p = 0 ∨ (B.req.prog.target p).isSome → nameE B.req.prog T v p = 0) ∧
    (nameK B.req.prog T v = B.stage ∨ nameK B.req.prog T v ≤ v.len) := by
  obtain ⟨a, b, d, e, -⟩ := c.name.stage
  unfold nameK nameE
  split_ifs with q
  · refine ⟨by omega, fun p hp => ?_, .inr (by omega)⟩
    dsimp only
    split_ifs with z
    · rcases hp with hp | hp | hp
      · omega
      · omega
      · rw [z.2] at hp; cases hp
    · rw [b]; exact e p (hp.imp_left (by omega))
  · exact ⟨by omega, fun p hp => by rw [b]; exact e p (a ▸ hp), .inl a⟩

/-- Before the doom, a recorded place lies at most one round past the main view. -/
theorem round_le (hd : ¬ T.doomed) {p : G.Place} {b} (hb : T.record (.prog p) = some b) :
    B.req.prog.round p ≤ T.main.len + 1 := by
  obtain ⟨-, ⟨j, n', h', a1, a2, a3, a4, a5, -⟩ | ⟨p', e, -, -, q⟩⟩ := c.name.recorded _ b hb
  · have w := c.other a1 a2
    have e : h'.P = B.req.prog := by unfold Past.P; rw [w.record.2.1]
    have := w.sent_le
    have := ((w.main a3).2 hd).2
    rw [e] at a4 a5
    rw [← when_prog a4]; omega
  · cases e; omega

/-- The run is ahead of the main view exactly if it held the whole main view. -/
theorem ahead_iff : (¬ T.doomed ∧ T.main = v.upto (v.len - 1) ∧ v.len = T.main.len + 1) ↔ ¬ T.doomed ∧ T.main = h.v := by
  have e : v.upto (v.len - 1) = h.v := by rw [c.t.len]; exact c.t.pre
  rw [e]
  exact ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, by rw [a.2, c.t.len]⟩⟩

theorem calm_ahead (hd : ¬ T.doomed) (hm : T.main = h.v) : nameK B.req.prog T v = min v.len B.req.prog.span ∧
    ∀ p, B.req.prog.round p ≤ nameK B.req.prog T v → nameE B.req.prog T v p = B.req.prog.replies v.seen p := by
  obtain ⟨a, b, -⟩ := c.name.calm hd
  obtain ⟨s1, s2, -, s3, -⟩ := c.name.stage
  have l := c.t.len
  rw [hm] at a b
  have old : ∀ p, B.req.prog.round p ≤ B.stage → T.named p = B.req.prog.replies v.seen p := fun p hp => by
    rw [s2, b p hp, c.t.agree.replies_at (by omega)]
  unfold nameK nameE
  split_ifs with q
  · refine ⟨by omega, fun p hp => ?_⟩
    dsimp only
    split_ifs with z
    · rfl
    · rcases Nat.lt_or_ge B.stage (B.req.prog.round p) with u | u
      · have tg : (B.req.prog.target p).isSome := by
          by_contra g
          exact z ⟨by omega, Option.not_isSome_iff_eq_none.1 g⟩
        rw [s2, s3 p (.inl u), private_zero (c.prog ▸ c.leads) tg]
      · exact old p u
  · exact ⟨by omega, fun p hp => old p (by omega)⟩

theorem others_ahead (hd : ¬ T.doomed) (hm : T.main = h.v) {j n' h'} (hj : Γ.hist j n' = some h') (e : h'.rid = h.rid)
    (hp : j ∈ h'.P.preparers) : min h'.v.len h'.P.span ≤ nameK B.req.prog T v ∧ h'.v = v.upto h'.v.len ∧ h'.v.len ≤ v.len := by
  obtain ⟨a, b⟩ := (c.other hj e).main hp
  obtain ⟨b1, b2⟩ := b hd
  rw [hm] at b1 b2
  exact ⟨a.trans c.k_ge.2, by rw [c.t.upto b2]; exact b1, by rw [c.t.len]; omega⟩

theorem matched_ahead (hd : ¬ T.doomed) (hm : T.main = h.v) {p b} (hp : B.req.prog.Matched p) (hb : T.record (.prog p) = some b) :
    ∃ u z, m.2.1.log h.rid (.prog p) = some (u, z, b) ∧ B.req.prog.before (B.req.prog.round p) (B.req.prog.replies u) =
      B.req.prog.before (B.req.prog.round p) (B.req.prog.replies v.seen) := by
  obtain ⟨u, z, a, q⟩ := c.name.matched (c.name.no_spoil hd) p b hp hb
  have := c.round_le hd hb
  rw [hm] at q this
  exact ⟨u, z, a, (q (.inl hd)).trans (c.t.agree.before this).symm⟩

/-- The run is not ahead of the main view. -/
theorem behind (hn : ¬ (¬ T.doomed ∧ T.main = h.v)) :
    Followed m Γ (Γ.set i n (h.took v y)) i n h.rid B T v T.main (T.doomed ∨ v ≠ T.main.upto v.len) T.record (m.2.1.log h.rid)
      (nameE B.req.prog T v) (nameK B.req.prog T v) := by
  have w := c.name
  have l := c.t.len
  have le : ¬ T.doomed → v.len ≤ T.main.len := fun hd => by
    obtain ⟨b1, b2⟩ := (c.run.main c.hp).2 hd
    by_contra q
    exact hn ⟨hd, by rw [b1, upto_ge (by omega)]⟩
  refine ⟨fun _ _ a => a, fun _ _ a => a, .inl, ⟨c.k_ge.1, fun a => ?_⟩, fun j n' h' a1 a2 a3 => ?_, c.k_stage, .inl rfl,
    fun a => ?_, fun a => ?_, w.recorded, w.truths, fun ns hS p b p' q nl f lt => ?_, w.logged, fun a p b q1 q2 => ?_⟩
  · rw [not_or, not_not] at a
    exact ⟨a.2, le a.1⟩
  · obtain ⟨b1, b2⟩ := (c.other a1 a2).main a3
    exact ⟨b1.trans c.k_ge.2, fun a => b2 fun q => a (.inl q)⟩
  · have hd : ¬ T.doomed := fun q => a (.inl q)
    obtain ⟨c1, c2, c3⟩ := w.calm hd
    obtain ⟨s1, s2, -⟩ := w.stage
    have := le hd
    unfold nameK nameE
    rw [if_neg (by omega), if_neg (by omega), s1, s2]
    exact ⟨c1, c2, c3⟩
  · by_cases hd : T.doomed
    · refine (w.doom hd).imp_left fun ⟨j, n', h', r, q1, q2, q3, q4, q5, q6⟩ => ?_
      obtain ⟨h'', r1, r2, r3, -, r5, r6⟩ := took_forward (y := y) c.hh c.t q1
      exact ⟨j, n', h'', r, r1, r2.trans q2, by rw [Past.P, r3]; exact q3, q4.trans r5, q5, by rw [r6 _ q4]; exact q6⟩
    · exact .inl ⟨i, n, _, v.len, set_self .., c.t.rid, c.hp, le_rfl, le hd, by
        show v.upto v.len ≠ _
        rw [upto_len]; exact a.resolve_left hd⟩
  · have sp := w.spoil
    rw [ns] at sp
    have hd : ¬ T.doomed := fun z => hS (sp.2.2 z)
    exact (w.calm hd).2.2.2 hS p' f (by have := c.round_le hd q; omega)
  · obtain ⟨u, z, r1, r2⟩ := w.matched a p b q1 q2
    exact ⟨u, z, r1, fun q => r2 (q.imp_left fun q hd => q (.inl hd))⟩

/-- The run of a sealed program extends the main view. -/
theorem sealed (hd : ¬ T.doomed) (hm : T.main = h.v) (hS : B.req.prog.Sealed) :
    Followed m Γ (Γ.set i n (h.took v y)) i n h.rid B T v v T.doomed T.record (m.2.1.log h.rid)
      (nameE B.req.prog T v) (nameK B.req.prog T v) := by
  have w := c.name
  refine ⟨fun _ _ a => a, fun _ _ a => a, id, ⟨c.k_ge.1, fun _ => ⟨(upto_len v).symm, le_rfl⟩⟩, fun j n' h' a1 a2 a3 => ?_,
    c.k_stage, .inr rfl, fun _ => ⟨(c.calm_ahead hd hm).1, (c.calm_ahead hd hm).2, (w.calm hd).2.2.1, fun a => absurd hS a⟩,
    fun a => absurd a hd, fun z b q => (w.recorded z b q).imp_right (Or.imp_right fun ⟨_, _, a, _⟩ => absurd hS a),
    fun _ a => absurd hS a, fun _ a => absurd hS a, w.logged, fun _ p b q1 q2 => ?_⟩
  · obtain ⟨b1, b2⟩ := c.others_ahead hd hm a1 a2 a3
    exact ⟨b1, fun _ => b2⟩
  · obtain ⟨u, z, r1, r2⟩ := c.matched_ahead hd hm q1 q2
    exact ⟨u, z, r1, fun _ => r2⟩

/-- The run of a program that is not sealed extends the main view, and the record is filled. -/
theorem filled (hX : X.Ok M) (hd : ¬ T.doomed) (hm : T.main = h.v) (hS : ¬ B.req.prog.Sealed) {rc lg}
    (r1 : ∀ p, newAt B.req.prog T v p → ∀ x, rc (.prog p) =
      some (B.req.prog.truth (m.2.1.world h.rid B).toHand (B.privs x) (B.req.prog.replies v.seen) p))
    (r2 : ∀ z, (∀ p, z = .prog p → ¬ newAt B.req.prog T v p) → rc z = T.record z)
    (l1 : ∀ p b, newAt B.req.prog T v p → ¬ B.req.prog.Asks False p → rc (.prog p) = some b →
      lg (.prog p) = some (h.v.seen, 0, b))
    (l2 : ∀ z, (∀ p, z = .prog p → newAt B.req.prog T v p → B.req.prog.Asks False p) → lg z = m.2.1.log h.rid z) :
    Followed m Γ (Γ.set i n (h.took v y)) i n h.rid B T v v
      (∃ p, B.req.prog.round p = v.len ∧ B.req.prog.Formed p ∧ rc (.prog p) ≠ some (B.req.prog.replies v.seen p)) rc lg
      (nameE B.req.prog T v) (nameK B.req.prog T v) := by
  have w := c.name
  have good := c.hs.good hX c.hB
  have l := c.t.len
  have ns := w.no_spoil hd
  obtain ⟨x₀, -⟩ : ∃ x : G.Priv, True := let ⟨_, x, _⟩ := w.one; ⟨x, trivial⟩
  have keep : ∀ z b, T.record z = some b → rc z = some b := fun z b q => by
    rw [r2 z fun p e a => (by subst e; rw [a.2.2] at q; cases q), q]
  have split : ∀ z, (∃ p, z = .prog p ∧ newAt B.req.prog T v p) ∨ rc z = T.record z := fun z => by
    by_cases q : ∃ p, z = .prog p ∧ newAt B.req.prog T v p
    exacts [.inl q, .inr (r2 z fun p e a => q ⟨p, e, a⟩)]
  have lsplit : ∀ z, (∃ p, z = .prog p ∧ newAt B.req.prog T v p ∧ ¬ B.req.prog.Asks False p) ∨ lg z = m.2.1.log h.rid z :=
    fun z => by
      by_cases q : ∃ p, z = .prog p ∧ newAt B.req.prog T v p ∧ ¬ B.req.prog.Asks False p
      exacts [.inl q, .inr (l2 z fun p e a => by_contra fun b => q ⟨p, e, a, b⟩)]
  have truths : ∀ p b x, rc (.prog p) = some b → ¬ B.req.prog.Loose p → B.req.prog.round p ≤ v.len + 1 ∧
      b = B.req.prog.truth (m.2.1.world h.rid B).toHand (B.privs x) (B.req.prog.replies v.seen) p := fun p b x q nl => by
    rcases split (.prog p) with ⟨p', e, a⟩ | e
    · cases e
      exact ⟨by have := a.1; omega, Option.some.inj (q.symm.trans (r1 p a x))⟩
    · obtain ⟨a1, a2⟩ := w.truths ns hS p b x (e ▸ q) nl
      rw [hm] at a1 a2
      exact ⟨by omega, a2.trans (c.t.agree.truth a1 _ _).symm⟩
  have some' : ∀ p, B.req.prog.round p = v.len → B.req.prog.Formed p → ∃ b, rc (.prog p) = some b := fun p a f => by
    cases q : T.record (.prog p) with
    | none => exact ⟨_, r1 p ⟨a, f, q⟩ x₀⟩
    | some b => exact ⟨b, keep _ _ q⟩
  refine ⟨keep, fun z b q => ?_, fun a => absurd a hd, ⟨c.k_ge.1, fun _ => ⟨(upto_len v).symm, le_rfl⟩⟩,
    fun j n' h' a1 a2 a3 => ?_, c.k_stage, .inr rfl,
    fun a => ⟨(c.calm_ahead hd hm).1, (c.calm_ahead hd hm).2, fun p q1 q2 => ?_, fun _ p f le => ?_⟩, fun ⟨p, a, f, q⟩ => ?_,
    fun z b q => ?_, fun _ _ => truths, fun _ _ p b p' q nl f lt => ?_, fun z b q => ?_, fun _ p b q1 q2 => ?_⟩
  · rcases lsplit z with ⟨p, rfl, a, -⟩ | e
    · have := (w.logged _ b q).2
      rw [a.2.2] at this; cases this
    · rw [e, q]
  · obtain ⟨b1, b2⟩ := c.others_ahead hd hm a1 a2 a3
    exact ⟨b1, fun _ => b2⟩
  · rcases lsplit (.prog p) with ⟨p', e, a, -⟩ | e
    · cases e
      exact (q2.elim (not_loose_of_formed a.2.1) fun z => hS (good.unread.2 p z)).elim
    · exact (w.calm hd).2.2.1 p (e ▸ q1) q2
  · rcases Nat.lt_or_ge h.v.len (B.req.prog.round p) with u | u
    · by_contra q
      exact a ⟨p, by omega, f, q⟩
    · have := (w.calm hd).2.2.2 hS p f (by rw [hm]; exact u)
      rw [hm] at this
      rw [keep _ _ this, c.t.agree.replies_at u]
  · refine .inr ⟨p, f, a.le, fun x e => ?_⟩
    obtain ⟨b, r⟩ := some' p a f
    exact q (by rw [r, (truths p b x r (not_loose_of_formed f)).2, ← e])
  · rcases split z with ⟨p, rfl, a⟩ | e
    · exact ⟨(Errors.formed_recorded good.shape a.2.1).1, .inr ⟨p, rfl, hS, a.2.1, a.1.le⟩⟩
    · refine (w.recorded z b (e ▸ q)).imp_right (Or.imp_right fun ⟨p, a1, a2, a3, a4⟩ => ⟨p, a1, a2, a3, ?_⟩)
      rw [hm] at a4; omega
  · have u : B.req.prog.round p' ≤ h.v.len := by
      rcases split (.prog p) with ⟨p'', e, a⟩ | e
      · cases e
        have := a.1; omega
      · have := c.round_le hd (e ▸ q)
        rw [hm] at this; omega
    have := (w.calm hd).2.2.2 hS p' f (by rw [hm]; exact u)
    rw [hm] at this
    rw [keep _ _ this, c.t.agree.replies_at u]
  · rcases lsplit z with ⟨p, rfl, a, na⟩ | e
    · exact ⟨matched_of_not_asks a.2.1 na, by rw [r1 p a x₀]; rfl⟩
    · obtain ⟨a1, a2⟩ := w.logged z b (e ▸ q)
      obtain ⟨b', a3⟩ := Option.isSome_iff_exists.1 a2
      exact ⟨a1, by rw [keep _ _ a3]; rfl⟩
  · rcases split (.prog p) with ⟨p', e, a⟩ | e
    · cases e
      refine ⟨_, _, l1 p b a (not_asks_of_matched a.2.1 q1 fun z => hS (good.unread.2 p z)) q2, fun _ => ?_⟩
      exact (c.t.agree.before (by have := a.1; omega)).symm
    · obtain ⟨u, z, s1, s2⟩ := c.matched_ahead hd hm q1 (e ▸ q2)
      refine ⟨u, z, ?_, fun _ => s2⟩
      rw [l2 _ fun p' e' a => (by cases e'; rw [e, a.2.2] at q2; cases q2), s1]
end Taking

end SeedEngine.Proof.Game
