import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsSane
-- A copy of `Glaze.Centred.Game.Proof.Sessions.ScoreFrame` at the constants of ML-DSA-87.
/-! # Sessions: a score keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c c' : Core U Z}

/-- A block moves to a new stage, while scores are sent and attempts change. -/
theorem Sane.moved (H : Sane U Z j g N k t s c) {i id h b st p} {sent : B32 × ℕ → Party Γ.ρ → Option Score}
    (hh : (t.2 i).pools id = some h) (hp : s.pools id = some p) (h1 : h.stage b ≠ .fresh) (h2 : h.stage b ≠ .used) (h3 : st ≠ .fresh)
    (ok : StageOk g k { s with sent := sent } c' id p b i st)
    (keep : ∀ id n l ch o, Sent s c id n l ch o → Sent { s with sent := sent } c' id n l ch o)
    (off : ∀ id' b' m l, ∀ q ∈ s.pools id', m < q.order.K → (id', b', l) ≠ (id, b, i) →
      sent (id', q.order.number b' m) l = s.sent (id', q.order.number b' m) l)
    (seen : ∀ id n l, sent (id, n) l ≠ none →
      ∃ p ∈ s.pools id, ∃ b m, (n = p.order.number b m ∧ m < p.order.K) ∧ s.view (id, b, l) ≠ none)
    (slots : ∀ id, ∀ p ∈ s.pools id, ∀ b n ω z, n < p.order.K → p.twists (p.order.number b n) = some ω →
      z ∈ slotAt s c id (p.order.number b n) → SlotOk j k t s id p b n ω z →
      ∃ z' ∈ slotAt s c' id (p.order.number b n), SlotOk j k t { s with sent := sent } id p b n ω z')
    (closed : ∀ a z, c.1.1 a = some z → ∃ z', c'.1.1 a = some z' ∧ z'.closed = z.closed) (dom : ∀ a, c'.1.1 a ≠ none → c.1.1 a ≠ none)
    (e1 : c'.1.2 = c.1.2) (e2 : c'.2 = c.2) : Sane U Z j g N k (restage t i id h b st) { s with sent := sent } c' :=
  { H with
    pools := fun id' p' hp' => let P := H.pools id' p' hp'
      { P with
        hidden := fun l hl => ⟨(P.hidden l hl).1, (P.hidden l hl).2.trans (restage_none hh l id').symm⟩
        slots := fun b' n ω hn e => by
          obtain ⟨z, hz, o⟩ := P.slots b' n ω hn e
          obtain ⟨z', hz', o'⟩ := slots id' p' hp' b' n ω z hn e hz o
          exact ⟨z', hz', { o' with released := fun r l hl => used_restage hh h2 (o'.released r l hl) }⟩
        provedHidden := fun n l ct ch o hl e => let ⟨a1, b', m, v, a2, a3, a4⟩ := P.provedHidden n l ct ch o hl e
          ⟨a1, b', m, v, a2, a3, keep _ _ _ _ _ a4⟩
        closed := fun b' e => by
          obtain ⟨v, sd, a1, a2, a3⟩ := P.closed b' e
          refine ⟨v, sd, a1, a2, fun n hn => ?_⟩
          obtain ⟨pads, a4, z, hz, f, a5, a6⟩ := a3 n hn
          obtain ⟨z', hz', a7⟩ := closed _ z hz
          exact ⟨pads, a4, z', hz', f, a7.trans a5, a6⟩ }
    ledgers := fun l id' h' e => by
      obtain ⟨h₀, e₀, a1, a2, a3, a4⟩ := restage_pools hh e
      obtain ⟨hl, p', hp', b1, b2, b3, b4⟩ := H.ledgers l id' h₀ e₀
      refine ⟨hl, p', hp', a1.trans b1, a2.trans b2, by rw [a3]; exact b3, fun b' => ?_⟩
      rw [a4, a3]
      split_ifs with e'
      · cases e'
        obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
        obtain rfl : h₀ = h := Option.some.inj (e₀.symm.trans hh)
        exact ⟨ok, fun _ => (b4 b).2 h1⟩
      · refine ⟨?_, (b4 b').2⟩
        have := (b4 b').1
        revert this
        cases h₀.stage b' with
        | fresh | committed | used => exact _root_.id
        | bound v ct => exact fun x => ⟨x.1, fun n hn => (off _ _ _ _ p' hp' hn e').trans (x.2 n hn)⟩
        | scored ct picks o =>
          refine fun x => ⟨x.1, fun n hn => ?_, x.2.2⟩
          have := x.2.1 n hn
          revert this
          cases picks n
          exacts [fun y => (off _ _ _ _ p' hp' hn e').trans y, keep _ _ _ _ _]
        | proved ct n ch os => exact fun x => ⟨x.1, keep _ _ _ _ _ x.2.1, x.2.2⟩
    approved := fun l run M e => H.approved l run M (by rwa [restage_approved] at e)
    places := fun a e => H.places a (dom a e)
    count := let ⟨F, a1, a2, a3⟩ := H.count
      ⟨F, a1, e1.trans a2, fun x hx => let ⟨p', hp', a4⟩ := a3 x hx; ⟨p', hp', fun l hl => used_restage hh h2 (a4 l hl)⟩⟩
    msgs := by
      obtain ⟨a1, F, a2, a3⟩ := H.msgs
      refine ⟨e2 ▸ a1, F, e2 ▸ a2, fun a ha => ?_⟩
      obtain ⟨z, hz, a4⟩ := a3 a ha
      obtain ⟨z', hz', a5⟩ := closed a z hz
      exact ⟨z', hz', a5 ▸ a4⟩
    made := fun id' b' l e => by
      refine ⟨?_, (H.made id' b' l e).2⟩
      rw [stageOf_restage hh]
      split_ifs
      exacts [⟨st, rfl, h3⟩, (H.made id' b' l e).1]
    sent := seen
    bare := fun ct n l e => let ⟨a1, id', b', m, ch, o, p', hp', a2, a3, a4⟩ := H.bare ct n l e
      ⟨a1, id', b', m, ch, o, p', hp', a2, a3, used_restage hh h2 a4⟩ }
/-- A bound block counts as scored at no attempt. -/
theorem Sane.begun (H : Sane U Z j g N k t s c) {i id h b v ct} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .bound v ct) :
    Sane U Z j g N k (restage t i id h b (.scored ct (fun _ => none) fun _ => 0)) s c := by
  obtain ⟨hi, p, hp, -, -, -, o⟩ := H.ledgers i id h hh
  have o := (o b).1
  rw [hs] at o
  refine H.moved (sent := s.sent) hh hp (by simp [hs]) (by simp [hs]) nofun ⟨⟨v, o.1⟩, o.2, fun n hn ct' ch x => ?_, fun _ e => absurd rfl e⟩
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ => rfl) H.sent (fun _ _ _ _ _ _ z _ _ hz h => ⟨z, hz, h⟩) (fun _ z h => ⟨z, h, rfl⟩) (fun _ h => h) rfl rfl
  by_contra e
  obtain ⟨-, _, _, _, -, -, e, -⟩ := (H.pools id p hp).provedHidden _ _ _ _ _ hi e
  rw [o.2 n hn] at e; cases e
/-- What is known of an attempt at which a party is about to score. -/
theorem Sane.ready (H : Sane U Z j g N k t s c) {i id h b ct picks o} {m : ℕ} (hh : (t.2 i).pools id = some h)
    (hs : h.stage b = .scored ct picks o) (hm : picks m = none) (hK : m < h.order.K) : i ∉ U.1 ∧ ∃ p ω z y, s.pools id = some p ∧
      (h.set = p.set ∧ h.order = p.order) ∧ i ∈ p.joined ∧
      b < p.order.blocks ∧ p.tag ≠ none ∧ s.view (id, b, i) ≠ none ∧ s.sent (id, p.order.number b m) i = none ∧ p.twists (p.order.number b m) = some ω ∧
      slotAt s c id (p.order.number b m) = some z ∧ SlotOk j k t s id p b m ω z ∧ z.drawn i = some y ∧ z.images i ≠ none ∧ z.scored i = none ∧
      z.scores i = none := by
  obtain ⟨hi, p, hp, a1, a0, a2, o⟩ := H.ledgers i id h hh
  obtain ⟨o, a3⟩ := o b
  rw [hs] at o a3
  rw [a0] at hK
  obtain ⟨⟨v, hv, -⟩, a4, -⟩ := o
  have a5 := a4 m hK
  rw [hm] at a5
  have P := H.pools id p hp
  obtain ⟨-, x, sd, a6, -⟩ := H.view id b i v hv
  obtain ⟨-, p', hp', a7⟩ := H.made id b i (by simp [a6])
  obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 (a7 m hK)
  obtain ⟨z, hz, O⟩ := P.slots b m ω hK hω
  have a8 : z.images i ≠ none := (O.opened i).2 (by simp [hv])
  obtain ⟨y, hy⟩ : ∃ y, z.drawn i = some y := Option.ne_none_iff_exists'.1 fun e => a8 (by rw [(O.drawn i).1, e]; rfl)
  have a9 : z.scored i = none := by_contra fun e => (O.scored i).1.1 e a5
  exact ⟨hi, p', ω, z, y, hp, ⟨a1, a0⟩, (P.hidden i hi).2.2 (by simp [hh]), (a3 nofun).2, a2 (a3 nofun).1 ▸ (a3 nofun).1, by simp [hv], a5, hω, hz,
    O, hy, a8, a9, by_contra fun e => (O.scored i).2.1.2 e a9⟩
/-- One score. -/
theorem Sane.score (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {i id h b ct picks o p ch x y E} {m : ℕ}
    {z z' : (Γ.test U Z).Slot} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored ct picks o) (hm : picks m = none)
    (hK : m < h.order.K) (hp : s.pools id = some p) (hz : slotAt s c id (p.order.number b m) = some z) (hE : p.shares (p.order.number b m) = some E)
    (same : z'.team = z.team ∧ z'.tossed = z.tossed ∧ z'.images = z.images ∧ z'.drawn = z.drawn ∧ z'.closed = z.closed ∧
      z'.released = z.released) (h1 : z'.scored = update z.scored i (some ch)) (h2 : z'.scores = update z.scores i (some y))
    (bit : ∀ w, z.drawn i = some w → y.2 = decide (¬ w.2.1.1.Proves (Γ.row p.order.row) w.2.1.2.1 ch w.2.1.2.2.1 y.1))
    (shown : ¬ z.Others i (z.scored · ≠ none) ∧ z'.shown = z.shown ∨ z.Others i (z.scored · ≠ none) ∧ ∃ v : ℤ, z'.shown = some v ∧
      x = v - ∑ l ∈ p.set ∩ U.1, E l - ∑ l ∈ p.set \ U.1, (s.sent (id, p.order.number b m) l).getD 0)
    (pick : lead U p.set j = i → ∃ f, z.closed = some (some ch, f)) :
    Sane U Z j g N k (restage t i id h b (.scored ct (update picks m (some ch)) (update o m x)))
      { s with sent := update s.sent (id, p.order.number b m) (update (s.sent (id, p.order.number b m)) i (some x)) }
      ((update c.1.1 (s.place id (p.order.number b m)) (some z'), c.1.2), c.2) := by
  obtain ⟨hi, p', ω, z₀, w, hp', a1, a2, a3, a4, a5, a6, a7, hz', O, a8, a9, a10, a11⟩ := H.ready hh hs hm hK
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  rw [a1.2] at hK
  obtain rfl : z₀ = z := Option.some.inj (hz'.symm.trans hz)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := same
  have P := H.pools id p hp
  have hiS : i ∈ p.set \ U.1 := mem_sdiff.2 ⟨P.size.2.2 a2, hi⟩
  set sent := update s.sent (id, p.order.number b m) (update (s.sent (id, p.order.number b m)) i (some x)) with hsent
  have atm : sent (id, p.order.number b m) = update (s.sent (id, p.order.number b m)) i (some x) := update_self ..
  have off : ∀ id' n l, (id', n, l) ≠ (id, p.order.number b m, i) → sent (id', n) l = s.sent (id', n) l := fun id' n l e => by
    by_cases e' : (id', n) = (id, p.order.number b m)
    · cases e'; rw [atm, update_of_ne fun e' => e (by rw [e'])]
    · rw [hsent, update_of_ne e']
  have keep : ∀ id' n l ch' o', Sent s c id' n l ch' o' → Sent { s with sent := sent }
      ((update c.1.1 (s.place id (p.order.number b m)) (some z'), c.1.2), c.2) id' n l ch' o' := by
    rintro id' n l ch' o' ⟨b1, u, hu, b2⟩
    refine ⟨(off _ _ _ fun e => by cases e; rw [a6] at b1; cases b1).trans b1, ?_⟩
    by_cases e : s.place id' n = s.place id (p.order.number b m)
    · obtain rfl : u = z₀ := Option.some.inj (hu.symm.trans ((congrArg c.1.1 e).trans hz))
      exact ⟨z', (congrArg _ e).trans update_on, by rw [h1, update_off fun e => by rw [e, a10] at b2; cases b2]; exact b2⟩
    · exact ⟨u, (update_off e).trans hu, b2⟩
  obtain ⟨-, p'', hp'', -, -, -, old⟩ := H.ledgers i id h hh
  obtain rfl : p = p'' := Option.some.inj (hp.symm.trans hp'')
  have old := (old b).1
  rw [hs] at old
  refine H.moved hh hp (by simp [hs]) (by simp [hs]) nofun ⟨old.1, fun n hn => ?_, old.2.2.1, fun n e => by_contra fun c => c (old.2.2.2 n
      (by rwa [update_of_ne fun e : n = m => c (e ▸ hK)] at e))⟩ keep
    (fun id' b' n l q hq hn e => off _ _ _ fun e' => e ?_) (fun id' n l e => ?_) (fun id' q hq b' n ω' u hn e hu O' => ?_) (fun a u hu => ?_)
    (fun a e => ?_) rfl rfl
  · by_cases e : n = m
    · subst e
      rw [update_self, update_self]
      exact ⟨(congrFun atm i).trans (update_self ..), z', update_on, by rw [h1]; exact update_on⟩
    · rw [update_of_ne e, update_of_ne e]
      have := old.2.1 n hn
      revert this
      cases picks n
      exacts [fun y => (off _ _ _ fun e' => e (number_right (by simpa using e'))).trans y, keep _ _ _ _ _]
  · simp only [Prod.mk.injEq] at e' ⊢
    obtain ⟨rfl, e1, e2⟩ := e'
    obtain rfl : q = p := Option.mem_unique hq hp
    exact ⟨rfl, (number_inj hn hK e1).1, e2⟩
  · by_cases e' : (id', n, l) = (id, p.order.number b m, i)
    · cases e'; exact ⟨p, hp, b, m, ⟨rfl, hK⟩, a5⟩
    · exact H.sent id' n l (off _ _ _ e' ▸ e)
  · by_cases e' : s.place id' (q.order.number b' n) = s.place id (p.order.number b m)
    · obtain ⟨rfl, e''⟩ := H.place_inj hT hq hp (((H.pools id' q hq).range _).1 (by simp [e])) ⟨a4, number_lt a3 hK⟩ e'
      obtain rfl : q = p := Option.some.inj (hq.symm.trans hp)
      obtain ⟨rfl, rfl⟩ := number_inj hn hK e''
      obtain rfl : u = z₀ := Option.some.inj (hu.symm.trans hz)
      have crew : ∀ P : Party Γ.ρ → Prop, u.Others i P ↔ ∀ l ∈ q.set \ U.1, l ≠ i → P l := fun P => by
        rw [← O'.team.1]; rfl
      refine ⟨z', update_on, s1 ▸ O'.team, s2 ▸ O'.tossed, s3 ▸ O'.opened, by rw [s3, s4]; exact O'.drawn, fun l => ?_,
        fun l ch' x' y' => ?_, ?_, s5 ▸ O'.closed, fun ch' => ?_, s6 ▸ O'.released⟩
      · rw [h1, h2, s3]
        by_cases e : l = i
        · subst e
          simp only [atm, update_self, hE]
          exact ⟨by simp, by simp, fun _ => ⟨a9, by simp⟩⟩
        · simp only [atm, update_of_ne e]; exact O'.scored l
      · rw [h1, h2, s4]
        by_cases e : l = i
        · subst e
          rw [update_self, update_self]
          rintro ⟨⟩ ⟨⟩; exact bit y'
        · rw [update_off e, update_off e]; exact O'.bit l ch' x' y'
      · have none : u.shown = none := by_contra fun e => O'.shown.1.1 e i hiS a10
        rcases shown with ⟨b1, b2⟩ | ⟨b1, v, b2, b3⟩
        · rw [b2, none]
          refine ⟨iff_of_false (fun e => e rfl) fun e => b1 ((crew _).2 fun l hl ne => ?_), nofun⟩
          have := e l hl
          rwa [h1, update_off ne] at this
        · rw [b2]
          refine ⟨iff_of_true nofun fun l hl => ?_, ?_⟩
          · rw [h1]
            by_cases e : l = i
            · subst e; rw [update_self]; nofun
            · rw [update_off e]; exact (crew _).1 b1 l hl e
          · rintro _ ⟨⟩ E' hE'
            obtain rfl : E' = E := Option.some.inj (hE'.symm.trans hE)
            have : ∑ l ∈ q.set \ U.1, (sent (id', q.order.number b' n) l).getD 0 = x + ∑ l ∈ q.set \ U.1, (s.sent (id', q.order.number b' n) l).getD 0 := by
              rw [← add_sum_erase _ _ hiS, ← add_sum_erase _ _ hiS, atm, update_self, a6, sum_congr rfl fun l hl => by
                rw [update_of_ne (ne_of_mem_erase hl)]]
              simp
            show _ = ∑ l ∈ q.set \ U.1, (sent (id', q.order.number b' n) l).getD 0 + _
            rw [this, b3]; ring
      · rw [h1, s5]
        by_cases e : lead U q.set j = i
        · rw [e, update_self]; rintro ⟨⟩; exact pick e
        · rw [update_off e]; exact O'.lead ch'
    · have : sent (id', q.order.number b' n) = s.sent (id', q.order.number b' n) := funext fun l => off _ _ _ fun e => e' (by
        simp only [Prod.mk.injEq] at e; rw [e.1, e.2.1])
      exact ⟨u, (update_off e').trans hu, { O' with
        scored := by simpa only [this] using O'.scored
        shown := by simpa only [this] using O'.shown }⟩
  · by_cases e : a = s.place id (p.order.number b m)
    · subst e
      obtain rfl : u = z₀ := Option.some.inj (hu.symm.trans hz)
      exact ⟨z', update_on, s5⟩
    · exact ⟨u, (update_off e).trans hu, rfl⟩
  · by_cases e' : a = s.place id (p.order.number b m)
    · subst e'; exact fun e => by rw [slotAt, e] at hz; cases hz
    · exact fun e'' => e ((update_off e').trans e'')

end Glaze.Game.Sess
