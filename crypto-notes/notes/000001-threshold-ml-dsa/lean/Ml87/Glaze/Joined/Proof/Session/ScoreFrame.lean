import Ml87.Glaze.Joined.Proof.Session.StepsFrame
-- A copy of `Glaze.Joined.Proof.Session.ScoreFrame` at the constants of ML-DSA-87.
/-! # Sessions: a score keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c c' : Core U Z}

theorem slotAt_of {id b n hd zs} (hz : c.1.blocks (place id b) = some (hd, zs)) (hn : n < B.K) : slotAt c id B (B.number b n) = some (zs n) := by
  rw [slotAt_number hn]; exact Option.map_eq_some_iff.2 ⟨_, hz, rfl⟩
theorem blockAt_on {id b n hd zs x z l} : blockAt (U := U) (Z := Z) (acted c.1 (place id b) n hd zs x z, l) id b =
    some ({ hd with released := hd.released ∨ x.isRelease }, update zs n z) := update_on
theorem blockAt_off {id b id' b' n hd zs x z l} (e : place id' b' ≠ place id b) :
    blockAt (U := U) (Z := Z) (acted c.1 (place id b) n hd zs x z, l) id' b' = blockAt c id' b' := by
  simp only [blockAt, acted, update_off e]
theorem slotAt_at {id b n hd zs x z l} (hn : n < B.K) : slotAt (U := U) (Z := Z) (acted c.1 (place id b) n hd zs x z, l) id B (B.number b n) = some z := by
  rw [slotAt_number hn]; exact Option.map_eq_some_iff.2 ⟨_, blockAt_on, update_on⟩
/-- A call on one attempt leaves the others in place. -/
theorem slotAt_acted {id id' b m hd zs n u} (x z l) (hz : c.1.blocks (place id b) = some (hd, zs)) (hu : u ∈ slotAt c id' B n) :
    u ∈ slotAt (U := U) (Z := Z) (acted c.1 (place id b) m hd zs x z, l) id' B n ∨
      u = zs m ∧ z ∈ slotAt (U := U) (Z := Z) (acted c.1 (place id b) m hd zs x z, l) id' B n := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hu
  by_cases e : place id' (n / B.K) = place id b
  · obtain ⟨rfl, rfl⟩ := place_inj e
    obtain rfl : y = (hd, zs) := Option.some.inj (hy.symm.trans hz)
    by_cases e' : n % B.K = m
    · subst e'; exact .inr ⟨rfl, Option.map_eq_some_iff.2 ⟨_, blockAt_on, update_on⟩⟩
    · exact .inl (Option.map_eq_some_iff.2 ⟨_, blockAt_on, update_off e'⟩)
  · exact .inl (Option.map_eq_some_iff.2 ⟨y, (blockAt_off e).trans hy, rfl⟩)
theorem SlotOk.resent {id p b n ω sent} {z : (Γ.test U Z).Slot} (O : SlotOk k s id p b n ω z)
    (e : sent (id, p.order.number b n) = s.sent (id, p.order.number b n)) : SlotOk k { s with sent := sent } id p b n ω z :=
  { O with scored := by simpa only [e] using O.scored, shown := by simpa only [e] using O.shown }
/-- A block moves to a new stage, while scores are sent and attempts change. -/
theorem Sane.moved (H : Sane U Z j g N k t s c) {i id h b st p} {sent : Sid × ℕ → Party Γ.ρ → Option Score}
    (hh : (t.2 i).pools id = some h) (hp : s.pools id = some p) (h1 : h.stage b ≠ .fresh) (h2 : h.stage b ≠ .used) (h3 : st ≠ .fresh)
    (ok : StageOk g k { s with sent := sent } c' id p b i st)
    (keep : ∀ id B n l ch o, Sent s c id B n l ch o → Sent { s with sent := sent } c' id B n l ch o)
    (off : ∀ id' b' m l, ∀ q ∈ s.pools id', m < q.order.K → (id', b', l) ≠ (id, b, i) →
      sent (id', q.order.number b' m) l = s.sent (id', q.order.number b' m) l)
    (seen : ∀ id n l, sent (id, n) l ≠ none →
      ∃ p ∈ s.pools id, ∃ b m, (n = p.order.number b m ∧ m < p.order.K) ∧ s.view (id, b, l) ≠ none)
    (blocks : ∀ id, ∀ p ∈ s.pools id, ∀ b ω y, y ∈ blockAt c id b → BlockOk j k t s id p b ω y →
      ∃ y' ∈ blockAt c' id b, BlockOk j k t { s with sent := sent } id p b ω y')
    (closed : ∀ a y, c.1.blocks a = some y → ∃ y', c'.1.blocks a = some y' ∧ y'.1.team = y.1.team ∧ ∀ n, (y'.2 n).closed = (y.2 n).closed)
    (dom : ∀ a, c'.1.blocks a ≠ none → c.1.blocks a ≠ none) (e0 : c'.1.attempts = c.1.attempts) (e1 : c'.1.releases = c.1.releases)
    (e2 : c'.2 = c.2) : Sane U Z j g N k (restage t i id h b st) { s with sent := sent } c' :=
  { H with
    pools := fun id' p' hp' => let P := H.pools id' p' hp'
      { P with
        hidden := fun l hl => ⟨(P.hidden l hl).1, (P.hidden l hl).2.1.trans (restage_none hh l id').symm, (P.hidden l hl).2.2⟩
        blocks := fun b' ω e => by
          obtain ⟨z, hz, o⟩ := P.blocks b' ω e
          obtain ⟨z', hz', o'⟩ := blocks id' p' hp' b' ω z hz o
          exact ⟨z', hz', { o' with released := fun r l hl => used_restage hh h2 (o'.released r l hl) }⟩
        provedHidden := fun x hl e => let ⟨a1, b', m, v, a2, a3, a4, a5⟩ := P.provedHidden x hl e
          ⟨a1, b', m, v, a2, a3, keep _ _ _ _ _ _ a4, a5⟩
        closed := fun b' e => by
          obtain ⟨v, cms, root, sd, a1, a2, a3, a4⟩ := P.closed b' e
          refine ⟨v, cms, root, sd, a1, a2, a3, fun n hn sum hs => ?_⟩
          obtain ⟨pads, a4, z, hz, f, a5, a6⟩ := a4 n hn sum hs
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
          obtain ⟨y', hy', -, a7⟩ := closed _ y hy
          exact ⟨pads, a4, _, Option.map_eq_some_iff.2 ⟨y', hy', rfl⟩, f, (a7 _).trans a5, a6⟩ }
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
        | fresh | committed | used | proved => exact _root_.id
        | bound v => exact fun x => ⟨x.1, fun n hn => (off _ _ _ _ p' hp' hn e').trans (x.2 n hn)⟩
        | scored v kept o =>
          refine fun x => ⟨x.1, fun n hn => ?_, x.2.2⟩
          have := x.2.1 n hn
          revert this
          cases kept n
          exacts [fun y => (off _ _ _ _ p' hp' hn e').trans y, fun y => ⟨keep _ _ _ _ _ _ y.1, y.2⟩]
    approved := fun l run M e => H.approved l run M (by rwa [restage_approved] at e)
    places := let ⟨F, a1, a2, a3⟩ := H.places; ⟨F, e0.trans a1, a2, fun a e => a3 a (dom a e)⟩
    count := let ⟨F, a1, a2, a3⟩ := H.count
      ⟨F, a1, e1.trans a2, fun x hx => let ⟨p', hp', a4⟩ := a3 x hx; ⟨p', hp', fun l hl => used_restage hh h2 (a4 l hl)⟩⟩
    msgs := by
      obtain ⟨a1, F, a2, a3⟩ := H.msgs
      refine ⟨e2 ▸ a1, F, e2 ▸ a2, fun a ha => ?_⟩
      obtain ⟨z, hz, a4, a5⟩ := a3 a ha
      obtain ⟨z', hz', a6, a7⟩ := closed _ z hz
      exact ⟨z', hz', a6 ▸ a4, a7 _ ▸ a5⟩
    made := fun id' b' l e => by
      refine ⟨?_, (H.made id' b' l e).2⟩
      rw [stageOf_restage hh]
      split_ifs
      exacts [⟨st, rfl, h3⟩, (H.made id' b' l e).1]
    sent := seen
    bare := fun lab l e => let ⟨a1, id', b', m, ct, x, os, ls, p', hp', a2, a3, a4, a5⟩ := H.bare lab l e
      ⟨a1, id', b', m, ct, x, os, ls, p', hp', a2, a3, a4, used_restage hh h2 a5⟩ }
/-- A bound block counts as scored at no attempt. -/
theorem Sane.scoring (H : Sane U Z j g N k t s c) {i id h b v} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .bound v) :
    Sane U Z j g N k (restage t i id h b (.scored v (fun _ => none) fun _ => 0)) s c := by
  obtain ⟨hi, p, hp, -, -, -, o⟩ := H.ledgers i id h hh
  have o := (o b).1
  rw [hs] at o
  refine H.moved (sent := s.sent) hh hp (by simp [hs]) (by simp [hs]) nofun ⟨o.1, o.2, fun x e1 e2 => by_contra fun e => ?_⟩
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ => rfl) H.sent (fun _ _ _ _ _ z hz h => ⟨z, hz, h⟩) (fun _ z h => ⟨z, h, rfl, fun _ => rfl⟩)
    (fun _ h => h) rfl rfl rfl
  obtain ⟨-, b', m, _, ⟨e3, hm⟩, -, ⟨e, -⟩, -⟩ := (H.pools id p hp).provedHidden x (e1 ▸ hi) e
  rw [e3, p.order.number_div hm] at e2
  rw [e1, e3, e2, o.2 m hm] at e; cases e
/-- What is known of an attempt at which a party is about to score. -/
theorem Sane.ready (H : Sane U Z j g N k t s c) {i id h b v kept o} {m : ℕ} (hh : (t.2 i).pools id = some h)
    (hs : h.stage b = .scored v kept o) (hm : kept m = none) (hK : m < h.order.K) : i ∉ U.1 ∧ ∃ p ω hd zs y, s.pools id = some p ∧
      (h.set = p.set ∧ h.order = p.order) ∧ i ∈ p.joined ∧ b < p.order.blocks ∧ p.tossed ≠ none ∧ s.view (id, b, i) ≠ none ∧
      s.sent (id, p.order.number b m) i = none ∧ c.1.blocks (place id b) = some (hd, zs) ∧ BlockOk j k t s id p b ω (hd, zs) ∧
      (zs m).drawn i = some y ∧ (zs m).images i ≠ none ∧ (zs m).scored i = none ∧ (zs m).scores i = none := by
  obtain ⟨hi, p, hp, a1, a0, -, o⟩ := H.ledgers i id h hh
  have o := (o b).1
  rw [hs] at o
  rw [a0] at hK
  have hv : s.view (id, b, i) ≠ none := o.1.1.1.trans_ne nofun
  have a5 := o.2.1 m hK
  rw [hm] at a5
  obtain ⟨b1, -, b2, b3, b4⟩ := H.made_tag (H.view_made hv) hp
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 b4
  obtain ⟨⟨hd, zs⟩, hz, O⟩ := (H.pools id p hp).blocks b ω hω
  have Q := O.slots m hK
  have a8 : (zs m).images i ≠ none := (Q.opened i).2 hv
  obtain ⟨y, hy⟩ : ∃ y, (zs m).drawn i = some y := Option.ne_none_iff_exists'.1 fun e => a8 ((Q.drawn i).1.trans (congrArg _ e))
  have a9 : (zs m).scored i = none := by_contra fun e => (Q.scored i).1.1 e a5
  exact ⟨hi, p, ω, hd, zs, y, hp, ⟨a1, a0⟩, b2, b3, b1, hv, a5, hz, O, hy, a8, a9, by_contra fun e => (Q.scored i).2.1.2 e a9⟩
/-- One score. -/
theorem Sane.score (H : Sane U Z j g N k t s c) {i id h b v kept o p x y hd zs} {pk : Dig × Chal} {m : ℕ}
    {z' : (Γ.test U Z).Slot} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored v kept o) (hm : kept m = none)
    (hK : m < h.order.K) (hp : s.pools id = some p) (hz : c.1.blocks (place id b) = some (hd, zs)) (hE : p.shares (p.order.number b m) ≠ none)
    (ball : pk.2 = ballOf g pk.1) (same : z'.images = (zs m).images ∧ z'.drawn = (zs m).drawn ∧ z'.closed = (zs m).closed)
    (h1 : z'.scored = update (zs m).scored i (some pk.2)) (h2 : z'.scores = update (zs m).scores i (some y))
    (bit : ∀ w, (zs m).drawn i = some w → y.2 = decide (¬ w.2.1.1.Proves p.order.line w.2.1.2.1 pk.2 w.2.1.2.2.1 y.1))
    (shown : ¬ (Γ.test U Z).Others hd.team i ((zs m).scored · ≠ none) ∧ z'.shown = (zs m).shown ∨
      (Γ.test U Z).Others hd.team i ((zs m).scored · ≠ none) ∧ ∃ w : ℤ, z'.shown = some w ∧
      x = w - knownPart U p (p.order.number b m) - ∑ l ∈ p.set \ U.1, (s.sent (id, p.order.number b m) l).getD 0) :
    Sane U Z j g N k (restage t i id h b (.scored v (update kept m (some pk)) (update o m x)))
      { s with sent := update s.sent (id, p.order.number b m) (update (s.sent (id, p.order.number b m)) i (some x)) }
      (acted c.1 (place id b) m hd zs (.score i pk.2) z', c.2) := by
  obtain ⟨hi, p', ω, hd', zs', w, hp', a1, a2, a3, a4, a5, a6, hz', -, a8, a9, a10, a11⟩ := H.ready hh hs hm hK
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  rw [a1.2] at hK
  obtain ⟨rfl, rfl⟩ : hd = hd' ∧ zs = zs' := Prod.mk.inj (Option.some.inj (hz.symm.trans hz'))
  obtain ⟨s3, s4, s5⟩ := same
  have P := H.pools id p hp
  have hiS : i ∈ p.set \ U.1 := mem_sdiff.2 ⟨P.size.2.2 a2, hi⟩
  set sent := update s.sent (id, p.order.number b m) (update (s.sent (id, p.order.number b m)) i (some x)) with hsent
  have atm : sent (id, p.order.number b m) = update (s.sent (id, p.order.number b m)) i (some x) := update_self ..
  have off : ∀ id' n l, (id', n, l) ≠ (id, p.order.number b m, i) → sent (id', n) l = s.sent (id', n) l := fun id' n l e => by
    by_cases e' : (id', n) = (id, p.order.number b m)
    · cases e'; rw [atm, update_of_ne fun e' => e (by rw [e'])]
    · rw [hsent, update_of_ne e']
  have keep : ∀ id' B n l ch' o', Sent s c id' B n l ch' o' → Sent { s with sent := sent }
      (acted c.1 (place id b) m hd zs (.score i pk.2) z', c.2) id' B n l ch' o' := by
    rintro id' B n l ch' o' ⟨b1, u, hu, b2⟩
    refine ⟨(off _ _ _ fun e => by cases e; rw [a6] at b1; cases b1).trans b1, ?_⟩
    rcases slotAt_acted (m := m) (.score i pk.2) z' c.2 hz hu with e | ⟨rfl, e⟩
    · exact ⟨u, e, b2⟩
    · exact ⟨z', e, by rw [h1, update_off fun e => by rw [e, a10] at b2; cases b2]; exact b2⟩
  obtain ⟨-, p'', hp'', -, -, -, old⟩ := H.ledgers i id h hh
  obtain rfl : p = p'' := Option.some.inj (hp.symm.trans hp'')
  have old := (old b).1
  rw [hs] at old
  refine H.moved hh hp (by simp [hs]) (by simp [hs]) nofun ⟨old.1, fun n hn => ?_, old.2.2⟩ keep
    (fun id' b' n l q hq hn e => off _ _ _ fun e' => e ?_) (fun id' n l e => ?_) (fun id' q hq b' ω' u hu O' => ?_) (fun a u hu => ?_)
    (fun a e => ?_) rfl rfl rfl
  · by_cases e : n = m
    · subst e
      rw [update_self, update_self]
      exact ⟨⟨(congrFun atm i).trans (update_self ..), z', slotAt_at hn, by rw [h1]; exact update_on⟩, ball⟩
    · rw [update_of_ne e, update_of_ne e]
      have := old.2.1 n hn
      revert this
      cases kept n
      exacts [fun y => (off _ _ _ fun e' => e (p.order.number_inj hn hK (Prod.mk.inj (Prod.mk.inj e').2).1).2).trans y,
        fun y => ⟨keep _ _ _ _ _ _ y.1, y.2⟩]
  · simp only [Prod.mk.injEq] at e' ⊢
    obtain ⟨rfl, e1, e2⟩ := e'
    obtain rfl : q = p := Option.mem_unique hq hp
    exact ⟨rfl, (q.order.number_inj hn hK e1).1, e2⟩
  · by_cases e' : (id', n, l) = (id, p.order.number b m, i)
    · cases e'; exact ⟨p, hp, b, m, ⟨rfl, hK⟩, a5⟩
    · exact H.sent id' n l (off _ _ _ e' ▸ e)
  · by_cases e' : place id' b' = place id b
    swap
    · refine ⟨u, (blockAt_off e').trans hu, O'.team, O'.tossed, fun n hn => (O'.slots n hn).resent (update_of_ne (fun e => e' ?_) ..), O'.released⟩
      obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
      obtain rfl : q = p := Option.mem_unique hq hp
      rw [(q.order.number_inj hn hK e₂).1]
    obtain ⟨rfl, rfl⟩ := place_inj e'
    obtain rfl : q = p := Option.mem_unique hq hp
    obtain rfl : u = (hd, zs) := Option.some.inj (hu.symm.trans hz)
    have crew : ∀ P : Party Γ.ρ → Prop, (Γ.test U Z).Others hd.team i P ↔ ∀ l ∈ q.set \ U.1, l ≠ i → P l := fun P => by
      rw [← O'.team.1]; rfl
    refine ⟨_, blockAt_on, O'.team, O'.tossed, fun n hn => ?_, fun r => O'.released (r.resolve_right nofun)⟩
    by_cases e : n = m
    swap
    · dsimp only; rw [update_off e]
      exact (O'.slots n hn).resent (update_of_ne (fun c => e (q.order.number_inj hn hK (Prod.mk.inj c).2).2) ..)
    subst e
    dsimp only; rw [update_on]
    have O : SlotOk k s id' q b' n ω' (zs n) := O'.slots n hn
    refine ⟨s3 ▸ O.opened, by rw [s3, s4]; exact O.drawn, fun l => ?_, fun l ch' x' y' => ?_, ?_, s5 ▸ O.closed⟩
    · rw [h1, h2, s3]
      by_cases e : l = i
      · subst e
        simp only [atm, update_self]
        exact ⟨by simp, by simp, fun _ => ⟨a9, hE⟩⟩
      · simp only [atm, update_of_ne e]; exact O.scored l
    · rw [h1, h2, s4]
      by_cases e : l = i
      · subst e
        rw [update_self, update_self]
        rintro ⟨⟩ ⟨⟩; exact bit y'
      · rw [update_off e, update_off e]; exact O.bit l ch' x' y'
    · have none : (zs n).shown = none := by_contra fun e => O.shown.1.1 e i hiS a10
      rcases shown with ⟨b1, b2⟩ | ⟨b1, w, b2, b3⟩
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
        · rintro _ ⟨⟩
          have : ∑ l ∈ q.set \ U.1, (sent (id', q.order.number b' n) l).getD 0 = x + ∑ l ∈ q.set \ U.1, (s.sent (id', q.order.number b' n) l).getD 0 := by
            rw [← add_sum_erase _ _ hiS, ← add_sum_erase _ _ hiS, atm, update_self, a6, sum_congr rfl fun l hl => by
              rw [update_of_ne (ne_of_mem_erase hl)]]
            simp
          show _ = ∑ l ∈ q.set \ U.1, (sent (id', q.order.number b' n) l).getD 0 + _
          rw [this, b3]; ring
  · by_cases e : a = place id b
    · subst e
      obtain rfl : u = (hd, zs) := Option.some.inj (hu.symm.trans hz)
      refine ⟨_, update_on, rfl, fun n => ?_⟩
      by_cases e : n = m
      · subst e; dsimp only; rw [update_on]; exact s5
      · dsimp only; rw [update_off e]
    · exact ⟨u, (update_off e).trans hu, rfl, fun _ => rfl⟩
  · by_cases e' : a = place id b
    · rw [e', hz]; nofun
    · exact fun e'' => e ((update_off e').trans e'')

end Glaze.Game.Joined.Sess
