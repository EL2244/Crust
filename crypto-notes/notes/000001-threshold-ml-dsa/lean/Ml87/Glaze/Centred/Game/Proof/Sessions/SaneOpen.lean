import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsSane
-- A copy of `Glaze.Centred.Game.Proof.Sessions.SaneOpen` at the constants of ML-DSA-87.
/-! # Sessions: the state after a hidden party has opened its seed -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z}

theorem closing_some {T : Table Γ} {view closed id b S i cm x} (h : closing U j T view closed id b S i cm = some x) :
    view (id, b, lead U S j) = some x.1 ∧ (id, b) ∉ closed ∧ x.1.cms i = cm ∧
      ∀ l ∈ S.erase i, T (.padCommit id l b (x.2 l)) = some (x.1.cms l) := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with e
  obtain ⟨sd, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold Sim.seeds at hs
  split_ifs at hs with e'
  cases hs
  exact ⟨hv, e.1, e.2, e'.choose_spec⟩
theorem closing_isSome {T : Table Γ} {view closed id b S i v} (hv : view (id, b, lead U S j) = some v) (hc : (id, b) ∉ closed)
    (h : ∀ l ∈ S.erase i, ∃ sd, T (.padCommit id l b sd) = some (v.cms l)) : (closing U j T view closed id b S i (v.cms i)).isSome := by
  choose! sd h using h
  have : ∃ sd : Party Γ.ρ → B32, ∀ l ∈ S.erase i, T (.padCommit id l b (sd l)) = some (v.cms l) := ⟨sd, h⟩
  simp only [closing, hv, Option.bind_some, hc, not_false_eq_true, and_self, if_true, Sim.seeds, dif_pos this, Option.map_some,
    Option.isSome_some]
theorem opened_off {T : Test} (A) (z : T.Slot) {i l} (w y) (e : l ≠ i) :
    (z.opened A i w y).images l = z.images l ∧ (z.opened A i w y).drawn l = z.drawn l := ⟨update_off e, update_off e⟩
theorem StageOk.mono {s' : Sim Γ} {c' : Core U Z} {id p b i st} (h : StageOk g k s c id p b i st)
    (hm : s'.made (id, b, i) = s.made (id, b, i)) (hv : s'.view (id, b, i) = s.view (id, b, i))
    (ht : ∀ z x, s.table z = some x → s'.table z = some x) (hs : s'.sent = s.sent)
    (hS : ∀ n ch o, Sent s c id n i ch o → Sent s' c' id n i ch o) : StageOk g k s' c' id p b i st := by
  have hb (v ct) (h : Bound g k s id p b i v ct) : Bound g k s' id p b i v ct := ⟨hv.trans h.1, ht _ _ h.2⟩
  cases st with
  | fresh => exact hm.trans h
  | committed cm => exact ⟨hm ▸ h.1, hv.trans h.2⟩
  | bound v ct => exact ⟨hb _ _ h.1, hs ▸ h.2⟩
  | scored ct picks o =>
    refine ⟨h.1.imp fun _ => hb _ _, fun n hn => ?_, h.2.2⟩
    have := h.2.1 n hn
    cases e : picks n <;> rw [e] at this
    exacts [hs ▸ this, hS _ _ _ this]
  | proved ct n ch os => exact ⟨h.1.imp fun _ => hb _ _, hS _ _ _ h.2.1, h.2.2⟩
  | used => exact fun e => h (hv.symm.trans e)

variable (g k t s c) in
/-- The table `T` and the core `c'` after the attempts `D` of a block were opened. -/
structure Opening (i : Party Γ.ρ) (id : B32) (b : ℕ) (p : Pool Γ) (sd : B32) (last : Option (View Γ × (Party Γ.ρ → B32)))
    (D : Set (Fin p.order.K)) (T : Table Γ) (c' : Core U Z) : Prop where
  grows : ∀ z x, s.table z = some x → T z = some x
  other : ∀ z, (∀ id l b sd n, z ≠ .cellPad id l b sd n) → T z = s.table z
  count : c'.1.2 = c.1.2
  rest : ∀ a, (∀ n ∈ D, a ≠ s.place id (p.order.number b n)) → c'.1.1 a = c.1.1 a
  done : ∀ n ∈ D, ∃ ω ∈ p.twists (p.order.number b n), ∃ z ∈ slotAt s c id (p.order.number b n), ∃ y cl,
    slotAt s c' id (p.order.number b n) = some { z.opened k.1.2 i (ω i) y with closed := cl } ∧ last.elim (cl = z.closed) fun x =>
      ∃ pads : Party Γ.ρ → Pad 11, (∀ l ∈ p.set, T (.cellPad id l b (update x.2 i sd l) n) = some (pads l)) ∧
        cl = some (pickAt g p.order.rules k (muOf g k.pk x.1.msg) (x.1.sums n - ∑ l ∈ p.set, trim p.order.rules.ten (pads l)),
          z.Others i (z.images · ≠ none))
  msgs : (∀ m ∈ c'.2, Approved k t.1 m) ∧ ∃ F : Finset ℕ, c'.2.length = #F ∧ ∀ a ∈ F, ∃ z ∈ c'.1.1 a, z.closed ≠ none
/-- The simulator's state after the opening. -/
abbrev openedSim (s : Sim Γ) (i : Party Γ.ρ) (id : B32) (b : ℕ) (v : View Γ) (sd : B32) (T : Table Γ) (shut : Bool) : Sim Γ :=
  { s with table := update T (.padCommit id i b sd) (some (v.cms i)), view := update s.view (id, b, i) (some v),
           closed := if shut then insert (id, b) s.closed else s.closed }

theorem Sane.opened (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {i id h p b v padded sd T c' last} {ct : Dig}
    (hh : (t.2 i).pools id = some h) (hp : s.pools id = some p) (hst : h.stage b = .committed (v.cms i))
    (hm : s.made (id, b, i) = some (v.cms i, padded)) (appr : Approved k t.1 v.msg) (hct : s.table (ctPoint g k id p b v) = some ct)
    (fresh : ¬ Touched s.table id i b sd)
    (hl : last = closing U j s.table (update s.view (id, b, i) (some v)) s.closed id b p.set i (v.cms i))
    (O : Opening g k t s c i id b p sd last Set.univ T c') :
    Sane U Z j g N k (restage t i id h b (.bound v ct)) (openedSim s i id b v sd T last.isSome) c' := by
  obtain ⟨hi, p₀, hp₀, -, -, -, hst'⟩ := H.ledgers i id h hh
  obtain rfl : p = p₀ := Option.some.inj (hp.symm.trans hp₀)
  have hv : s.view (id, b, i) = none := by have := (hst' b).1; rw [hst] at this; exact this.2
  have P := H.pools id p hp
  set s' := openedSim s i id b v sd T last.isSome with hs'
  have nu : h.stage b ≠ .used := by rw [hst]; nofun
  have free : s.table (.padCommit id i b sd) = none := by by_contra e; exact fresh (.inl e)
  have grows (z x) (e : s.table z = some x) : s'.table z = some x :=
    (update_off (by rintro rfl; rw [free] at e; cases e)).trans (O.grows z x e)
  have pc {id' i' b' sd'} (e : (id', i', b', sd') ≠ (id, i, b, sd)) :
      s'.table (.padCommit id' i' b' sd') = s.table (.padCommit id' i' b' sd') :=
    (update_off (by rintro ⟨⟩; exact e rfl)).trans (O.other _ fun _ _ _ _ _ e => by cases e)
  have pcOn : s'.table (.padCommit id i b sd) = some (v.cms i) := update_on (t := T) (i := .padCommit id i b sd)
  have ctn {id tag b mu cms sums} : s'.table (.content id tag b mu cms sums) = s.table (.content id tag b mu cms sums) :=
    (update_off (by rintro ⟨⟩)).trans (O.other _ fun _ _ _ _ _ e => by cases e)
  have vOff {x} (e : x ≠ (id, b, i)) : s'.view x = s.view x := update_off e
  have vOn : s'.view (id, b, i) = some v := update_on
  have vSome {x w} (e : s.view x = some w) : s'.view x = some w := (vOff (by rintro rfl; rw [hv] at e; cases e)).trans e
  have vNe {x} (e : s.view x ≠ none) : s'.view x ≠ none := update_ne_none _ e
  have shut {x} : x ∈ s'.closed ↔ x ∈ s.closed ∨ x = (id, b) ∧ last.isSome := by
    show x ∈ (if last.isSome then insert (id, b) s.closed else s.closed) ↔ _
    split_ifs with e <;> simp [e, or_comm]
  have once (e : (id, b) ∈ s.closed) : last = none := by
    rcases last with _ | x
    · rfl
    · exact absurd e (closing_some hl.symm).2.1
  have keep (a z) (e : c.1.1 a = some z) : ∃ z' ∈ c'.1.1 a, z'.scored = z.scored ∧ (z.closed ≠ none → z'.closed = z.closed) := by
    by_cases e' : ∃ n : Fin p.order.K, a = s.place id (p.order.number b n)
    · obtain ⟨n, rfl⟩ := e'
      obtain ⟨ω, hω, z', hz', y, cl, h1, h2⟩ := O.done n trivial
      obtain rfl : z = z' := Option.some.inj (e.symm.trans hz')
      obtain ⟨z'', hz'', o⟩ := P.slots b n ω n.2 hω
      obtain rfl : z = z'' := Option.some.inj (e.symm.trans hz'')
      refine ⟨_, h1, rfl, fun e => ?_⟩
      rw [once (o.closed.1 e)] at h2; exact h2
    · exact ⟨z, (O.rest a fun n _ e => e' ⟨n, e⟩).trans e, rfl, fun _ => rfl⟩
  have sent {id' n l ch o} (e : Sent s c id' n l ch o) : Sent s' c' id' n l ch o :=
    let ⟨e1, z, hz, e2⟩ := e; let ⟨z', hz', e3, _⟩ := keep _ z hz; ⟨e1, z', hz', e3 ▸ e2⟩
  have used {id' b' i'} := @used_restage Γ t i id h b (.bound v ct) hh nu id' b' i'
  refine
    { pub := H.pub, pools := fun id' p' hp' => ?_, ledgers := fun i' id' h' hh' => ?_, bases := H.bases, next := H.next
      approved := fun i' run M e => H.approved i' run M (restage_approved (t := t) .. ▸ e)
      places := fun a ha => H.places a fun e => ?_
      count := let ⟨F, h1, h2, h3⟩ := H.count
        ⟨F, h1, O.count.trans h2, fun x hx => let ⟨q, hq, e⟩ := h3 x hx; ⟨q, hq, fun l hl => used (e l hl)⟩⟩
      msgs := O.msgs, made := fun id' b' i' e => ⟨?_, (H.made id' b' i' e).2⟩, view := fun id' b' i' w hw => ?_
      sent := fun id' n i' e => let ⟨q, hq, b', m, e1, e2⟩ := H.sent id' n i' e; ⟨q, hq, b', m, e1, vNe e2⟩
      closedPool := fun id' b' e => (shut.1 e).elim (H.closedPool id' b') fun e => by cases e.1; rw [show s'.pools id = _ from hp]; nofun
      bare := fun ct n l e => let ⟨e1, id', b', m, ch, o, q, hq, e2, e3, e4⟩ := H.bare ct n l e
        ⟨e1, id', b', m, ch, o, q, hq, e2, e3, used e4⟩
      contents := fun _ _ _ _ _ _ _ _ _ _ _ _ _ e e' => H.contents _ _ _ _ _ _ _ _ _ _ _ _ _ (ctn.symm.trans e) (ctn.symm.trans e')
      commits := fun id' i' b' sd' x e => ?_ }
  · have Q := H.pools id' p' hp'
    refine
      { size := Q.size, entries := Q.entries, base := Q.base, range := Q.range, provedCorrupt := Q.provedCorrupt, listed := Q.listed
        hidden := fun l hl => ⟨(Q.hidden l hl).1, (Q.hidden l hl).2.trans (restage_none hh ..).symm⟩
        slots := fun b' n ω hn hω => ?_
        provedHidden := fun n l ct ch o h1 h2 => let ⟨e1, b', m, w, e2, e3, e4⟩ := Q.provedHidden n l ct ch o h1 h2
          ⟨e1, b', m, w, e2, ⟨vSome e3.1, grows _ _ e3.2⟩, sent e4⟩
        closes := fun b' w hw hall => ?_, closed := fun b' e => ?_ }
    · obtain ⟨z, hz, o⟩ := Q.slots b' n ω hn hω
      by_cases e : (id', b') = (id, b)
      · cases e
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        obtain ⟨ω', hω', z', hz', y, cl, h1, h2⟩ := O.done ⟨n, hn⟩ trivial
        obtain rfl : ω = ω' := Option.some.inj (hω.symm.trans hω')
        obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
        have ne {l} (e : z.scored l ≠ none) : l ≠ i := by rintro rfl; exact (o.opened _).1 ((o.scored _).2.2 e).1 hv
        refine ⟨_, h1, { o with
          opened := fun l => ?_, drawn := fun l => ?_, closed := ?_, lead := fun ch e => ?_
          scored := fun l => ⟨(o.scored l).1, (o.scored l).2.1, fun e =>
            ⟨fun e' => ((o.scored l).2.2 e).1 ((opened_off k.1.2 z (ω i) y (ne e)).1.symm.trans e'), ((o.scored l).2.2 e).2⟩⟩
          bit := fun l ch x y' e1 e2 e3 => o.bit l ch x y' e1 e2
            ((opened_off k.1.2 z (ω i) y (ne (by rw [show z.scored l = _ from e1]; nofun))).2.symm.trans e3)
          released := fun e l hl => used (o.released e l hl) }⟩
        · by_cases e : l = i
          · subst e; simp only [Test.Slot.opened, update_on, vOn]; simp
          · simp only [Test.Slot.opened, update_off e, vOff (x := (id, b, l)) (by simpa using e)]; exact o.opened l
        · by_cases e : l = i
          · subst e; simp only [Test.Slot.opened, update_on]; simp
          · simp only [Test.Slot.opened, update_off e]; exact o.drawn l
        · rw [shut, ← o.closed]
          rcases last with _ | x
          · simp [show cl = z.closed from h2]
          · obtain ⟨_, -, rfl⟩ := h2; simp
        · obtain ⟨f, hf⟩ := o.lead ch e
          rw [once (o.closed.1 (by rw [hf]; nofun))] at h2
          exact ⟨f, h2.trans hf⟩
      · refine ⟨z, (O.rest _ fun m _ e' => e ?_).trans hz, { o with
          opened := fun l => (o.opened l).trans (by rw [vOff (by rintro ⟨⟩; exact e rfl)])
          closed := o.closed.trans (by simp [shut, e]), released := fun e l hl => used (o.released e l hl) }⟩
        obtain ⟨ω', hω', -⟩ := O.done m trivial
        obtain ⟨rfl, e''⟩ := H.place_inj hT hp' hp ((Q.range _).1 (by rw [hω]; nofun)) ((P.range _).1 (by rw [hω']; nofun)) e'
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        rw [(number_inj hn m.2 e'').1]
    · by_cases e : (id', b') = (id, b)
      · cases e
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        by_contra no
        have no' : (id, b) ∉ s.closed := fun e => no (shut.2 (.inl e))
        have rest (l) (e : l ≠ i) (hl : l ∈ p.set) : ∃ sd, s.table (.padCommit id l b sd) = some (w.cms l) :=
          (hall l hl).imp fun sd' e' => (pc (by simp [e])).symm.trans e'
        have same : w.cms i = v.cms i := by
          by_cases e : lead U p.set j = i
          · rw [e, vOn] at hw; cases hw; rfl
          by_contra ne
          refine no' (P.closes b w ((vOff (by simpa using e)).symm.trans hw) fun l hl' => ?_)
          by_cases e' : l = i
          · subst e'
            obtain ⟨sd', h'⟩ := hall l hl'
            refine ⟨sd', (pc ?_).symm.trans h'⟩
            rintro ⟨⟩; exact ne (Option.some.inj (h'.symm.trans pcOn))
          · exact rest l e' hl'
        refine no (shut.2 (.inr ⟨rfl, ?_⟩))
        rw [hl, ← same]
        exact closing_isSome hw no' fun l hl => rest l (mem_erase.1 hl).1 (mem_erase.1 hl).2
      · exact shut.2 (.inl (Q.closes b' w ((vOff (by rintro ⟨⟩; exact e rfl)).symm.trans hw) fun l hl =>
          (hall l hl).imp fun sd' e' => (pc (by rintro ⟨⟩; exact e rfl)).symm.trans e'))
    · rcases shut.1 e with e | ⟨e, e'⟩
      · obtain ⟨w, seeds, e1, e2, e3⟩ := Q.closed b' e
        refine ⟨w, seeds, vSome e1, fun l hl => grows _ _ (e2 l hl), fun n hn => ?_⟩
        obtain ⟨pads, e4, z, hz, f, e5, e6⟩ := e3 n hn
        obtain ⟨z', hz', -, e7⟩ := keep _ z hz
        exact ⟨pads, fun l hl => grows _ _ (e4 l hl), z', hz', f, (e7 (by rw [e5]; nofun)).trans e5, e6⟩
      · cases e
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 e'
        obtain ⟨e1, e2, e3, e4⟩ := closing_some hl.symm
        refine ⟨x.1, update x.2 i sd, e1, fun l hl => ?_, fun n hn => ?_⟩
        · by_cases e : l = i
          · subst e; rw [update_self, e3, pcOn]
          · rw [update_of_ne e]; exact grows _ _ (e4 l (mem_erase.2 ⟨e, hl⟩))
        obtain ⟨ω, hω, z, hz, y, cl, h1, pads, h2, rfl⟩ := O.done ⟨n, hn⟩ trivial
        refine ⟨pads, fun l hl => (update_off (by rintro ⟨⟩)).trans (h2 l hl), _, h1, _, rfl, ?_⟩
        obtain ⟨z', hz', o⟩ := P.slots b n ω hn hω
        obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
        refine or_iff_not_imp_left.2 fun no => ?_
        simp only [Test.Seen.Others, not_forall, ne_eq, not_not] at no
        obtain ⟨l, hl, ne, no⟩ := no
        rw [o.team.1] at hl
        refine ⟨l, hl, (H.commits id l b _ _ (e4 l (mem_erase.2 ⟨ne, (mem_sdiff.1 hl).1⟩))).2 ?_⟩
        by_contra e; exact (o.opened l).2 e no
  · obtain ⟨h₀, hh₀, e1, e2, e3, e4⟩ := restage_pools hh hh'
    obtain ⟨hu, q, hq, f1, f2, f3, f4⟩ := H.ledgers i' id' h₀ hh₀
    refine ⟨hu, q, hq, e1.trans f1, e2.trans f2, e3 ▸ f3, fun b' => ?_⟩
    rw [e4, e3]
    split_ifs with e
    · cases e
      obtain rfl : h = h₀ := Option.some.inj (hh.symm.trans hh₀)
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      refine ⟨⟨⟨vOn, grows _ _ hct⟩, fun n hn => ?_⟩, fun _ => (f4 b).2 (by rw [hst]; nofun)⟩
      by_contra e
      obtain ⟨q, hq', b', m, e1, e2⟩ := H.sent _ _ _ e
      obtain rfl := Option.mem_unique hq hq'
      rw [← (number_inj hn e1.2 e1.1).1] at e2; exact e2 hv
    · exact ⟨(f4 b').1.mono rfl (vOff e) grows rfl fun _ _ _ => sent, (f4 b').2⟩
  · by_cases e' : ∃ n : Fin p.order.K, a = s.place id (p.order.number b n)
    · obtain ⟨n, rfl⟩ := e'
      obtain ⟨ω, -, z, hz, -⟩ := O.done n trivial
      rw [show c.1.1 _ = _ from hz] at e; cases e
    · exact ha ((O.rest a fun n _ e => e' ⟨n, e⟩).trans e)
  · rw [stageOf_restage hh]
    split_ifs
    · exact ⟨_, rfl, nofun⟩
    · exact (H.made id' b' i' e).1
  · by_cases e : (id', b', i') = (id, b, i)
    · cases e
      obtain rfl : v = w := Option.some.inj (vOn.symm.trans hw)
      exact ⟨appr, padded, sd, hm, pcOn⟩
    · obtain ⟨e1, x, sd', e2, e3⟩ := H.view id' b' i' w ((vOff e).symm.trans hw)
      exact ⟨e1, x, sd', e2, grows _ _ e3⟩
  · have new (sd') (e : s'.table (.padCommit id i b sd') = some (v.cms i)) : sd' = sd := by
      by_contra ne
      exact (H.commits id i b sd' _ ((pc (by simp [ne])).symm.trans e)).2 hv _ hm rfl
    by_cases e' : (id', i', b', sd') = (id, i, b, sd)
    · cases e'
      obtain rfl : v.cms i = x := Option.some.inj (pcOn.symm.trans e)
      exact ⟨new, fun e => by rw [vOn] at e; cases e⟩
    · have old := H.commits id' i' b' sd' x ((pc e').symm.trans e)
      refine ⟨fun sd'' e'' => ?_, fun e'' => old.2 (by by_contra ne; exact vNe ne e'')⟩
      by_cases c : (id', i', b', sd'') = (id, i, b, sd)
      · cases c
        obtain rfl : v.cms i = x := Option.some.inj (pcOn.symm.trans e'')
        exact (new _ e).symm
      · exact old.1 _ ((pc c).symm.trans e'')

end Glaze.Game.Sess
