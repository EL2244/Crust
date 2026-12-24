import Refine.Yedoma.Proof.Script.ReturnsMarks
/-! # new and next return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function Classical
open Script
open Common (q)
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {y : Replies}
attribute [-simp] List.getElem!_eq_getElem?_getD

omit X in
theorem all_iff {δ : Type} [Inhabited δ] {l : List δ} {P : δ → Prop} : (∀ t ∈ l, P t) ↔ ∀ a < l.length, P l[a]! :=
  ⟨fun h a ha => by rw [getElem!_pos l a ha]; exact h _ (List.getElem_mem ha), fun h t m => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem m; rw [← getElem!_pos l a ha]; exact h a ha⟩

/-- The state before any challenge. -/
structure Opening (s : Script) (n : Net) : Prop where
  valid : s.p.Valid ∧ 0 < card s.online ∧ s.done = 0 ∧ n.run ∧ n.terms.slots.val = s.p.slots ∧ n.last ≤ 1
  wants : s.wants.length ≤ n.calls ∧ ∀ w ∈ s.wants, (∃ a r first c, w.2 = .top a r first c ∧ a ≤ s.tries.length ∧ r < s.p.slots ∧
    first + c ≤ 4 * (s.p.top r).2) ∧ n.node w.1 = some ⟨.Bit, w.2.count s, 0, .given, .free, 0#u32, false⟩
theorem Opening.grown {k p} (h : Opening s n) (g : Grown k n n') (l : n'.last ≤ 1) : Opening { s with program := p } n' :=
  ⟨⟨h.valid.1, h.valid.2.1, h.valid.2.2.1, g.fixed.2.2 ▸ h.valid.2.2.2.1, g.fixed.1 ▸ h.valid.2.2.2.2.1, l⟩,
    h.wants.1.trans g.calls.1, fun w m => ⟨(h.wants.2 w m).1, g.node (h.wants.2 w m).2⟩⟩
theorem Opening.tick {x : Build.Makes Unit} {k} (h : Opening s n) (hc : n.calls + 1 < 2 ^ 16) (law : E.Makes n k x fun _ n' => n' = n.tick)
    (hk : k ≤ 64 := by omega) :
    Runs E s n (Script.on x) fun _ s' n' => (∃ p, s' = { s with program := p }) ∧ Opening s' n' ∧ Grown 1 n n' :=
  (Runs.on law (room_of hc)).mono (by rintro _ _ _ ⟨⟨p, rfl⟩, rfl⟩; exact ⟨⟨p, rfl⟩, h.grown (grown_tick n) h.valid.2.2.2.2.2, grown_tick n⟩)

theorem openTop_runs (B : Begins E) (h : Opening s n) {ap x} (len : s.tries.length < 16) (hc : n.calls + 100 < 2 ^ 16) :
    Runs E s n (openTop ap x) fun _ s' n' => Opening s' n' ∧ Grown 100 n n' ∧ (∀ w ∈ s'.wants, ∀ a r first c, w.2 = .top a r first c → a < s'.tries.length) ∧
      ∃ p w top, s' = { s with program := p, wants := w, tries := s.tries ++ [⟨x, top, .replicate 1536 0, .replicate 64 0, .replicate 256 0,
        .replicate 3 default, true⟩] } ∧ Topped s n' 1 ⟨x, top, [], [], [], [], true⟩ := by
  have hs := h.valid.1.slots
  have sz := h.valid.1.sizes
  unfold Script.openTop
  refine Runs.get ((h.tick (by omega) (B.named n _ 6 (by unfold lanes; omega) (by omega))).bind ?_)
  rintro _ _ n1 ⟨⟨p1, rfl⟩, o1, g1⟩
  have := g1.calls
  refine (o1.tick (by omega) (B.plain n1 _ 0#u64).2.1).bind ?_
  rintro _ _ n2 ⟨⟨p2, rfl⟩, o2, g2⟩
  generalize hp : (if s.p.approval ∧ s.p.slots = 1 then s.p.t else s.p.slots) = pieces
  have p31 : pieces ≤ 31 := by rw [← hp]; split <;> omega
  refine (Runs.mapM (fun l t m => (∃ p w, t = { s with program := p, wants := w }) ∧ Opening t m ∧ Grown (2 + 3 * l.length) n m ∧
    ∀ i, ∀ u ∈ l[i]?, Stands m u .Bit (s.piece i pieces 0#u32).2.2.1 1) ⟨⟨_, _, rfl⟩, o2, g1.trans g2, by simp⟩ ?_).bind ?_
  · rintro i hi l _ m rfl ⟨⟨p, w, rfl⟩, o, g, st⟩
    simp only [List.length_range, List.getElem_range] at hi ⊢
    have c := g.calls
    have fit : (s.piece l.length pieces ap).1 < s.p.slots ∧ (s.piece l.length pieces ap).2.1 + (s.piece l.length pieces ap).2.2.1 ≤
        4 * (s.p.top (s.piece l.length pieces ap).1).2 ∧ (s.piece l.length pieces ap).2.2.1 = (s.piece l.length pieces 0#u32).2.2.1 := by
      unfold Script.piece
      by_cases e : s.p.slots < pieces
      · have one : s.p.slots = 1 := by rw [← hp] at e; split at e <;> omega
        have := cut_steps (total := 4 * (s.p.top (l.length % s.p.slots)).2) hi
        have z : l.length % s.p.slots = 0 := by rw [one, Nat.mod_one]
        simp only [if_pos e, z] at this ⊢
        exact ⟨by omega, by omega, trivial⟩
      · simp only [if_neg e, Nat.mod_eq_of_lt (show l.length < s.p.slots by omega)]
        exact ⟨by omega, by omega, trivial⟩
    generalize s.piece l.length pieces ap = z at fit
    obtain ⟨slot, first, k, senders⟩ := z
    simp only at fit
    have tp := top_pos h.valid.1 fit.1
    refine (o.tick (by omega) (B.turnTo m slot (by rw [o.valid.2.2.2.2.1]; exact fit.1))).bind ?_
    rintro _ _ m1 ⟨⟨p3, rfl⟩, o3, g3⟩
    have c3 := g3.calls
    unfold Script.want
    simp only [bind_assoc]
    refine Runs.get ((Runs.on (B.given m1 .Bit k s.done (by unfold lanes; omega) (by rw [h.valid.2.2.1]; unfold late; omega)
      (.inl rfl)) (room_of (by omega))).bind ?_)
    rintro v _ m2 ⟨⟨p4, rfl⟩, k4⟩
    obtain ⟨g4, l4, hv⟩ := grown_adds (r := 0) (by rwa [Net.sends_zero])
    have c4 : m2.calls = m1.calls + 1 := by rw [k4.2]; rfl
    have o4 := o3.grown (p := p4) g4 (by have := o3.valid.2.2.2.2.2; omega)
    rw [h.valid.2.2.1] at hv
    refine Runs.get (Runs.need (by have := o3.wants.1; show w.length < lanes; unfold lanes; simp only at this; omega)
      (Runs.bind (P := fun _ t j => j = m2 ∧ t = _) (Runs.modify rfl ⟨rfl, rfl⟩) ?_))
    rintro _ _ _ ⟨rfl, rfl⟩
    refine Runs.read rfl ((Runs.on (B.open _ [] (some v) senders 0 ⟨by simp [Net.wires], by simp, by simpa [Net.wires] using Net.has_of hv⟩
      (by unfold late; omega)) (room_of (by omega)) (by simp [Node.price, span, Net.kept, Net.wires, Net.count, Net.ring, hv]; omega)).mono ?_)
    rintro u _ m3 ⟨⟨p5, rfl⟩, k5⟩
    obtain ⟨g5, l5, hu⟩ := grown_shows k5
    simp only [Net.kept, Net.wires, List.flatMap_nil, Option.toList_some, List.nil_append, List.head!_cons, Net.ready, List.map, hv,
      Option.elim_some, List.foldr, Net.count, Net.ring] at l5 hu
    have o5 : Opening { s with program := p4, wants := w ++ [(v, .top s.tries.length slot first k)] } _ := ⟨o4.valid,
      by have := o3.wants.1; simp at this ⊢; omega, fun x m => (List.mem_append.1 m).elim (o4.wants.2 x) fun e => by
        rw [List.mem_singleton.1 e]; exact ⟨⟨_, _, _, _, rfl, le_rfl, fit.1, fit.2.1⟩, hv⟩⟩
    exact ⟨⟨_, _, rfl⟩, o5.grown g5 (by have := o4.valid.2.2.2.2.2; omega), (((g.trans g3).trans g4).trans g5).mono (by simp; omega),
      snoc_all (fun i u m => ((g3.trans g4).trans g5).stands (st i u m) le_rfl) ⟨_, hu, rfl, fit.2.2, rfl, by simp⟩⟩
  · rintro top _ m ⟨tl, ⟨p, w, rfl⟩, o, g, st⟩
    simp only [List.length_range] at tl
    have c := g.calls
    refine (o.tick (by omega) (B.plain m _ 0#u64).2.1).bind ?_
    rintro _ _ m1 ⟨⟨p3, rfl⟩, o3, g3⟩
    have := g3.calls
    refine (o3.tick (by omega) (B.plain m1 true _).2.2).bind ?_
    rintro _ _ m2 ⟨⟨p4, rfl⟩, o4, g4⟩
    refine Runs.modify rfl ⟨⟨o4.valid, o4.wants.1, fun x e => ?_⟩, ((g.trans g3).trans g4).mono (by omega), fun x e a r f c e' => ?_,
      _, _, top, rfl, by unfold Topped; rw [hp]; exact ⟨tl, fun i u e => (g3.trans g4).stands (st i u e) le_rfl⟩⟩
    · obtain ⟨⟨a, r, f, c, e1, e2, e3⟩, e4⟩ := o4.wants.2 x e
      exact ⟨⟨a, r, f, c, e1, by rw [List.length_append]; exact e2.trans (Nat.le_add_right _ _), e3⟩, by rw [e1] at e4 ⊢; exact e4⟩
    · obtain ⟨⟨a', r', f', c', e1, e2, _⟩, _⟩ := o4.wants.2 x e
      rw [e1] at e'; cases e'; rw [List.length_append]; exact Nat.lt_succ_of_le e2

theorem new_returns (B : Begins E) (p : Profile) t online ap mu gates (facts : List Facts) limits (hp : p.Valid) (ht : p.Fits t)
    (ho : 0 < card online) (g0 : 0 < gates) (g1 : gates ≤ 16) (f0 : facts ≠ []) (f1 : facts.length ≤ 16) (ff : ∀ x ∈ facts, x.Fits p) :
    ∃ o ∈ Script.new p t online ap mu gates facts limits, ∀ a ∈ o.toOption, (∃ m R, E.Plans a.2 m R ∧ a.1.Good E m ∧ m.terms = t) ∧
      a.1.p = p ∧ a.1.online = online ∧ a.1.gates = gates ∧ a.1.done = 0 ∧ a.1.stage = .top ∧ a.1.limits = limits ∧
      a.1.tries.map (·.facts) = facts := by
  obtain ⟨c, hc, sees⟩ := B.run t online p.fixed (!p.flat) ht.1
  obtain ⟨c', n0, e0, sees, ⟨⟨t0, p0, r0⟩, c0⟩, l0, gd, off⟩ : ∃ c' n0, guarded ⟨c, p, limits, online, mu, gates, 0, none, .top, [], 0, 0, [], [], [], .closed, [], [], false⟩ =
      some ((), ⟨c', p, limits, online, mu, gates, 0, none, .top, [], 0, 0, [], [], [], .closed, [], [], false⟩) ∧ Sees E c' n0 ∧
      ((n0.terms = t ∧ n0.parties = ⟨online, 0#u32, online, online, !p.flat⟩ ∧ n0.run = true) ∧ n0.calls ≤ 1) ∧
      (n0.last = 0 ∧ n0.guards = (if p.Sealed then some (online, false) else none) ∧ n0.sealing = false) := by
    by_cases z : p.Sealed
    · obtain ⟨_, q, _, e, sees', rfl⟩ := Sees.makes (j := 1) ⟨0, le_rfl, sees⟩ (B.guard _ online false) (by simp [Net.empty]) (by omega)
        fun _ _ e => e ▸ le_rfl
      exact ⟨q, _, run_bind.2 ⟨_, _, rfl, (congrFun (if_pos z) _).trans (by simp [Script.on, e])⟩, sees', ⟨⟨rfl, rfl, rfl⟩, le_rfl⟩, rfl, (if_pos z).symm, rfl⟩
    · exact ⟨c, _, run_bind.2 ⟨_, _, rfl, congrFun (if_neg z) _⟩, ⟨0, le_rfl, sees⟩, ⟨⟨rfl, rfl, rfl⟩, Nat.zero_le _⟩, rfl, (if_neg z).symm, rfl⟩
  set s0 : Script := ⟨c', p, limits, online, mu, gates, 0, none, .top, [], 0, 0, [], [], [], .closed, [], [], false⟩
  have run : Runs E s0 n0 (facts.forM (openTop ap)) fun _ s n => _ := Runs.forM (fun i s n => Opening s n ∧ Grown (100 * i) n0 n ∧
      (∀ w ∈ s.wants, ∀ a r first c, w.2 = .top a r first c → a < s.tries.length) ∧ ∃ q w l, s = { s0 with program := q, wants := w, tries := l } ∧
      l.map (·.facts) = facts.take i ∧ ∀ x ∈ l, x.w1 = .replicate 1536 0 ∧ x.cTilde = .replicate 64 0 ∧ x.parts = .replicate 3 default ∧
        x.alive ∧ Topped s0 n 1 x)
    ⟨⟨⟨hp, ho, rfl, r0, t0 ▸ ht.2.2.2, by omega⟩, Nat.zero_le _, by simp [s0]⟩, .refl _, by simp [s0], _, _, [], rfl, rfl, fun _ m => absurd m List.not_mem_nil⟩ (by
      rintro i hi _ n ⟨o, g, _, q, w, l, rfl, e, all⟩
      have len : l.length = i := by simpa [hi.le] using congrArg List.length e
      have := g.calls
      refine (openTop_runs B o (by simp only; omega) (by omega)).mono ?_
      rintro _ _ m ⟨o2, g2, w2, q2, w', top, rfl, tp⟩
      refine ⟨o2, (g.trans g2).mono (by omega), w2, _, _, _, rfl, by rw [List.map_append, e, List.take_succ_eq_append_getElem hi]; rfl, fun x m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := all x m
        exact ⟨a1, a2, a3, a4, a5, fun i u e => g2.stands (a6 i u e) le_rfl⟩
      · rw [List.mem_singleton.1 m]; exact ⟨rfl, rfl, rfl, rfl, tp⟩)
  obtain ⟨_, s, n, e1, sees1, o, g, w, q, w', l, rfl, e, all⟩ := run sees
  rw [List.take_length] at e
  have len : l.length = facts.length := by rw [← e, List.length_map]
  have pos := List.length_pos_iff.2 f0
  have c1 : n.calls ≤ 1601 := by have := g.calls; omega
  obtain ⟨plan, q2, _, e2, sees2, rfl, hP⟩ := sees1.makes (j := 1) (B.grow n) (by omega) (by omega) fun _ _ e => e.1 ▸ le_rfl
  refine ⟨plan.map (({ s0 with program := q2, wants := w', tries := l } : Script), ·), ?_, ?_⟩
  · simp only [Script.new, show Build.run _ _ _ _ = some c from hc, Option.bind_eq_bind, Option.bind_some, Option.mem_def]
    rw [run_bind.2 ⟨_, _, e0, run_bind.2 ⟨_, _, e1, show Script.on Build.grow _ = some (plan, _) by simp only [Script.on, e2]; rfl⟩⟩]; rfl
  · cases plan with
    | error => simp [Except.map, Except.toOption]
    | ok P =>
      rintro _ ⟨⟩
      obtain ⟨-, R, hR⟩ := hP P rfl
      refine ⟨⟨_, R, hR, ⟨_, sees2, ⟨⟨⟨hp, ho, by simp [s0], len ▸ f1, fun x m => ff _ (e ▸ List.mem_map_of_mem m)⟩, len ▸ pos, g0, g1, by simp [s0],
        by simp [s0], len ▸ pos, by simp [s0], by simp [s0]⟩, ⟨o.valid.2.2.2.1, o.valid.2.2.2.2.1, by simp [s0, Net.tick, Stage.rank]; omega,
        o.valid.2.2.2.2.2, by simp [s0]⟩, ⟨o.wants.1.trans (Nat.le_succ _), fun x m => ?_⟩, fun x m => ?_, ⟨rfl, fun x m => ⟨(all x m).2.2.2.1, (all x m).2.2.2.2⟩⟩,
        by simp [s0, Stage.rank], by simp [s0], ⟨fun _ => rfl, iff_of_true rfl rfl⟩, g.fixed.2.1.trans p0, g.seals.1.trans gd,
        g.seals.2.1.trans off, nofun⟩, rfl, rfl, rfl, o.valid.2.2.2.1, g.fixed.2.1.trans p0, rfl⟩, g.fixed.1.trans t0⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, e⟩
      · obtain ⟨⟨a, r, f, c, e1, _, e3⟩, e4⟩ := o.wants.2 x m
        have := w x m _ _ _ _ e1
        rw [e1] at e4 ⊢; exact ⟨⟨this, e3⟩, e4⟩
      · obtain ⟨a1, a2, a3, _⟩ := all x m
        refine ⟨by rw [a3]; rfl, by rw [a1]; exact ⟨List.length_replicate, fun y m => by rw [List.eq_of_mem_replicate m]; omega⟩,
          by rw [a2]; exact List.length_replicate, fun c => (c rfl).elim, fun _ part hp => ?_⟩
        have : x.parts[part]! = default := by rw [a3]; interval_cases part <;> rfl
        unfold Script.Placed
        rw [this]
        exact ⟨by simp [default], by simp [default], by simp [s0, Stage.rank], by simp [s0, Stage.rank], by simp [s0, Stage.rank],
          by simp [s0, Stage.rank], by simp [s0, Stage.rank]⟩

end Refine.Yedoma.Sign
