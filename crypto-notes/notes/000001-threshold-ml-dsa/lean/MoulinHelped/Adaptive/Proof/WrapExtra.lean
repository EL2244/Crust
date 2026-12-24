import MoulinHelped.Adaptive.Proof.WrapPair
import MoulinHelped.Adaptive.Proof.WrapExtraAlg
/-! # The blank state tells whether the points of pending parties fit -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

theorem veilP_keeps (a : PrepRun G) : (veilP C a).party = a.party ∧ (veilP C a).transcript = a.transcript ∧ (veilP C a).own.1 = a.own.1 ∧
    (veilP C a).log = a.log ∧ (veilP C a).result = a.result := by
  unfold veilP; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem veilP_same {a b : PrepRun G} (e : veilP C b = veilP C a) : b.party = a.party ∧ b.transcript = a.transcript ∧ b.own.1 = a.own.1 ∧
    b.log = a.log ∧ b.result = a.result := by
  have h := veilP_keeps (C := C) a
  have h' := veilP_keeps (C := C) b
  rw [e] at h'
  exact ⟨h'.1.symm.trans h.1, h'.2.1.symm.trans h.2.1, h'.2.2.1.symm.trans h.2.2.1, h'.2.2.2.1.symm.trans h.2.2.2.1, h'.2.2.2.2.symm.trans h.2.2.2.2⟩
theorem mate_veilW (w : World G) (d : Transcript G) (j : Party G) : (veilW C w).peerRun d j = (w.peerRun d j).map (veilP C) := by
  simp only [World.peerRun, veilW, List.find?_map]
  congr 2
  funext a
  simp only [Function.comp, (veilP_keeps (C := C) a).1, (veilP_keeps (C := C) a).2.1]
/-- The second message holds the entries of the deals. -/
theorem second_body {t : Task G} {j : Party G} {x : Got G} {s k} (h : (t.plan.party t j).after [x] = .send s k) (o : PartyState G) (b : Bool) :
    (s.body o).deal b = if t.slots = 0 then t.plan.entry t j o b else Packed.entry t j o b := by
  by_cases h0 : t.slots = 0
  · simp only [Plan.party, h0, ne_eq, not_true, if_false, PartySteps.bind_eq, exchange, PartySteps.bind, PartySteps.after] at h
    rw [← (PartySteps.send.inj h).1, if_pos h0]
  · simp only [Plan.party, h0, ne_eq, not_false_iff, if_true, Packed.engine, PartySteps.bind_eq, exchange, PartySteps.bind, PartySteps.after] at h
    rw [← (PartySteps.send.inj h).1, if_neg h0]

section
variable [Bad] {w w' : World G} {a a' : PrepRun G} {κ : PrepResult G}
omit [Bad] in
theorem mate_facts {d : Transcript G} {j : Party G} {b : PrepRun G} (h : w.peerRun d j = some b) :
    b ∈ w.runs ∧ b.party = j ∧ b.transcript.sid = d.sid := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1, this.2.2⟩
theorem paired (hG : G.Ok) (hw : w.TidyF Task.plan) (ha : a ∈ w.runs) (kept : a.result = some κ) :
    Paired a.transcript.task (w.holds a.transcript) := fun i hi j hj ne => by
  have up {i} (hi : i ∈ a.transcript.task.parties \ G.corrupt) : i ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt :=
    mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩
  obtain ⟨bi, mi⟩ := hw.locked hG ha kept (j := i) (up hi)
  obtain ⟨bj, mj⟩ := hw.locked hG ha kept (j := j) (up hj)
  have k := hw.keyed hG ha kept i (up hi) j (up hj) ne
  simp only [World.sessionView, mi.mate, mj.mate, Option.elim] at k
  have fi := mate_facts mi.mate
  have fj := mate_facts mj.mate
  simp only [World.holds, mi.mate, mj.mate, Option.elim, World.own, k.1, k.2, Option.getD_none, if_neg (mem_sdiff.1 hi).2,
    if_neg (mem_sdiff.1 hj).2, fi.2.1, fj.2.1, fi.2.2, fj.2.2, Prod.swap]
/-- What a party that has not fallen holds in two states behind one blank state. -/
theorem behind (hG : G.Ok) (hw : w.TidyF Task.plan) (sn : w.Seen) (sn' : w'.Seen) (e : veilW C w' = veilW C w)
    (ha : a ∈ w.runs) (kept : a.result = some κ) {j : Party G} (hj : j ∈ a.transcript.task.parties \ G.corrupt) :
    ((w'.holds a.transcript j).received = (w.holds a.transcript j).received ∧
      ∀ i ∈ G.corrupt, (w'.holds a.transcript j).streams i = (w.holds a.transcript j).streams i) ∧ ∀ b, let t := a.transcript.task
    (if t.slots = 0 then t.plan.entry t j (w'.holds a.transcript j) b else Packed.entry t j (w'.holds a.transcript j) b) =
      if t.slots = 0 then t.plan.entry t j (w.holds a.transcript j) b else Packed.entry t j (w.holds a.transcript j) b := by
  obtain ⟨x, m⟩ := hw.locked hG ha kept (j := j) (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)
  have h := mate_veilW (C := C) w' a.transcript j
  rw [e, mate_veilW, m.mate] at h
  rcases hx : w'.peerRun a.transcript j with _ | x'
  · rw [hx] at h; cases h
  rw [hx] at h
  have same := veilP_same (Option.some.inj h).symm
  have f := mate_facts m.mate
  have f' := mate_facts hx
  simp only [World.holds, m.mate, hx, Option.elim]
  refine ⟨⟨by simp only [World.own, same.2.2.1], fun i hi => by simp only [World.own, same.2.2.1, if_pos hi]⟩, fun b => ?_⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 f.1
  have long := m.long.1
  have len : 1 < x.log.reverse.length := by rw [List.length_reverse, m.log]; omega
  have hy : x.log.reverse[1]? = some x.log.reverse[1] := List.getElem?_eq_getElem len
  obtain ⟨one, k, hk⟩ := Fallen.log_flight hw hn hy
  obtain ⟨y, hg⟩ : ∃ y, (x.transcript.upto 1).gots = [y] := List.length_eq_one_iff.1 (by
    rw [Transcript.gots_upto, List.length_take, Transcript.length_gots, min_eq_left one])
  have task : x.transcript.task = a.transcript.task := (congrArg Transcript.task m.upto :)
  rw [hg, steps, task, f.2.1] at hk
  have mem : x.log.reverse[1] ∈ x.log := List.mem_reverse.1 (List.getElem_mem len)
  rw [← second_body hk, ← second_body hk, ← sn x f.1 _ mem, ← sn' x' f'.1 x.log.reverse[1] (by rw [same.2.2.2.1]; exact mem)]
end

theorem extra_iff (fit : G.Fit) (bears : G.Bears C) {z : Stand G} (hz : z.Sane) (s : z.fallen ⊆ C) {a : PrepRun G} (ha : a ∈ z.w.runs)
    (kept : a.result.isSome) : soundAt z.fallen z.w a.transcript ↔
      soundAt C (z.w.frozen z.fallen C) a.transcript ∧ Extra C z.fallen (veilW C z.w) a.transcript := by
  refine ⟨fun h => ⟨hz.toTidy.sound fit s ha bears h, z.w, hz.tidy, hz.seen, rfl, h⟩, ?_⟩
  rintro ⟨sound, w', hw', sn', e, sound'⟩
  obtain ⟨κ, kept⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha
  have okC := fit.ok bears
  have okF := hz.toTidy.ok fit
  have ht : a.transcript.task.Ok := by let _ := Bad.of z.fallen; exact (hz.tidy.runs n a hn).task.1
  refine (World.sound_iff fit bears s ht).2 ⟨sound, ?_⟩
  obtain ⟨a', ha', same⟩ : ∃ a' ∈ w'.runs, veilP C a' = veilP C a := by
    have : veilP C a ∈ (veilW C w').runs := e ▸ List.mem_map_of_mem ha
    exact List.mem_map.1 this
  have same := veilP_same same
  have k := @paired G (Bad.of z.fallen) _ _ _ okF hz.tidy ha kept
  have k' := @paired G (Bad.of z.fallen) _ _ _ okF hw' ha' (same.2.2.2.2.trans kept)
  rw [same.2.1] at k'
  have bh := fun j => @behind G C (Bad.of z.fallen) _ _ _ _ okF hz.tidy hz.seen sn' e ha kept j
  unfold World.Along
  rw [frozen_points s, frozen_pointsK s]
  refine ⟨fun h0 hr b j hj hE => ?_, fun h0 b j hj hE => ?_⟩
  · obtain ⟨c, hc⟩ := @points_differ (Bad.of z.fallen) G _ _ _ okF ht hr k k' (fun i hi => (bh i hi).1) b fun i hi => by
      simpa only [if_pos h0] using (bh i hi).2 b
    obtain ⟨c', hc'⟩ := (sound'.1 h0 hr).1 b
    have fits (i) (hi : i ∈ a.transcript.task.dealtTo b) (hF : i ∉ z.fallen) :
        @World.points (Bad.of z.fallen) G Task.plan z.w a.transcript b i = curve a.transcript.task.f (c' + c) (G.point i) := by
      rw [curve_plus, ← hc' i hi (by simpa using hF)]
      exact hc i hi (by simpa using hF)
    rw [@core_curve G _ _ (Bad.of C) _ (c' + c) okC ht hr fun i hi hC => fits i hi fun hF => hC (by simpa using s hF), fits j hj (mem_sdiff.1 hE).2]
  · obtain ⟨c, hc⟩ := @pointsK_differ (Bad.of z.fallen) G _ _ _ (@Packed.Ok.mk (Bad.of z.fallen) G _ okF ht h0) k k' (fun i hi => (bh i hi).1) b
      fun i hi => by simpa only [if_neg h0] using (bh i hi).2 b
    obtain ⟨c', hc'⟩ := (sound'.2 h0).1 b
    let N := (Packed.place a.transcript.task b 11, (Packed.count a.transcript.task b).2 - 16)
    have fits (i) (hi : i ∈ Packed.dealtTo a.transcript.task b) (hF : i ∉ z.fallen) :
        cut N (@World.pointsK (Bad.of z.fallen) G z.w a.transcript b i) =
          curve (Packed.degree a.transcript.task b) (c' + fun k => cutL N (c k)) (G.point i) := by
      rw [curve_plus, ← hc' i hi (by simpa using hF), ← curve_lin]
      exact (congrArg (cut N) (hc i hi (by simpa using hF))).trans ((cutL N).map_add _ _)
    intro _
    rw [@Packed.core_curve G _ _ (Bad.of C) _ _ (@Packed.Ok.mk (Bad.of C) G _ okC ht h0) N
      fun i hi hC => fits i hi fun hF => hC (by simpa using s hF)]
    exact fits j hj (mem_sdiff.1 hE).2
end MoulinHelped.Adaptive.Wrap
