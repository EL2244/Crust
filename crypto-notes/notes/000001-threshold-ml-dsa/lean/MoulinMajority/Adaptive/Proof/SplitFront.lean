import MoulinMajority.Adaptive.Proof.SplitFrontBase
import MoulinMajority.Adaptive.Static.Proof.Simulation.FrontMove
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandAll
/-! # The ledger and the state before the commit point -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {z z' : Stand G} {l : Ledger G} {I : SessionId G} {w : World G} {s : State G}

/-- The ledger holds what the runs before the commit point give. -/
structure Front (z : Stand G) (l : Ledger G) : Prop where
  tidy : z.Tidy
  cm : l.cm = z.w.committed.map (·.1)
  zero : ∀ y ∈ z.w.committed, y.2 = 0
  seats : ∀ I ∈ l.cm, ¬ I.1 matches .batch .. → ∃ a ∈ z.w.runs, ∃ κ, a.result = some κ ∧ a.transcript.sid = some I ∧
    l.L I = a.transcript.past.length ∧ ∀ j ∈ (I.1.parties ∪ I.1.receivers) \ z.fallen, l.E I j = κ.out j (hold z I j)
  link : ∀ a ∈ z.s.runs, a.transcript.past ≠ [] ∧ (¬ a.transcript.task matches .batch .. →
    ∃ b ∈ z.w.runs, b.party = a.party ∧ b.transcript.sid = a.transcript.sid ∧ b.result.isSome)
  holds : ∀ a ∈ z.w.runs, (z.s.share a.transcript.task a.party).isSome
theorem front_init : Front (Stand.init : Stand G) Ledger.init := ⟨Stand.tidy_init, rfl, nofun, nofun, nofun, nofun⟩

theorem plain_of {t : Task G} (h : ¬ t matches .batch ..) : t.slots = 0 := by cases t <;> first | rfl | simp at h
theorem honest_of {t : Task G} {j} (h : j ∈ (t.parties ∪ t.receivers) \ z.fallen) : j ∈ @Task.honest (Bad.of z.fallen) G t := by
  unfold Task.honest; rwa [corrupt_of]
theorem hand_sent {S key ρ} (i : Party G) (γ : List (Got G)) : (((Task.reshare S key ρ).plan.party (.reshare S key ρ) i).sent γ).length ≤ 3 ∨
    (Task.reshare S key ρ : Task G).receivers = ∅ := by
  let _ := Bad.of (G := G) ∅
  by_cases h : (Task.reshare S key ρ : Task G).receivers = ∅
  · exact .inr h
  have e : (Task.reshare S key ρ : Task G).slots = 0 := rfl
  refine .inl ?_
  rcases γ with _ | ⟨_, _ | ⟨_, _ | ⟨_, γ⟩⟩⟩ <;>
    simp [Plan.party, e, h, exchange, PartySteps.bind_eq, PartySteps.bind, show ∀ x : PrepResult G, (pure x : PreCommit G _) = .done x from fun _ => rfl]
theorem Front.seats_step (hG : G.Fit) (F : Front z l) (st : z.Steps { z with w := w, s := s }) : ∀ I ∈ l.cm, ¬ I.1 matches .batch .. →
    ∃ a ∈ w.runs, ∃ κ, a.result = some κ ∧ a.transcript.sid = some I ∧ l.L I = a.transcript.past.length ∧
      ∀ j ∈ (I.1.parties ∪ I.1.receivers) \ z.fallen, l.E I j = κ.out j (hold { z with w := w, s := s } I j) := by
  let _ := Bad.of z.fallen
  intro I hI nb
  obtain ⟨a, ha, κ, kept, sid, len, E⟩ := F.seats I hI nb
  refine ⟨a, kept_grows F.tidy.tidy (F.tidy.grows st) ha (by rw [kept]; rfl), κ, kept, sid, len, fun j hj => ?_⟩
  rw [E j hj, hold_eq sid, hold_eq sid]
  rw [front_task sid] at nb hj
  exact congrArg _ (holds_grows (F.tidy.ok hG) F.tidy.tidy (F.tidy.step st).tidy (F.tidy.grows st) ha kept (plain_of nb) (honest_of hj)).symm
theorem Front.link_step (F : Front z l) (st : z.Steps { z with w := w, s := s }) {a b : OnlineRun G} (ha : a ∈ z.s.runs) (h : From a b) :
    b.transcript.past ≠ [] ∧ (¬ b.transcript.task matches .batch .. →
      ∃ x ∈ w.runs, x.party = b.party ∧ x.transcript.sid = b.transcript.sid ∧ x.result.isSome) := by
  let _ := Bad.of z.fallen
  obtain ⟨ne, k⟩ := F.link a ha
  refine ⟨fun e => ne (List.eq_nil_of_suffix_nil (e ▸ h.2.2)), fun nb => ?_⟩
  obtain ⟨x, hx, p, sid, kept⟩ := k (h.2.1 ▸ nb)
  exact ⟨x, kept_grows F.tidy.tidy (F.tidy.grows st) hx kept, p.trans h.1.symm, sid.trans (rid_of_suffix h.2.1 h.2.2 ne).symm, kept⟩
theorem Front.quiet (hG : G.Fit) (F : Front z l) (st : z.Steps { z with w := w }) (e : w.committed = z.w.committed)
    (holds : ∀ a ∈ w.runs, (z.s.share a.transcript.task a.party).isSome) : Front { z with w := w } l :=
  ⟨F.tidy.step st, e ▸ F.cm, e ▸ F.zero, F.seats_step (z := z) (s := z.s) hG st, fun a ha => F.link_step (z := z) (s := z.s) st ha (.refl a), holds⟩
theorem Front.late (F : Front z l) {o} (sub : z.s.stored ⊆ s.stored) (runs : ∀ b ∈ s.runs, ∃ a ∈ z.s.runs, From a b) :
    Front { z with s := s, opened := o } l :=
  ⟨⟨F.tidy.1, F.tidy.2, F.tidy.3, F.tidy.4⟩, F.cm, F.zero, F.seats,
    fun b hb => let ⟨_, ha, h⟩ := runs b hb; F.link_step (w := z.w) (s := s) ⟨rfl, @World.StepF.same G (Bad.of z.fallen) _ _⟩ ha h, fun a ha => share_mono sub (F.holds a ha)⟩
theorem Front.fall (F : Front z l) {j} (may : z.May j) : Front (z.without j) l := by
  refine ⟨F.tidy.without may, F.cm, F.zero, fun I hI nb => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha, κ, kept, sid, len, E⟩ := F.seats I hI nb
    refine ⟨z.leave j a, List.mem_map_of_mem ha, κ, kept, sid, len, fun i hi => ?_⟩
    rw [Stand.fallen_without] at hi
    rw [E i (mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, fun x => (mem_sdiff.1 hi).2 (mem_insert_of_mem x)⟩), hold_eq sid, hold_eq sid, without_holds]
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨ne, k⟩ := F.link b hb
    split_ifs <;> exact ⟨ne, fun nb => let ⟨x, hx, h⟩ := k nb; ⟨z.leave j x, List.mem_map_of_mem hx, h⟩⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact F.holds b hb
theorem Front.holds_set (F : Front z l) {c a b} (ha : z.w.runs[c]? = some a) (p : b.party = a.party) (t : b.transcript.task = a.transcript.task) :
    ∀ x ∈ z.w.runs.set c b, (z.s.share x.transcript.task x.party).isSome := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  exacts [F.holds x hx, p ▸ t ▸ F.holds a (List.mem_of_getElem? ha)]

theorem after_plain {d : Transcript G} (h : ¬ d.task matches .batch ..) : d.afterCommit = d := if_pos (plain_of h)
theorem after_ne {d : Transcript G} (h : d.past ≠ []) : d.afterCommit.past ≠ [] := by
  unfold Transcript.afterCommit; split_ifs
  · exact h
  · simp
theorem after_batch {d : Transcript G} (h : d.task matches .batch ..) : d.afterCommit.task matches .batch .. := by
  unfold Transcript.afterCommit; split_ifs
  · exact h
  · obtain ⟨t, past⟩ := d
    rcases t with _ | ⟨S, key, K, _ | k, n⟩ | _ <;> first | rfl | simp at h
/-- A pass of the commit point by run a, which stands as b after the move. -/
theorem Front.pass (hG : G.Fit) (F : Front z l) {c a b κ u} {w₁ : World G} (ha : z.w.runs[c]? = some a) (wait : a.wait.isSome)
    (runs : w₁.runs = z.w.runs.set c b) (com : w₁.committed = z.w.committed) (p : b.party = a.party) (t : b.transcript.task = a.transcript.task)
    (len : b.transcript.past.length = a.transcript.past.length + 1) (kept : b.result = some κ) (sid : b.transcript.sid = some I)
    (hz : z' = { z with w := passed w₁ I, s := (enterOf g (@World.entryAt (Bad.of z.fallen) G (passed w₁ I) I b κ) z.s u).2 })
    (st : z.Steps z') (sub : z.s.stored ⊆ z'.s.stored) : ∃ l', Front z' l' ∧ Turn g z l z' l' := by
  let _ := Bad.of z.fallen
  subst hz
  have T := F.tidy.step st
  have ok := F.tidy.ok hG
  have er : (passed w₁ I).runs = z.w.runs.set c b := by rw [← runs, passed]; split_ifs <;> rfl
  have hb : b ∈ (passed w₁ I).runs := er ▸ List.mem_set (List.getElem?_eq_some_iff.1 ha).1 _
  obtain ⟨c', -, f⟩ := Fallen.fine_of_mem T.tidy hb
  have et := front_task sid
  have ne : b.transcript.past ≠ [] := List.ne_nil_of_length_pos (by omega)
  have up : b.party ∉ z.fallen := fun x => by
    rw [F.tidy.idle a (List.mem_of_getElem? ha) (by rw [corrupt_of, ← p]; exact x)] at wait; cases wait
  have held := F.holds_set ha p t
  generalize he : (passed w₁ I).entryAt I b κ = e at st sub T ⊢
  have ep : e.party = b.party := he ▸ rfl
  have ed : e.transcript = b.transcript.afterCommit := he ▸ rfl
  have link : ∀ x ∈ (enterOf g e z.s u).2.runs, x.transcript.past ≠ [] ∧ (¬ x.transcript.task matches .batch .. →
      ∃ y ∈ (passed w₁ I).runs, y.party = x.party ∧ y.transcript.sid = x.transcript.sid ∧ y.result.isSome) := fun x hx => by
    rcases enter_runs e u x hx with ⟨y, hy, h⟩ | ⟨h, h'⟩
    · exact F.link_step st hy h
    · rw [h', ed]
      refine ⟨after_ne ne, fun nb => ⟨b, hb, (h.trans ep).symm, ?_, by rw [kept]; rfl⟩⟩
      rw [after_plain fun x => nb (after_batch x)]
  obtain ⟨l', F', grown⟩ : ∃ l', Front { z with w := passed w₁ I, s := (enterOf g e z.s u).2 } l' ∧
      Grown z l { z with w := passed w₁ I, s := (enterOf g e z.s u).2 } l' := by
    have holds (x) (hx : x ∈ (passed w₁ I).runs) := share_mono sub (held x (er ▸ hx))
    by_cases old : (w₁.committed.lookup I).isSome
    · have ec : (passed w₁ I).committed = z.w.committed := by rw [passed, if_pos old, com]
      exact ⟨l, ⟨T, ec ▸ F.cm, ec ▸ F.zero, F.seats_step (z := z) hG st, link, holds⟩, .inl rfl⟩
    have ec : (passed w₁ I).committed = z.w.committed ++ [(I, 0)] := by rw [passed, if_neg old, ← com]; rfl
    have new : I ∉ l.cm := by rw [F.cm, ← com, ← Hand.lookup_isSome]; exact old
    refine ⟨⟨l.cm ++ [I], update l.E I fun j => κ.out j (hold { z with w := passed w₁ I, s := (enterOf g e z.s u).2 } I j),
      update l.L I b.transcript.past.length⟩, ⟨T, ?_, fun y hy => ?_, fun J hJ nb => ?_, link, holds⟩,
      .inr ⟨I, new, rfl, fun J h => ⟨update_of_ne h .., update_of_ne h ..⟩, et ▸ f.task.1, fun mk clean => ?_, fun j hj => ?_⟩⟩
    · simp only [ec, F.cm, List.map_append, List.map_cons, List.map_nil]
    · rcases List.mem_append.1 (ec ▸ hy) with h | h
      exacts [F.zero y h, by rw [List.mem_singleton.1 h]]
    · rcases List.mem_append.1 hJ with h | h
      · have n : J ≠ I := fun x => new (x ▸ h)
        simp only [update_of_ne n]; exact F.seats_step (z := z) hG st J h nb
      · rw [List.mem_singleton.1 h]
        exact ⟨b, hb, κ, kept, sid, update_self .., fun j _ => by simp only [update_self]⟩
    · have nb : ¬ b.transcript.task matches .batch .. := by rw [← et]; revert mk; cases I.1 <;> simp
      have none : b.transcript.task.receivers = ∅ := by rw [← et]; revert mk; cases I.1 <;> simp [Task.receivers]
      have sound : (passed w₁ I).Sound Task.plan b.transcript := not_not.1 fun x => clean
        ⟨by simp [ec], (I, 0), by simp [ec], b, hb, sid, by rw [kept]; rfl, x⟩
      obtain ⟨v, hv⟩ := T.tidy.outs_curve ok hG.fitting hb kept none sound
      refine ⟨v, fun j hj x _ => ?_⟩
      simp only [update_self]
      rw [hold_eq sid, et]
      refine (congrFun (hv j (by rw [Task.keepers_plain (plain_of nb), corrupt_of, ← et]; exact hj)) x).trans ?_
      simp [curve, Finset.sum_apply]
    · obtain ⟨x, m⟩ := T.tidy.locked ok hb kept (honest_of (z := z) (mem_sdiff.2 ⟨mem_union_left _ (et ▸ (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩))
      obtain ⟨hx, px, -, -⟩ := mate_spec m.mate
      have := held x (er ▸ hx)
      rwa [mate_task m.mate, px, ← et] at this
  refine ⟨l', F', .enter _ _ e u rfl grown ⟨ep ▸ up, ?_⟩ rfl⟩
  by_cases nb : b.transcript.task matches .batch ..
  · exact .inl (ed ▸ after_batch nb)
  rw [after_plain nb] at ed
  have mem : I ∈ (passed w₁ I).committed.map (·.1) := (T.tidy.passed.2 I).2 ⟨b, hb, sid, by rw [kept]; rfl⟩
  obtain ⟨v, hv, look⟩ := lookup_idxOf mem
  obtain ⟨a₀, h₀, κ₀, kept₀, sid₀, len₀, E⟩ := F'.seats I (F'.cm ▸ mem) (et ▸ nb)
  obtain ⟨rfl, -, tail⟩ := T.tidy.same_pass ok hb kept h₀ kept₀ (sid₀.trans sid.symm)
  have same : b.transcript.past.length = l'.L I := by
    have := congrArg List.length tail
    have := List.length_pos_iff.2 (Transcript.rid_isSome.1 (by rw [sid₀]; rfl) : a₀.transcript.past ≠ [])
    simp only [List.length_tail] at *
    omega
  have seat : b.party ∈ I.1.parties ∪ I.1.receivers := et ▸ f.task.2
  refine .inr ⟨I, ed ▸ sid, ?_, ?_, ed ▸ same, fun hand => ?_, ep ▸ seat, fun x hx => ?_, fun x hx px sx => ?_⟩
  · rw [F'.cm, List.getElem?_map, ← he]
    exact congrArg (Option.map (·.1)) hv
  · rw [Ledger.of, F'.cm, ← List.map_take, List.countP_map, ← he]
    exact List.countP_congr fun y _ => by dsimp only [Function.comp]; generalize y.1.1 = t; cases t <;> rfl
  · obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, b.transcript.task = .reshare S key ρ := by rw [← et]; revert hand; cases I.1 <;> simp
    have long := (Fallen.kept_long ok f kept).1
    have sent := congrArg List.length f.sent
    have okb := f.task.1
    rw [ht] at okb
    have short := (hand_sent (S := S) (key := key) (ρ := ρ) b.party b.transcript.gots).resolve_right okb.2.2.2.2.2.ne_empty
    have := f.length
    simp only [List.length_map, List.length_reverse, steps, ht] at sent
    omega
  · rw [ep, E b.party (mem_sdiff.2 ⟨seat, up⟩), hold_eq sid, ← he]
    have zero : v = 0 := F'.zero _ (List.mem_of_getElem? hv)
    simp only [World.entryAt, look, zero, Option.getD_some, Pi.add_apply, Pi.zero_apply, add_zero, Pi.single_eq_of_ne hx, World.holds]
    rw [show World.peerRun (passed w₁ I) b.transcript b.party = some b from (f.mate ne).1]
    rfl
  · obtain ⟨y, hy, py, sy, ky⟩ := (F.link x hx).2 (by rw [← front_task sx, et]; exact nb)
    have hy' := kept_grows F.tidy.tidy (F.tidy.grows st) hy ky
    obtain rfl : y = b := named_unique T.tidy.named hy' hb (py.trans (px.trans ep)) (by rw [sy, sx]; rfl) (sy.trans (sx.trans sid.symm))
    obtain ⟨n, hn, fy⟩ := Fallen.fine_of_mem F.tidy.tidy hy
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 ne)
    have n1 := (fy.nonce r hr).1
    have n2 := ((T.tidy.runs c y (by rw [show World.runs _ = _ from er]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1)).nonce r hr).1
    obtain rfl : n = c := Sum.inl.inj (n1.symm.trans n2)
    obtain rfl := Option.some.inj (hn.symm.trans ha)
    omega
theorem Front.step (hG : G.Fit) (F : Front z l) (h : Went g z z') : ∃ l', Front z' l' ∧ Turn g z l z' l' := by
  let _ := Bad.of z.fallen
  have sub := h.stored
  cases h with
  | same => exact ⟨l, F, .quiet _ rfl rfl⟩
  | fall j may => exact ⟨l, F.fall may, .fall j may⟩
  | start j t h =>
    refine ⟨l, F.quiet hG ⟨rfl, .begun h.1 (by rw [corrupt_of]; exact h.2.1) h.2.2.1⟩ rfl fun a ha => ?_, .quiet _ rfl rfl⟩
    rcases List.mem_append.1 ha with x | x
    exacts [F.holds a x, by rw [List.mem_singleton.1 x]; exact h.2.2.2]
  | stop c a ha => exact ⟨l, F.quiet hG ⟨rfl, .quiet ha⟩ rfl (F.holds_set ha rfl rfl), .quiet _ rfl rfl⟩
  | next c r p => exact ⟨l, F.late sub (next_runs c r p), .next c r p⟩
  | sign c ts msg => exact ⟨l, F.late sub (open_runs c ts msg), .sign c ts msg⟩
  | reply c r p a k w v y ha hk hw hv hy =>
    have st := reply_steps ha hk hw hv hy
    obtain ⟨runs, com⟩ := draw_keeps hw
    obtain ⟨-, -, ⟨w', b, e, ec, er, pb, tb⟩ | ⟨κ, I, u, sid, e⟩⟩ := landed_form hy (List.cons_ne_nil _ _)
    · rw [e] at st ⊢
      exact ⟨l, F.quiet hG st (ec.trans com) (by rw [er, runs]; exact F.holds_set ha pb (by rw [tb]; rfl)), .quiet _ rfl rfl⟩
    · exact F.pass (b := { heard a r (z.names c p) v with result := some κ })
        (w₁ := { w with runs := w.runs.set c { heard a r (z.names c p) v with result := some κ } })
        hG ha (hears_wait ha hk) (by rw [← runs]) com rfl rfl rfl rfl sid e st sub
theorem Front.outs (hG : G.Fit) (F : Front z l) (hI : I ∈ l.cm) {S key ρ} (ht : I.1 = .reshare S key ρ) {j} (hj : j ∈ (S ∪ G.members ρ) \ z.fallen) :
    l.E I j = outs z I j ∧ ∃ b ∈ z.w.runs, b.party = j ∧ b.transcript.sid = some I := by
  let _ := Bad.of z.fallen
  obtain ⟨a, ha, κ, kept, sid, -, E⟩ := F.seats I hI (by simp [ht])
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem F.tidy.tidy ha
  have et := front_task sid
  have hj' : j ∈ (I.1.parties ∪ I.1.receivers) \ z.fallen := by rw [ht]; exact hj
  have ok := f.task.1
  rw [← et, ht] at ok
  have e := (stage_kept ((member_done (by rw [← et, ht]; rfl)).1 ((f.kept κ).1 kept))).2 (by rw [← et, ht]; exact ok.2.2.2.2.2.ne_empty)
  obtain ⟨b, m⟩ := F.tidy.tidy.locked (F.tidy.ok hG) ha kept (honest_of (et ▸ hj'))
  obtain ⟨hb, p, -, er⟩ := mate_spec m.mate
  exact ⟨by rw [E j hj', e, Apart.outs, et], b, hb, p, er.trans sid⟩
theorem Front.place (F : Front z l) (hI : I ∈ l.cm) : ∃ k < G.maxRuns, sessionAt z.w k = some I := by
  let _ := Bad.of z.fallen
  have T := F.tidy.tidy
  obtain ⟨a, ha, sid, -⟩ := (T.passed.2 I).1 (F.cm ▸ hI)
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem T ha
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (f.mate (Transcript.rid_isSome.1 (by rw [sid]; rfl))).2
  simp only [World.index, sid, Option.bind_some] at hk
  obtain ⟨lt, e, -⟩ := List.idxOf?_eq_some_iff.1 hk
  refine ⟨k, ?_, by rw [sessionAt, List.getElem?_eq_getElem lt, e]⟩
  simp only [List.length_map, List.length_reverse] at lt
  exact lt.trans_le (T.count.2.trans (List.countP_le_length.trans T.count.1))
end MoulinMajority.Adaptive.Apart
