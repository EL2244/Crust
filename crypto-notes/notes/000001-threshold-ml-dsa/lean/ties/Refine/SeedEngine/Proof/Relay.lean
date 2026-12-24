import Refine.SeedEngine.Proof.Relay.Places
import Refine.SeedEngine.Proof.Relay.Toward
/-! # The claims on the coordinator -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
namespace Relay
variable {P : Plan}

theorem relay_new_spec (W : Words64) (h : Framed P) (rid : Array U8 64#usize) :
    relay.Relay.new P rid ⦃ c => Coordinates P c ⟨bytes rid.val, some 0, fun _ => .none⟩ ⦄ := by
  have M := umax W
  have l := h.lengths.2.2.1
  rw [cap_eq] at l
  unfold relay.Relay.new relay.Relay.new_loop
  dsimp only
  refine spec_bind (Pₘ := fun v => v.val = List.replicate P.publics.val.length .None) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec store.Data) => v.val = List.replicate k .None) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' v hi e I
      have hi : i.val < P.publics.val.length := by simpa using hi
      simp only [relay.Relay.new_loop.body, e, bind_tc_ok]
      exact spec_bind (alloc.vec.Vec.push_spec v _ (by rw [I, List.length_replicate]; omega)) fun z hz =>
        (spec_ok _).2 ⟨_, rfl, by rw [hz, I, List.replicate_succ']⟩
    · intro it it' v e I
      simp only [relay.Relay.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  · exact spec_bind (targets_spec P) fun t ht => spec_bind (Pₘ := fun _ => True) (by
      simp [relay.firm.Desk.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
        core.option.Option.Insts.CoreDefaultDefault.default]) fun _ _ =>
      (spec_ok _).2 ⟨rfl, ht, rfl, ⟨rfl, by simp⟩, ⟨by simp [hv], fun p hp => by simp [hv]⟩, rfl⟩

theorem round_all (W : Words64) (h : Regular P) (hq : PartsOk P) {c : relay.Relay} {x : Coordinator} (hc : Coordinates P c x) (m : Messages) :
    relay.Relay.round c m ⦃ e c' =>
      Matches (fun a b => owned a.val = b) e (coordinateAll P x (owned m.val)).1 ∧ Coordinates P c' (coordinateAll P x (owned m.val)).2 ⦄ := by
  have M := umax W
  have l := h.lengths.2.2.2.2.2.1
  rw [cap_eq] at l
  have lt : c.targets.val.length = (ranks P).length := by rw [ranks_length, ← hc.targets, nats_length]
  have order (d : ∀ r ∈ x.next, m.val.length ≠ (ranks P).length ∨ rounds P + 1 < r ∨ P.run ∧ (r = 0 ∨ r = rounds P + 1)) :
      (ok (.Err .Order, c) : Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort × relay.Relay)) ⦃ e c' =>
      Matches (fun a b => owned a.val = b) e (coordinateAll P x (owned m.val)).1 ∧ Coordinates P c' (coordinateAll P x (owned m.val)).2 ⦄ := by
    have : coordinate P x (owned m.val) = (.error .Order, x) := by
      unfold coordinate
      split
      · rfl
      · exact if_pos (by simpa using d _ ‹_›)
    simp only [coordinateAll, this]
    exact (spec_ok _).2 ⟨rfl, hc⟩
  unfold relay.Relay.round
  step with rounds_spec c.plan as ⟨n, hn⟩
  rw [hc.plan] at hn
  step as ⟨e, he⟩
  simp only [firm.Plan.is_firm, hc.plan ▸ h.kind.1, core.option.Option.is_some, Option.isSome_none, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_ite (fun d => order fun _ _ => .inl (by simpa [nums, lt] using d)) fun d1 => ?_
  have hm : m.val.length = (ranks P).length := by simpa [nums, lt] using d1
  refine spec_ite (fun d => order fun r hr => .inr (.inl ?_)) fun d2 => ?_
  · have := hc.next.1
    rw [Option.mem_def.1 hr] at this
    simp only [nums] at d
    simp at this
    omega
  simp only [nums] at d2
  obtain ⟨r, er⟩ : ∃ r, x.next = some r := by
    have := hc.next.1
    cases e : x.next with
    | none => rw [e] at this; simp at this; omega
    | some r => exact ⟨r, rfl⟩
  have nr : c.next.val = r := by simpa [er] using hc.next.1
  have outside (d : ¬ (1 ≤ r ∧ r ≤ rounds P)) : coordinateAll P x (owned m.val) = coordinate P x (owned m.val) := by
    unfold coordinateAll
    split
    · rename_i e en
      rw [er, Option.some.injEq] at en
      rw [← en, if_neg d, e]
    · rfl
  -- The end of round, for any result that matches.
  have fin (c1 : relay.Relay) (out : core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort) (o : Option (List Bytes)) (g : Bytes) (y : ℕ → Vec)
      (p1 : c1.plan = c.plan) (p2 : c1.targets = c.targets) (p3 : c1.next = c.next) (p6 : c1.bare = c.bare) (p4 : bytes c1.g.val = g) (p5 : Shows P c1.publics.val y)
      (ho : Matches (fun a b => owned a.val = b) out (orElse .Malformed o))
      (e : coordinateAll P x (owned m.val) = (orElse .Malformed o, ⟨g, o.map fun _ => r + 1, y⟩)) :
      (do let b ← core.result.Result.is_ok out
          if b then do
            let i3 ← c1.next + 1#usize
            ok (out, { c1 with next := i3 })
          else ok (out, { c1 with next := core.num.Usize.MAX }) :
        Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort × relay.Relay)) ⦃ e c' =>
      Matches (fun a b => owned a.val = b) e (coordinateAll P x (owned m.val)).1 ∧ Coordinates P c' (coordinateAll P x (owned m.val)).2 ⦄ := by
    rw [e]
    rcases Take.cases ho with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hb⟩
    · simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨rfl, p1.trans hc.plan, p2 ▸ hc.targets, p4, ⟨by simp, by simp⟩, p5, p6.trans hc.tags⟩
    · simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
      have : c1.next.val = r := p3 ▸ nr
      refine spec_bind (Usize.add_spec (x := c1.next) (y := 1#usize) (by simp; omega)) fun z hz => (spec_ok _).2
        ⟨hb, p1.trans hc.plan, p2 ▸ hc.targets, p4, ⟨by simpa [this] using hz, by simp; omega⟩, p5, p6.trans hc.tags⟩
  have first (turn : ¬ ((owned m.val).length ≠ (ranks P).length ∨ rounds P + 1 < r ∨ P.run ∧ (r = 0 ∨ r = rounds P + 1))) : (if c.next = 0#usize then do
        let s ← lift (Array.to_slice (Array.make 1#usize [ program.Ring.K ]))
        let out1 ← relay.Relay.toward c m s Plan.JOIN
        ok (c, out1)
      else do
        let i3 ← Plan.impl.rounds c.plan
        if c.next <= i3 then do
          let (out1, self2) ← relay.Relay.places c m
          ok (self2, out1)
        else do
          let v ← Plan.rings c.plan
          let out1 ← relay.Relay.toward c m (alloc.vec.Vec.deref v) Plan.VERDICT
          ok (c, out1)) ⦃ c1 out => ∃ o g y, c1.plan = c.plan ∧ c1.targets = c.targets ∧ c1.next = c.next ∧ c1.bare = c.bare ∧ bytes c1.g.val = g ∧
            Shows P c1.publics.val y ∧ Matches (fun a b => owned a.val = b) out (orElse .Malformed o) ∧
            coordinateAll P x (owned m.val) = (orElse .Malformed o, ⟨g, o.map fun _ => r + 1, y⟩) ⦄ := by
    refine spec_ite (fun d => ?_) fun d => ?_
    · have r0 : r = 0 := by rw [← nr, d]; rfl
      simp only [lift, bind_tc_ok]
      refine spec_bind (toward_spec W h c m _ _ hc.plan hc.targets hm (by simp [Array.make, CheckRing]) (by simp [Array.make])) fun out ho =>
        (spec_ok _).2 ⟨_, _, _, rfl, rfl, rfl, rfl, hc.g, hc.publics, ho, ?_⟩
      rw [outside (by omega)]
      simp only [coordinate, er, if_neg turn]
      rw [if_neg (by omega), if_pos r0]
      simp [Array.make]
    have r0 : r ≠ 0 := fun z => d (UScalar.eq_of_val_eq (by rw [nr, z]; rfl))
    step with rounds_spec c.plan as ⟨n', hn'⟩
    rw [hc.plan] at hn'
    refine spec_ite (fun d => ?_) fun d => ?_
    · have d : r ≤ rounds P := by simpa [nums, nr, hn'] using d
      step with places_spec W h (by omega) d hq c m (hm.trans ranks_length) hc.plan hc.targets nr hc.publics hc.tags as ⟨out, c1, q⟩
      obtain ⟨q1, q2, q3, q6, q4, q5⟩ := q
      rw [hc.g] at q4 q5
      rcases q5 with ⟨rfl, o1, o2⟩ | ⟨v, rfl, o1, o2, o3⟩
      · refine ⟨none, x.g, _, q1, q2, q3, q6, o2 ▸ hc.g, q4, rfl, ?_⟩
        simp only [coordinateAll, coordinate, er, if_neg turn, if_pos (show 1 ≤ r ∧ r ≤ rounds P by omega), if_neg o1]; rfl
      · refine ⟨some _, _, _, q1, q2, q3, q6, o3, q4, o2, ?_⟩
        simp only [coordinateAll, coordinate, er, if_neg turn, if_pos (show 1 ≤ r ∧ r ≤ rounds P by omega), if_pos o1]; rfl
    · have d : ¬ r ≤ rounds P := by simpa [nums, nr, hn'] using d
      refine spec_bind (rings_spec c.plan) fun v hv => ?_
      rw [hc.plan] at hv
      refine spec_bind (toward_spec W h c m _ _ hc.plan hc.targets hm (by rw [deref_val, hv]; exact fun _ => h.rings_whole)
        (by rw [deref_val, hv]; exact h.rings_le)) fun out ho => (spec_ok _).2 ⟨_, _, _, rfl, rfl, rfl, rfl, hc.g, hc.publics, ho, ?_⟩
      rw [outside (by omega)]
      simp only [coordinate, er, if_neg turn]
      rw [if_neg (by omega), if_neg r0]
      simp [hv]
  have one (a : ℕ) (ha : a ∈ x.next) : a = r := Option.some.inj ((Option.mem_def.1 ha).symm.trans er)
  refine spec_ite (fun run => spec_ite (fun z => order fun a ha => .inr (.inr ⟨hc.plan ▸ run, .inl ?_⟩)) fun z =>
    spec_ite (fun y => order fun a ha => .inr (.inr ⟨hc.plan ▸ run, .inr ?_⟩)) fun y => spec_bind (first ?_) ?_) fun run => spec_bind (first ?_) ?_
  · rw [one a ha, ← nr, z]; rfl
  · rw [one a ha, ← nr, y]; omega
  · simp only [nums] at z y
    simp [hm]; omega
  pick_goal 2
  · rw [hc.plan] at run
    simp [hm, run]; omega
  all_goals
    rintro ⟨c1, out⟩ ⟨o, g, y, p1, p2, p3, p6, p4, p5, ho, e⟩
    exact fin c1 out o g y p1 p2 p3 p6 p4 p5 ho e

theorem round_spec (W : Words64) (h : Plain P) {c : relay.Relay} {x : Coordinator} (hc : Coordinates P c x) (m : Messages) :
    relay.Relay.round c m ⦃ e c' =>
      Matches (fun a b => owned a.val = b) e (coordinate P x (owned m.val)).1 ∧ Coordinates P c' (coordinate P x (owned m.val)).2 ⦄ :=
  all_plain h ▸ round_all W h h.partsOk hc m

theorem ended_spec (W : Words64) (h : Framed P) {c : relay.Relay} {x : Coordinator} (hc : Coordinates P c x) :
    relay.Relay.ended c ⦃ b => (b = true ↔ x.next = some (rounds P + 2)) ⦄ := by
  have M := umax W
  have l := h.lengths.2.2.2.2.2.1
  rw [cap_eq] at l
  unfold relay.Relay.ended
  step with rounds_spec c.plan as ⟨n, hn⟩
  rw [hc.plan] at hn
  refine spec_bind (Usize.add_spec (x := n) (y := 2#usize) (by simp; omega)) fun z hz => (spec_ok _).2 ?_
  have := hc.next.1
  simp only [decide_eq_true_eq, nums] at hz ⊢
  cases e : x.next <;> simp [e] at this ⊢ <;> omega
theorem _root_.Refine.SeedEngine.Batch.IsVec.asWide {m planes count ring d v} (h : IsVec m planes ring count d v) {l : Slice U64}
    (e : l.val = wideOf d) : AsWide m planes count v ring l := by
  cases d <;> cases v <;> first | exact h.elim | skip
  all_goals first
    | (obtain ⟨⟨n, rfl, -⟩, a, b, c⟩ := h; first | exact ⟨e ▸ a, e ▸ b, e ▸ c⟩ | exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
    | (obtain ⟨rfl, -, b, c⟩ := h; first | exact ⟨e ▸ b, e ▸ c⟩ | exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
    | (obtain ⟨rfl, -⟩ := h; exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
    | (cases ring <;> exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
theorem getters_spec {c : relay.Relay} {x : Coordinator} (hc : Coordinates P c x) (p : Public) (hp : p.val < P.publics.val.length) :
    relay.Relay.public_residues c p ⦃ AsResidues (x.publics p.val) ⦄ ∧
      relay.Relay.public_bits c p ⦃ l => if (shown P p.val).ring = .Bit ∧ (x.publics p.val).There then
        Planes (deg P) 1 (shown P p.val).count.val l.val (x.publics p.val).ks else l.val = [] ⦄ ∧
      relay.Relay.public_wide c p ⦃ AsWide (deg P) 1 (shown P p.val).count.val (x.publics p.val) (shown P p.val).ring ⦄ := by
  have is := hc.publics.any hp
  refine ⟨spec_bind (cell_spec c.publics p (hc.publics.1 ▸ hp)) ?_, spec_bind (cell_spec c.publics p (hc.publics.1 ▸ hp)) ?_,
    spec_bind (cell_spec c.publics p (hc.publics.1 ▸ hp)) ?_⟩ <;> rintro _ rfl
  · exact spec_mono (residues_spec _) fun l hl => is.asResidues hl
  all_goals rcases is.symm with ⟨k, a, e, -, e'⟩ | is
  · refine spec_mono (words_spec _) fun l hl => ?_
    rw [if_neg (by simp [k.2]), hl, e]
    rfl
  · refine spec_mono (words_spec _) fun l hl => ?_
    rw [hl]
    split
    · rename_i b
      exact (b.1 ▸ is).wordsOf b.2
    · rename_i b
      generalize c.publics.val[p.val]! = d, x.publics p.val = v at is b
      cases d <;> first | rfl | skip
      cases v <;> first | exact is.elim | exact (b ⟨is.1, nofun⟩).elim
  · refine spec_mono (wide_spec _) fun l hl => ?_
    rw [e] at hl
    rw [k.2, e']
    exact ⟨by rw [hl]; exact nofun, by rw [hl]; rfl⟩
  · exact spec_mono (wide_spec _) fun l hl => is.asWide hl
end Relay

theorem opens_holds : Opens := Relay.opens_holds
theorem oneChain_holds : OneChain := Relay.oneChain_holds
theorem relays_holds : Relays := fun W _ h => ⟨Relay.relay_new_spec W h, fun _ _ hc => ⟨Relay.round_spec W h hc, Relay.ended_spec W h hc,
  (spec_ok _).2 hc.plan, (spec_ok _).2 hc.g, Relay.getters_spec hc⟩⟩
theorem relaysParts_holds : RelaysParts := fun W _ h hq hs => ⟨Relay.relay_new_spec W h, fun _ _ hc => Relay.all_parts hs ▸ Relay.round_all W h hq hc,
  fun _ g _ h1 h2 hp _ hv => Relay.seen_total h h1 h2 g hp hv, fun pl => Relay.all_parts hs ▸ Relay.all_plain pl⟩
theorem sizesParts_holds : SizesParts := fun W P h hq r h1 h2 =>
  ⟨spec_mono (parts_in_spec W P r h (fun p hp d => (hq p hp d).2.2.1) h1 h2) fun _ e => e.1, fun _ hp => Relay.unseen_at h hq h1 h2 hp,
    fun pl => unseenSets_plain P pl h1 h2, fun v hv => ⟨fun _ hp => stepSeen_spec W _ v (h.sized hp) hv,
      seen_spec W P r v h (fun p hp d => (hq p hp d).2.2.1) h1 h2 hv⟩⟩

end Refine.SeedEngine.Batch.Proof
