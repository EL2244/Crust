import Refine.ChainRelay.Proof.TallySteps
/-! Announcements that leave and answers keep the counts. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf} {E : List Event} {an ak : ℕ → ℕ} {out : List Action} {B : List Bill} {s t : State} {now : ℕ}

theorem cut_heard {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} (h : cut C now x m heard = some k) :
    cut C now x m [] = some { k with heard := [] } ∧ k.first = now ∧ Tagged 0x80 k.digest k.announce := by
  simp only [cut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨body, copied⟩, h1, frame, h2, sh, h3, u, h4, h5⟩ := h
  obtain rfl := Option.some.inj h5
  refine ⟨⟨_, h1, frame, h2, sh, h3, u, h4, rfl⟩, rfl, ?_⟩
  simp only [Tagged, Message.encode, List.isPrefixOf_iff_prefix, List.cons_append, List.append_assoc]
  exact List.cons_prefix_cons.2 ⟨rfl, List.prefix_append ..⟩

theorem Good.announce (g : Good C E an ak out B s) {k : Kept} (hk : Known C E k) {rest : List Kept} (hr : rest ⊆ s.kept) :
    Good C E an ak out B (announce C { s with kept := rest } now k) := by
  refine Good.quiet ?_ (quiet_expire _)
  have e : ∀ f : Action → Bool, (out ++ (s.actions ++ [Action.broadcast k.announce])).countP f =
      (out ++ s.actions).countP f + if f (.broadcast k.announce) then 1 else 0 := fun f => by
    rw [← List.append_assoc, List.countP_append, List.countP_singleton]
  refine { g with fills := fun p d hd => ?_, asks := fun p => ?_, replies := fun p => ?_, short := fun n hn p a ha ht => ?_,
                  kept := fun y hy => ?_, sent := ?_, credit := fun share len a b => ⟨(g.credit share len a b).1, ?_⟩ }
  · have := g.fills p d hd
    simp only [e, Action.sendsTo, Action.announces]
    by_cases c : k.digest = d
    · have : spare (rest ++ [{ k with last := now, taken := [] }]) p d ≤ 1 := by unfold spare; split <;> omega
      simp only [← c, hk.2.1, if_true] at *; simp only [Bool.false_eq_true, if_false]; omega
    · have : spare (rest ++ [{ k with last := now, taken := [] }]) p d ≤ spare s.kept p d := spare_le fun y hy a b => by
        rcases List.mem_append.1 hy with hy | hy
        · exact ⟨y, hr hy, a, b⟩
        · cases List.mem_singleton.1 hy; exact absurd a c
      simp only [Bool.false_eq_true, if_false]; omega
  · simpa [pot, Tally.asks, Action.sendsTo] using g.asks p
  · simpa only [Tally.replies, e, Action.sendsTo, Bool.false_eq_true, if_false, Nat.add_zero] using g.replies p
  · exact g.short n hn p a (by simpa using ha) ht
  · rcases List.mem_append.1 hy with hy | hy
    · exact g.kept y (hr hy)
    · cases List.mem_singleton.1 hy; exact hk
  · show (out ++ (s.actions ++ _)).filter _ = _
    rw [← List.append_assoc, List.filter_append, g.sent]; simp [isFill]
  · have := (g.credit share len a b).2
    obtain ⟨⟨m, j, h1, -, h2⟩, h3, -⟩ := hk
    have : share * k.length ≤ share * len := Nat.mul_le_mul_left _ (h2 ▸ b _ m j h1)
    simp only [e, Action.announces, tagged_nil h3, if_true, a, Option.getD_some, plus, Nat.mul_add, Nat.mul_one]
    omega

theorem Good.broadcast (g : Good C E an ak out B s) {m : Bytes} (he : .broadcast now m ∈ E) :
    Good C E an ak out B (broadcast C s now m).2 := by
  rcases broadcast_cases (C := C) (now := now) s m with q | ⟨t, k, rest, q, hr, e, c⟩
  · exact g.quiet q
  · rw [e]
    refine (g.quiet q).announce ?_ hr
    rcases c with ⟨j, hj, rfl⟩ | ⟨x, hx, c⟩
    · exact (g.quiet q).kept j hj
    · obtain ⟨a, b, d⟩ := cut_heard c
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -, -, h2⟩ := cut_some c
      refine ⟨⟨m, { k with heard := [] }, b.symm ▸ (⟨he, x, hx, a⟩ : Sent C E now m _), rfl, rfl⟩, d, fun p hp => ?_⟩
      rw [h2, announcers] at hp
      cases hy : s.wants.find? (·.slot = x.slot) with
      | none => simp [hy] at hp
      | some y =>
        simp only [hy, Option.map_some, Option.getD_some] at hp
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
        have := (g.named _ (List.mem_flatMap.2 ⟨y, List.mem_of_find?_eq_some hy, List.mem_map.2 ⟨o, ho, rfl⟩⟩)).2.2
        have hs : y.slot = x.slot := by simpa using List.find?_some hy
        rwa [h1, ← hs]

theorem price_le {k : Kept} (ok : k.Ok C) (hk : Known C E k) (p : ℕ) :
    price C k p ≤ ((List.range C.n).countP fun q => q ≠ p ∧ E.any (·.names C q k.slot)) - C.faults := by
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := ok
  refine Nat.sub_le_sub_right ?_ _
  rw [List.countP_eq_length_filter]
  refine le_trans ?_ (List.subperm_of_subset (h1.erase p) fun q hq => ?_).length_le
  · rw [List.length_erase]; split <;> omega
  · obtain ⟨a, b⟩ := h1.mem_erase_iff.1 hq
    exact List.mem_filter.2 ⟨List.mem_range.2 (h2 q b), decide_eq_true ⟨a, hk.2.2 q b⟩⟩
theorem tagged_fill {d x y : Bytes} (h : d.length = x.length) (t : Tagged 0x82 d (Message.fill x y).encode) : x = d := by
  simp only [Tagged, Message.encode, List.isPrefixOf_iff_prefix, List.cons_append, List.cons_prefix_cons] at t
  exact (List.prefix_of_prefix_length_le (List.prefix_append x y) t.2 h.ge).eq_of_length h.symm
theorem mark_le (ok : Ok C s) (p : ℕ) : (s.peer p).mark ≤ s.earned :=
  forall_getD (P := fun y : Peer => y.mark ≤ s.earned) ok.marks (Nat.zero_le _) p

theorem paid_snoc (B : List Bill) (b : Option Bill) (p : ℕ) :
    paid (B ++ b.toList) p = paid B p + (b.map fun b => if b.peer = p ∧ b.paid then b.amount else 0).getD 0 := by
  cases b with
  | none => simp
  | some b => simp only [paid, Option.toList_some, List.filter_append, List.map_append, List.sum_append, List.filter_cons,
      decide_eq_true_eq, Option.map_some, Option.getD_some]; split <;> simp

theorem cycle_rises {a c T : ℕ} (h : min (a + 1) T ≤ c) (x : ℕ) :
    (a < max c x ∨ T ≤ max c x) ∧ min (a + 1) T ≤ min (max c x + 1) T := by omega

theorem Good.answer (g : Good C E an ak out B s) (ok : Ok C s) {i : ℕ} (hi : i < s.waiting.length)
    (hr : (s.ask i).ready ≤ now) : Good C E an ak out (B ++ (bill C s now i).toList) (answer C s now i) := by
  have hx : s.ask i ∈ s.waiting := ask_mem s hi ▸ List.getElem_mem hi
  obtain ⟨hp, -, hd⟩ := ok.waiting _ hx
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := answer_fields (C := C) (now := now) s i hp
  have gone := fun f => countP_eraseIdx f s.waiting hi
  simp only [← ask_mem s hi] at gone
  generalize Spec.answer C s now i = t at *
  have e : ∀ f : Action → Bool, (out ++ t.actions).countP f = (out ++ s.actions).countP f + if f (.send (s.ask i).peer
      (((bill C s now i).map (·.message)).getD (Message.refuse (s.ask i).digest).encode)) then 1 else 0 := fun f => by
    rw [e1, ← List.append_assoc, List.countP_append, List.countP_singleton]
  have form : (bill C s now i = none ∧ ∀ k ∈ keptFor s (s.ask i), ¬sends C s k (s.ask i).peer ((s.ask i).missing.count true) (s.ask i).toss) ∨
      ∃ k, keptFor s (s.ask i) = some k ∧ sends C s k (s.ask i).peer ((s.ask i).missing.count true) (s.ask i).toss ∧
        bill C s now i = some ⟨now, (s.ask i).peer, k.slot, (s.ask i).digest,
          (Message.fill (s.ask i).digest (k.fill (s.ask i).missing)).encode, price C k (s.ask i).peer,
          (s.ask i).missing.count true * k.part * price C k (s.ask i).peer,
          pays C s k (s.ask i).peer ((s.ask i).missing.count true), k.repeated, cycleOf C s (s.ask i).peer⟩ := by
    unfold bill; dsimp only
    cases keptFor s (s.ask i) with
    | none => simp
    | some k => by_cases c : sends C s k (s.ask i).peer ((s.ask i).missing.count true) (s.ask i).toss <;> simp [Option.filter, c]
  unfold purseAfter at e6
  dsimp only at e6
  generalize s.ask i = x at *
  have r1 := fun d l => tagged_ne (a := 0x81) (b := 0x83) (by decide) d l
  have r2 := fun d l => tagged_ne (a := 0x82) (b := 0x83) (by decide) d l
  have f1 := fun d l => tagged_ne (a := 0x81) (b := 0x82) (by decide) d l
  have f3 := fun d l => tagged_ne (a := 0x83) (b := 0x82) (by decide) d l
  have noask : Tagged 0x81 [] (((bill C s now i).map (·.message)).getD (Message.refuse x.digest).encode) = false := by
    rcases form with ⟨c, -⟩ | ⟨k, -, -, c⟩ <;> simp [c, Message.encode, r1, f1]
  have pu : ∀ q, (t.peer q).credit = (purse (t.peer q)).1 ∧ (t.peer q).mark = (purse (t.peer q)).2.1 ∧
      (t.peer q).cycle = (purse (t.peer q)).2.2 := fun _ => ⟨rfl, rfl, rfl⟩
  refine ⟨fun q d hq => ?_, fun q => ?_, fun q => ?_, e4 ▸ g.named, fun n hn q a ha ht => ?_, e3 ▸ g.kept,
    fun w hw => g.waits w ((List.eraseIdx_sublist ..).subset (e2 ▸ hw)), ?_, fun b hb => ?_, ⟨?_, fun b hb => ?_⟩,
    fun share len a1 a2 => ⟨fun q => ?_, ?_⟩⟩
  · have := g.fills q d hq
    have := gone fun w => decide (w.peer = q ∧ w.digest = d)
    rw [e, e, e2, e3]
    simp only [Action.announces, Action.sendsTo, decide_eq_true_eq, Bool.false_eq_true, if_false] at *
    split
    · rename_i c
      rcases form with ⟨b, -⟩ | ⟨k, -, -, b⟩ <;> rw [b] at c
      · simp [Message.encode, r2] at c
      · rw [if_pos ⟨c.1, tagged_fill (hq.trans hd.symm) c.2⟩] at this; omega
    · omega
  · have := g.asks q
    simpa [pot, Tally.asks, e1, e4, Action.sendsTo, noask] using this
  · have := g.replies q
    have := gone fun w => decide (w.peer = q)
    unfold Tally.replies at *
    rw [e, e, e2]
    rcases form with ⟨b, -⟩ | ⟨k, -, -, b⟩ <;>
      simp only [b, Action.sendsTo, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, Message.encode,
        List.cons_append, r2, f3, decide_eq_true_eq, Bool.false_eq_true, and_false, if_false] at * <;>
      split_ifs at * <;> first | omega | simp_all
  · rw [e1, ← List.append_assoc] at ha
    rcases List.mem_append.1 ha with c | c
    · exact g.short n hn q a c ht
    · cases List.mem_singleton.1 c; simp [noask] at ht
  · rw [e1, ← List.append_assoc, List.filter_append, g.sent, List.map_append]
    rcases form with ⟨b, -⟩ | ⟨k, -, -, b⟩ <;> simp [b, isFill, Message.encode, r2, tagged_cons]
  · rcases List.mem_append.1 hb with hb | hb
    · exact g.fair b hb
    · rcases form with ⟨c, -⟩ | ⟨k, c1, c2, c⟩ <;> rw [c] at hb
      · simp at hb
      · cases List.mem_singleton.1 hb
        have hk := List.mem_of_find?_eq_some c1
        obtain ⟨t, m, j, a1, a2, a3⟩ := g.waits x hx
        refine ⟨⟨t, m, j, a1, a2, a3.trans hr⟩, ?_, price_le (ok.kept k hk) (g.kept k hk) _⟩
        unfold sends at c2
        cases hs : C.share with
        | none => exact .inr (.inl rfl)
        | some sh => rw [hs] at c2; exact (of_decide_eq_true c2).imp id fun c => .inr c.1
  · refine List.pairwise_append.2 ⟨g.cycles.1, by cases bill C s now i <;> simp, fun a ha b hb c => ?_⟩
    rcases form with ⟨c', -⟩ | ⟨k, -, -, c'⟩ <;> rw [c'] at hb
    · simp at hb
    · cases List.mem_singleton.1 hb
      have := g.cycles.2 a ha
      rw [c] at this
      exact (cycle_rises this _).1
  · rw [(pu _).2.2, e6]
    rcases List.mem_append.1 hb with hb | hb
    · have := g.cycles.2 b hb
      split
      · rename_i c
        rw [c] at this
        split
        · exact this
        · dsimp only; split
          · exact (cycle_rises this _).2
          · exact this
      · exact this
    · rcases form with ⟨c, -⟩ | ⟨k, c1, c2, c⟩ <;> rw [c] at hb
      · simp at hb
      · cases List.mem_singleton.1 hb; simp [c1, c2]
  · have := (g.credit share len a1 a2).1 q
    rw [paid_snoc, (pu _).1, (pu _).2.1, e6]
    by_cases c : q = x.peer
    · subst c
      have hm := mark_le ok x.peer
      have cap : ∀ k, keptFor s x = some k → Spec.credit C s k x.peer ≤ (C.n - 1 - C.faults) * len ∧
          Spec.credit C s k x.peer ≤ (s.peer x.peer).credit + (s.earned - (s.peer x.peer).mark) := fun k hk => by
        obtain ⟨⟨m, j, b1, -, b2⟩, -⟩ := g.kept k (List.mem_of_find?_eq_some hk)
        have : k.length * (C.n - 1 - C.faults) ≤ (C.n - 1 - C.faults) * len :=
          Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ (b2 ▸ a2 _ m j b1)
        simp only [Spec.credit, plus]; omega
      rcases form with ⟨b, c⟩ | ⟨k, c1, c2, b⟩
      · rw [b]
        cases hk : keptFor s x with
        | none => simpa [purse] using this
        | some k => have := cap k hk; simp only [if_true, Option.map_none, Option.getD_none]; omega
      · have := cap k c1
        simp only [b, c1, a1, if_true, Option.map_some, Option.getD_some, Option.isSome_some, true_and]
        split
        · rename_i c; have := of_decide_eq_true c; omega
        · omega
    · have : ((bill C s now i).map fun b => if b.peer = q ∧ b.paid then b.amount else 0).getD 0 = 0 := by
        rcases form with ⟨b, -⟩ | ⟨k, -, -, b⟩ <;> simp [b, Ne.symm c]
      rw [this, if_neg c]; assumption
  · rw [e, e5]; exact (g.credit share len a1 a2).2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

theorem Good.serve (k : ℕ) : ∀ {s : State} {B : List Bill}, Good C E an ak out B s → Ok C s →
    Good C E an ak out (B ++ billsFrom C now k s) ((serveOne C · now)^[k] s) := by
  induction k with
  | zero => intro s B g _; simpa [billsFrom] using g
  | succ k ih =>
    intro s B g ok
    rw [Function.iterate_succ_apply, billsFrom, ← List.append_assoc]
    cases e : next C s now with
    | none => rw [show serveOne C s now = s by simp [serveOne, e]]; simpa using ih g ok
    | some i =>
      rw [show serveOne C s now = Spec.answer C s now i by simp [serveOne, e]]
      exact ih (g.answer ok (next_lt s e).1 (next_lt s e).2) (ok.answer i)

end Refine.ChainRelay.Spec.Tally
