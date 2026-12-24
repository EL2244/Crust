import Refine.Yedoma.Proof.Coordinator.Finish
/-! # A round follows its step -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)
variable [Engine] {x y : coordinator.Coordinator} {c : Yedoma.Coordinator}

theorem close_live (c : Yedoma.Coordinator) (fault : Bool) : (c.close fault).live = none := by
  unfold Coordinator.close; cases h : c.live <;> simp [h]
theorem start_error {closes a t} (e : Coordinator.start closes c = some (.error a, t)) (hl : c.live = none) : t.live = none := by
  cases hm : c.books.message with
  | none => rw [start_idle (.inl hm)] at e; cases e; exact hl
  | some m =>
    rw [start_on hm hl] at e
    split_ifs at e
    · cases e
    · simp only [Coordinator.launch, get_bind, reply_bind] at e
      obtain ⟨_ | ⟨s, P⟩, -, e⟩ := e
      · cases e; exact hl
      · simp only [reply_bind] at e
        obtain ⟨_, -, e⟩ := e
        cases e
theorem finish_live {l r t} (e : Coordinator.finish l c = some (r, t)) : t.live = none := by
  simp only [Coordinator.finish, get_bind, reply_bind, set_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨σ, -, -, rfl⟩ := e
  exact close_live _ _

/-- After take the code holds t, or after an error a state whose close gives the close of t. -/
def Left (r : Except seed_engine.Abort Turn) (y : coordinator.Coordinator) (t : Yedoma.Coordinator) : Prop :=
  if r.toOption = none then y.close true ⦃ z => IsCoordinator z (t.close true) ⦄ else IsCoordinator y t
theorem left_ok {a} (h : IsCoordinator x c) : Left (.ok a) x c := h
theorem left_idle {r} (h : IsCoordinator x c) (hl : r.toOption = none → c.live = none) : Left r x c := by
  unfold Left
  split
  · next k =>
    have hx : x.live = none := by simpa [hl k] using h.live
    unfold coordinator.Coordinator.close
    simp only [hx, core.option.Option.take, Coordinator.close, hl k, Option.elim_none]
    exact spec_of_eq rfl ⟨h.key, h.fixed, h.books, h.work, by simp [hl k]⟩
  · exact h
theorem left_error (hw : Words64) (h : IsCoordinator x c) (ht : c.Tidy) {l} (hl : c.live = some (.of l)) (a s relay) :
    Left (.error a) { x with live := some { l with script := s, relay } } c := by
  obtain ⟨k1, k2, k3, -⟩ := ht.live _ hl
  refine spec_mono (close_follows hw (with_live h _) true (loose_of_small ht.books.2.2) (by rintro _ ⟨⟩; exact ⟨k1, k2, k3⟩)) fun z hz => ?_
  simpa [Coordinator.close, hl, Live.of] using hz

omit [Engine] in
theorem inside {α β : Type} {a : Result α} {k : α → Result β} {p : β → Prop} (h : a ⦃ v => k v ⦃ p ⦄ ⦄) : (a >>= k) ⦃ p ⦄ :=
  spec_bind h fun _ h => h
omit [Engine] in
theorem sums_short {r answers l} (h : macSums r answers = .ok l) : ∀ b ∈ l, b.length ≤ 32 := by
  unfold macSums at h
  simp only at h
  split_ifs at h
  cases h
  simp only [List.mem_map]
  rintro _ ⟨v, -, rfl⟩
  refine List.foldlRecOn (motive := fun s : Common.Bytes => s.length ≤ 32) _ _ (by simp) fun s hs j _ => ?_
  simp only [SeedEngine.xorBytes, List.length_zipWith]; omega

/-- The part of take after relay. -/
def tail (out : Outcome (alloc.vec.Vec (alloc.vec.Vec U8) × sign.Flow)) (y : coordinator.Coordinator) (l : coordinator.Live) :
    Result (Outcome coordinator.Turn × coordinator.Coordinator) :=
  match out with
  | .Err a => ok (.Err a, { y with live := some l })
  | .Ok (v, .Send _) => coordinator.marked v.deref >>= fun w => ok (.Ok (.Send w), { y with live := some l })
  | .Ok (_, .Close) => coordinator.Coordinator.close { y with live := some l } false >>= fun z => z.start true
  | .Ok (_, .Released) => coordinator.Coordinator.finish { y with live := some l }
theorem take_some {l m p} (hx : x.live = some l)
    (h : coordinator.Coordinator.relay { x with live := none } l m ⦃ v => tail v.1 v.2.1 v.2.2 ⦃ p ⦄ ⦄) : x.take m ⦃ p ⦄ := by
  unfold coordinator.Coordinator.take
  rw [hx]
  refine inside (a := coordinator.Coordinator.relay { x with live := none } l m) (spec_mono h ?_)
  rintro ⟨_ | a, y, l⟩ h
  · next v => obtain ⟨v, f⟩ := v; cases f <;> simpa [tail, branch_ok] using h
  · simpa [tail, branch_err, residual_err] using h

theorem take_follows (hw : Words64) (h : IsCoordinator x c) (ht : c.Tidy) (m : Coordinator.Messages) {r t}
    (e : Coordinator.take m c = some (r, t)) : x.take m ⦃ a y => Matches (Turn.of · = ·) a r ∧ Left r y t ⦄ := by
  obtain ⟨hp, hs, hsm⟩ := ht.books
  simp only [Coordinator.take, get_bind] at e
  have el := h.live
  cases hx : x.live with
  | none =>
    unfold coordinator.Coordinator.take
    rw [hx] at el ⊢
    rw [← el] at e
    obtain ⟨rfl, rfl⟩ := e
    exact spec_of_eq rfl ⟨rfl, left_idle ⟨h.key, h.fixed, h.books, h.work, el⟩ fun _ => el.symm⟩
  | some l =>
  rw [hx] at el
  have hl : c.live = some (.of l) := el.symm
  obtain ⟨k1, k2, k3, k4⟩ := ht.live _ hl
  rw [hl] at e
  dsimp only at e
  refine take_some hx ?_
  unfold coordinator.Coordinator.relay
  rw [show (Live.of l).asks = l.asks from rfl] at e
  refine ite_spec (fun ha => ?_) fun ha => ?_
  · rw [if_pos ha] at e
    step with sums_spec hw l.request m as ⟨o, ho⟩
    rw [show (Live.of l).request = .of l.request from rfl] at e
    rcases matches_cases ho with ⟨v, b, rfl, hb, rfl⟩ | ⟨a, rfl, hb⟩ <;> rw [hb] at e <;> obtain ⟨rfl, rfl⟩ := e
    · simp only [branch_ok, bind_tc_ok, spec_ok, tail]
      step with marked_spec hw v.deref (fun b hb' => by
        have := sums_short hb (bytes b.val) (List.mem_map_of_mem (by simpa using hb')); simp only [bytes, List.length_map] at this; omega) as ⟨w, hw'⟩
      exact ⟨by simp [Matches, Turn.of, hw'], left_ok ⟨h.key, h.fixed, by simp [← h.books, Books.of, Live.of], h.work, rfl⟩⟩
    · simp only [branch_err, bind_tc_ok, residual_err, spec_ok, tail]
      exact ⟨rfl, left_error hw h ht hl _ l.script l.relay⟩
  rw [if_neg ha, reply_bind] at e
  obtain ⟨⟨o, relay⟩, ho, e⟩ := e
  simp only [Pass.round, run_bind, run_map, run_need, run_pure, answers, if_true, returns_eq_some, Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨_, _, ⟨o', r1, ho, rfl, rfl⟩, _, _, ⟨hlen, -, rfl⟩, rfl, rfl⟩ := ho
  rename_i relay
  step with spec_of_eq (r := yedoma.seed_engine.relay.Relay.round l.relay m) (p := fun v => v = (o', relay)) ho rfl as ⟨o1, relay1, h1⟩
  cases h1
  cases o' with
  | Err a =>
    obtain ⟨rfl, rfl⟩ := e
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok, tail]
    exact ⟨rfl, left_error hw h ht hl _ l.script relay⟩
  | Ok replies =>
  simp only [outcome, reply_bind] at e hlen
  obtain ⟨⟨f, s⟩, hf, e⟩ := e
  simp only [branch_ok, bind_tc_ok]
  have hg := h.key.1
  step with (((scriptFollows hw).2.2 l.script).2 _ seed_engine.relay.Relay.Insts.YedomaSignShown relay).2 x.group k4
    hg.1.parts.2.1 f s (by rw [← hg.2] at hf; exact hf) as ⟨f', s', hf', hs'⟩
  cases hs'
  have sent : ∀ relay, (do
        need ((s'.spend_gate → 0 < s'.begun.val ∧ s'.begun.val ≤ 32) ∧ (nats s'.spend.val).length ≤ 16 ∧ ∀ a ∈ nats s'.spend.val, a < (Live.of l).kept.length)
        set (c.spend (.of { l with script := s', relay }))
        pure (.ok (.send ((owned replies.val).map (1 :: ·)))) : Coordinator.Acts _) c = some (r, t) →
      coordinator.Coordinator.spend { x with live := none } { l with script := s', relay } ⦃ y l' =>
        tail (.Ok (replies, .Send none)) y l' ⦃ a y => Matches (Turn.of · = ·) a r ∧ Left r y t ⦄ ⦄ := by
    intro relay e
    obtain ⟨⟨n1, n2, n3⟩, e⟩ := need_bind.1 e
    obtain ⟨rfl, rfl⟩ := e
    refine spec_mono (spend_follows hw (no_live h) (loose_of_small hsm) { l with script := s', relay } n1 (by simpa [nats] using n2)
      (by simpa [Live.of] using n3)) fun ⟨y, l'⟩ hy => ?_
    show tail _ y l' ⦃ _ ⦄
    simp only [tail]
    step with marked_spec hw replies.deref (by
      intro b hb; simpa [bytes] using hlen _ rfl (bytes b.val) (List.mem_map_of_mem (by simpa using hb))) as ⟨w, hw'⟩
    exact ⟨by simp [Matches, Turn.of, hw'], (hy : IsCoordinator _ _)⟩
  rcases matches_cases hf' with ⟨g, _, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · simp only [branch_ok, bind_tc_ok]
    cases g with
    | Close =>
      simp only [Sign.Flow.of, set_bind] at e
      simp only [spec_ok, tail]
      have hb : ∀ l ∈ c.live, l.request.attempts.length ≤ 16 ∧ l.request.gates.length ≤ 2 ∧ l.kept.length ≤ 16 := by
        rw [hl]; rintro _ ⟨⟩; exact ⟨k1, k2, k3⟩
      step with close_follows hw (with_live h { l with script := s', relay }) false (loose_of_small hsm)
        (by rintro _ ⟨⟩; exact ⟨k1, k2, k3⟩) as ⟨y, hy⟩
      have hy : IsCoordinator y (c.close false) := by simpa [Coordinator.close, hl, Live.of] using hy
      obtain ⟨j1, j2, j3⟩ := closed_fit false hs hsm hb
      refine spec_mono (start_follows hw hy (j1 ▸ hp) j2 j3 true r t e) fun ⟨a, z⟩ ⟨h1, h2⟩ => ⟨h1, left_idle h2 fun k => ?_⟩
      cases r with
      | ok _ => cases k
      | error _ => exact start_error e (close_live _ _)
    | Released =>
      simp only [Sign.Flow.of] at e
      simp only [spec_ok, tail]
      exact spec_mono (finish_follows hw h hsm { l with script := s', relay } (by simpa [Live.of, Request.of] using And.intro k1 (And.intro k2 k3)) r t e)
        fun ⟨a, z⟩ ⟨h1, h2⟩ => ⟨h1, left_idle h2 fun _ => finish_live e⟩
    | Send P =>
      simp only [Sign.Flow.of, reply_bind] at e
      obtain ⟨⟨o, relay'⟩, ho, e⟩ := e
      cases P with
      | none =>
        cases ho
        dsimp only
        step with sent relay e as ⟨y, l', hy⟩
        exact hy
      | some P =>
        simp only [Option.elim_some, Pass.grow, run_map, answers, if_true, returns_eq_some, Prod.mk.injEq] at ho
        obtain ⟨o', _, ho, rfl, rfl⟩ := ho
        dsimp only
        step with spec_of_eq (r := yedoma.seed_engine.relay.Relay.grow relay P) (p := fun v => v = (o', relay')) ho rfl as ⟨o1, relay1, h1⟩
        cases h1
        cases o' with
        | Ok u =>
          simp only [branch_ok, bind_tc_ok]
          step with sent relay' e as ⟨y, l', hy⟩
          exact hy
        | Err a =>
          obtain ⟨rfl, rfl⟩ := e
          simp only [branch_err, bind_tc_ok, residual_err, spec_ok, tail]
          exact ⟨rfl, left_error hw h ht hl _ s' relay'⟩
  · obtain ⟨rfl, rfl⟩ := e
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok, tail]
    exact ⟨rfl, left_error hw h ht hl _ s' relay⟩

theorem round_follows (hw : Words64) (h : IsCoordinator x c) (ht : c.Tidy) (m : Coordinator.Messages) :
    Follows (x.round m) (Coordinator.round m c) (Matches (Turn.of · = ·)) IsCoordinator := by
  rintro r t e
  unfold coordinator.Coordinator.round
  simp only [Coordinator.round, run_bind] at e
  obtain ⟨r', t', e', e⟩ := e
  step with take_follows hw h ht m e' as ⟨a, y, h1, h2⟩
  rcases matches_cases h1 with ⟨a, b, rfl, rfl, -⟩ | ⟨a, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := e
    have h2 : IsCoordinator y _ := h2
    simp only [core.result.Result.is_err, bind_tc_ok]
    exact spec_of_eq rfl ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := e
    simp only [core.result.Result.is_err, bind_tc_ok, if_true]
    have h2 : y.close true ⦃ z => IsCoordinator z _ ⦄ := h2
    step with h2 as ⟨z, hz⟩
    exact ⟨rfl, hz⟩

end Refine.Yedoma.Proof.Coordinator
