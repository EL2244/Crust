import Refine.MoulinMajorityFull.Proof.JoinShortSend
open MoulinMajority
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Refine.MoulinMajorityFull.Short
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {K : Kem} {n : ℕ} {H : Here G}

theorem takeHead (h : Trim H ∧ H.l.attempts = n) (c p : Bytes) : SR (fun _ H' => Trim H' ∧ H'.l.attempts = n) (Here.takeHead c p) H := by
  have word (j : ℕ) : QP (query (.leave (some (le 1 j)))) := .query fun _ e => by cases e; simp [le]
  unfold Here.takeHead
  repeat' first
    | with_reducible_and_instances first
      | exact SR.halt _ | apply SR.get_bind | apply SR.set_bind | apply SR.then | exact word _
      | exact SP.pure trivial | exact SP.need .. | exact hashAt .. | exact gAt .. | exact entry .. | exact spoiled ..
    | exact SR.pure ⟨⟨h.1.ok, h.1.attempts, h.1.live, h.1.held, h.1.side⟩, h.2⟩ | intro _ | split | dsimp only
theorem takeTail (h : Trim H ∧ H.l.attempts = n) (y : Landing G) : SR (fun _ H' => At n H') (Here.takeTail K y) H := by
  unfold Here.takeTail
  refine .get_bind (.lift_bind (Q := fun H' => Trim H' ∧ H'.l.attempts = n) ?_ fun H' h' => ?_)
  · split
    · refine (keyed K H _).mono fun H' ⟨a, b, c, e⟩ => ⟨⟨a ▸ h.1.ok, a ▸ h.1.attempts, a ▸ h.1.live, fun z => ?_, a ▸ h.1.side⟩, a ▸ h.2⟩
      obtain ⟨u1, u2, u3, u4, -⟩ := h.1.held (a ▸ z)
      exact ⟨a ▸ u1, b ▸ u2, b ▸ u3, c ▸ u4, e⟩
    · exact .pure h
  refine .then ?_ fun _ => .then ?_ fun _ => .then ?_ fun _ => .set_bind (.pure
    ⟨⟨⟨h'.1.ok, h'.1.attempts, h'.1.live, h'.1.held, h'.1.side⟩, .inl ?_⟩, h'.2⟩)
  rotate_right
  · show Option.elim _ _ _ ≤ 32
    cases fit G.point H'.l.task.parties H'.l.task.f y.r.list
    exacts [Nat.zero_le _, List.countP_le_length.trans ((List.length_range).trans_le h'.1.live)]
  all_goals
    repeat' first
      | with_reducible_and_instances first
        | exact SP.pure trivial | exact SP.halt _ | exact SP.need .. | apply SP.query | exact gAt .. | exact arc ..
        | apply SP.then | apply QP.map | apply QP.seq | apply QP.mapM | apply QP.each | apply QP.filterM
      | exact trivial | intro _ | split | dsimp only
variable (hG : G.Ok)
include hG
theorem ended (h : Trim H) (lock : Bool) {S : β → Here G → Prop} : SR S (Here.ended lock) H := by
  unfold Here.ended
  refine .get_bind ?_
  split
  · next a =>
    obtain ⟨-, u1, u2, -, u3⟩ := h.held (by_contra fun z => by simp [h.side z] at a)
    refine .then (.query fun _ e => ?_) fun _ => .halt _
    have := partners_le hG h.ok H.l.party
    have := flatMap_le (l := H.l.task.partners H.l.party) u3
    have : H.seeds.flatten.length ≤ 64 * H.seeds.length := by
      rw [List.length_flatten, Nat.mul_comm, ← smul_eq_mul, ← List.length_map List.length]
      exact List.sum_le_card_nsmul _ _ fun x m => by obtain ⟨y, v, rfl⟩ := List.mem_map.1 m; exact u2 y v
    cases e; rw [List.length_append]; omega
  · exact .halt _
omit hG in
theorem staged (h : At n H) (step : Step) : At n (H.staged step) := by
  have live : (H.staged step).l.live ≤ 32 := by
    unfold Here.staged; dsimp only; split
    exacts [List.countP_le_length.trans (by simp), h.1.1.live]
  refine ⟨⟨⟨h.1.1.ok, h.1.1.attempts, live, h.1.1.held, h.1.1.side⟩, ?_⟩, h.2⟩
  revert live
  unfold Here.staged; dsimp only; split
  · split
    · next r _ =>
      cases fit G.point H.l.task.parties H.l.task.f r.list
      exacts [fun _ => .inl (Nat.zero_le _), fun u => .inl (List.countP_le_length.trans ((List.length_range).trans_le u))]
    · exact fun _ => h.1.2
  · exact fun _ => h.1.2
theorem send (h : At n H) (b : Message G) (e l s t) : SR (fun _ H' => At n H') ((partyRole K).oneRound b e l s t) H := by
  have f := staged h t
  have next : At n { H.staged t with l := { (H.staged t).l with last := b }, echo := e, lists := l, spread := s } :=
    ⟨⟨⟨f.1.1.ok, f.1.1.attempts, f.1.1.live, f.1.1.held, f.1.1.side⟩, f.1.2⟩, f.2⟩
  refine SR.bind (S := fun y H' => Trim H' ∧ H'.l.attempts = n ∧ ∀ m, y = Last.last m → At n H') ?_ fun y H' u => ?_
  · show SR _ (Here.sendHead b e l s t) H
    unfold Here.sendHead
    refine .get_bind (.lift_bind (message hG f.1 b) fun m hm => .set_bind ?_)
    split
    · exact .pure ⟨next.1.1, next.2, fun _ _ => next⟩
    · refine .then (.query fun y z => ?_) fun got => ?_
      · split at z <;> cases z; exact hm
      · split
        exacts [ended hG next.1.1 _, (takeHead ⟨next.1.1, next.2⟩ _ _).map fun _ _ u => ⟨u.1, u.2, nofun⟩]
  · cases y
    exacts [(takeTail ⟨u.1, u.2.1⟩ _).map fun _ _ v => v, .pure (u.2.2 _ rfl)]
theorem early (f : PreCommit G β) (h : At n H) : SR (fun _ H' => At n H') (MoulinMajorityFull.early K f) H := by
  induction f generalizing H with
  | done b => exact .pure h
  | fail => exact .halt _
  | ask x => exact x.elim
  | send s k ih =>
    unfold MoulinMajorityFull.early earlyP
    refine .get_bind ((send hG h ..).bind fun y H' u => ?_)
    rcases y with ⟨r, l⟩ | m
    exacts [(SR.pure (S := fun _ H' => At n H') u).bind fun _ _ => ih r l, .pure u]

omit hG in
theorem serve (d : Duty G) (keep x) (h : At n H) : SR (fun _ H' => At n H') (MoulinMajorityFull.serve d keep x) H := by
  have same {α : Type} {p : Prg α} (hp : QP p) : SR (fun _ H' => At n H') (lift p) H := ⟨hp.then fun _ => .pure h⟩
  cases x with
  | matrix | weights => exact same (.query trivial)
  | spend => exact same (.then (.query trivial) fun _ => .then (.query trivial) fun _ => .pure trivial)
  | offsets r A mu wt =>
    refine same (QP.map (QP.each fun τ => ?_))
    cases wt τ
    exacts [.pure trivial, .then (QP.each fun _ => QP.map (.query trivial)) fun _ =>
      .then (QP.each fun _ => QP.map (.query trivial)) fun _ => .pure trivial]
  | store =>
    unfold MoulinMajorityFull.serve store
    refine .get_bind (.then (.query trivial) fun _ => .then (hashAt ..) fun _ => .then (hashAt ..) fun _ => .then (hashAt ..) fun _ =>
      .then (.query trivial) fun _ => .then (.need ..) fun _ => .then (.query trivial) fun _ => .then (.need ..) fun _ => .set ?_)
    exact ⟨⟨⟨h.1.1.ok, h.1.1.attempts, h.1.1.live, h.1.1.held, h.1.1.side⟩, h.1.2⟩, h.2⟩
  | report => exact .pure h
theorem late (d : Duty G) (keep) (f : PostCommit G β) (h : At n H) : SR (fun _ H' => At n H') (MoulinMajorityFull.late K keep (MoulinMajorityFull.serve d keep) f) H := by
  induction f generalizing H with
  | done b => exact .pure h
  | fail => exact .halt _
  | ask x k ih => exact (serve d keep x h).bind fun a _ => ih a
  | send s k ih =>
    unfold MoulinMajorityFull.late lateP
    refine (send hG h ..).bind fun y H' u => ?_
    rcases y with ⟨r, l⟩ | m
    exacts [(SR.pure (S := fun _ H' => At n H') u).bind fun _ _ => ih r l, .pure u]
theorem after_ok (t : MoulinMajority.Task G) (h : t.Ok) : t.afterCommit.Ok := by
  cases t with
  | batch S key K =>
    rcases K with ⟨K, _ | k, w⟩
    · exact h
    · obtain ⟨hS, hne, -, hK4, hK32, hdiv, hk⟩ := h
      have hw : G.threshold key.committee ≤ w ∧ w ≤ #S := by
        rcases hk with ⟨h1, -⟩ | ⟨-, -, h3, h4⟩
        · omega
        · exact ⟨h3, h4⟩
      have hnd : ((S.sort (· ≤ ·)).take w).Nodup := (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)
      have hcard : #(((S.sort (· ≤ ·)).take w).toFinset) = w := by
        rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]; omega
      have hsub : ((S.sort (· ≤ ·)).take w).toFinset ⊆ S := fun x hx =>
        (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hx))
      have hpos : 0 < G.threshold key.committee := by
        obtain ⟨x, hx⟩ := hne
        rcases (hG.2 key.committee).2.2 with e | ⟨h3, -⟩
        · have := hS hx; simp only [Task.committee] at this; rw [e] at this; simp at this
        · omega
      show (Task.batch (((S.sort (· ≤ ·)).take w).toFinset) key ⟨K, 0, 0⟩).Ok
      exact ⟨hsub.trans hS, Finset.card_pos.1 (show 0 < #(((S.sort (· ≤ ·)).take w).toFinset) by omega), by simp only [Task.parties, Task.committee]; rw [hcard]; exact hw.1,
        hK4, hK32, hdiv, Or.inl ⟨rfl, rfl⟩⟩
  | _ => exact h
theorem pass (κ : PrepResult G) (share) (h : At 0 H) : SR (fun _ H' => At 0 H') (MoulinMajorityFull.pass κ share) H := by
  unfold MoulinMajorityFull.pass
  refine .get_bind ?_
  dsimp only
  split
  · exact .set_bind (.pure ⟨⟨⟨h.1.1.ok, h.1.1.attempts, h.1.1.live, h.1.1.held, fun _ => rfl⟩, h.1.2⟩, h.2⟩)
  ·
    exact .set_bind (.pure ⟨⟨⟨after_ok hG _ h.1.1.ok, h.1.1.attempts, h.1.1.live, h.1.1.held, fun _ => rfl⟩,
      .inr (.inr h.2)⟩, h.2⟩)

theorem keyRest (d : Duty G) (e) (H : Here G) (h : At 0 H) : SR (fun _ _ => True) (MoulinMajorityFull.keyRest K d e) H := by
  cases e with
  | last => exact .halt _
  | done κ =>
    refine (pass hG κ 0 h).bind fun _ _ u => .get_bind ((late hG d _ _ u).bind fun e _ _ => ?_)
    cases e
    exacts [⟨.pure trivial⟩, .pure trivial]
theorem batchRestK (d : Duty G) (key e) (H : Here G) (h : At 0 H) : SR (fun _ _ => True) (MoulinMajorityFull.batchRestK K d key e) H := by
  cases e with
  | last => exact .pure trivial
  | done κ =>
    refine (pass hG κ _ h).bind fun _ _ u => .get_bind ?_
    rw [withKeep_late]; exact ⟨(late hG d _ _ u).1.mono fun _ _ => trivial⟩
theorem reshareRest (d : Duty G) (key ρ e) (H : Here G) (h : At 0 H) : SR (fun _ _ => True) (MoulinMajorityFull.reshareRest K d key ρ e) H := by
  cases e with
  | last => exact .halt _
  | done κ =>
    refine (pass hG κ _ h).bind fun _ _ u => .get_bind ((late hG d _ _ u).bind fun e _ _ => ?_)
    cases e
    exacts [⟨.pure trivial⟩, .pure trivial]

omit hG in
theorem setup (henc : ∀ key c, (K.enc key c).1.length = 1568) (d : Duty G) {t : MoulinMajority.Task G} (ht : t.Ok) (j : Party G) (parts : List Bytes) :
    SR (fun _ H => At 0 H) (MoulinMajorityFull.setup K d) (Here.begin j t parts) := by
  have tries : t.attempts ≤ 32 := by cases t <;> simp [Task.attempts, Task.Ok] at ht ⊢; omega
  unfold MoulinMajorityFull.setup
  refine .get_bind (.then (.query trivial) fun u => ?_)
  split
  swap
  · exact .halt _
  refine .lift_bind (SP.foldlM (I := fun acc => ∀ x ∈ acc.1, x.2.1.length ≤ 1568)
    (fun acc i a => .then (.need ..) fun _ => .pure fun x m => ?_) nofun) fun acc a => ?_
  · rcases List.mem_append.1 m with m | m
    exacts [a x m, List.mem_singleton.1 m ▸ (henc ..).le]
  have fin (v : MoulinMajority.Stream) (pos : ℕ) : At 0 ({ Here.begin j t parts with
      l := { (Here.begin j t parts).l with nonce := v.read pos 64 }
      seeds := (List.range (if j ∈ t.rounders then t.candidates else 0)).map fun c => v.read (pos + 64 + 64 * c) 64
      keys := d.keys
      sent := fun i => ((acc.1.find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0) } : Here G) := by
    refine ⟨⟨⟨ht, Nat.zero_le _, Nat.zero_le _, fun _ => ⟨(read_length ..).le, ?_, fun y m => ?_, fun i => ?_, fun _ => Nat.zero_le _⟩,
      fun z => absurd rfl z⟩, .inl (Nat.zero_le _)⟩, rfl⟩
    · rw [List.length_map, List.length_range]; split
      · simp only [Task.candidates, Task.audits]; split_ifs <;> omega
      · omega
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 m; exact (read_length ..).le
    · dsimp only
      cases e : acc.1.find? (·.1 = i) with
      | none => exact Nat.zero_le _
      | some x => exact a x (List.mem_of_find?_eq_some e)
  dsimp only
  split
  · refine .then (.query trivial) fun v => ?_
    split
    exacts [(SR.pure (S := fun r H => H = Here.begin j t parts) rfl).bind fun r _ _ => .set (fin ..), .halt _]
  · exact (SR.pure (S := fun r H => H = Here.begin j t parts) rfl).bind fun r _ _ => .set (fin ..)
theorem start (henc : ∀ key c, (K.enc key c).1.length = 1568) (d : Duty G) {t : MoulinMajority.Task G} (ht : t.Ok) (j : Party G) (parts : List Bytes)
    {rest : Last (PrepResult G) → Run G β} (h : ∀ e H, At 0 H → SR (fun _ _ => True) (rest e) H) :
    ShortWords (Run.prog (startRun K d rest) (Here.begin j t parts)) :=
  ((setup henc d ht j parts).bind fun _ _ u => .get_bind ((early hG _ u).bind h)).words
theorem online (d : Duty G) {H : Here G} (ht : H.l.task.Ok) (keep : OutputShares) (p : ReadyBatch) {opening : Bytes}
    (tries : ∀ rid ts msg, decodeParts opening = some [rid, ts, msg] → ts.tail ≠ [] ∧ ts.tail.length ≤ 32) :
    ShortWords (Run.prog (onlineRun K d keep p opening) H) := by
  refine SR.words (S := fun _ H' => ∃ n, At n H') ?_
  unfold onlineRun
  refine .get_bind ?_
  dsimp only
  split
  · next rid ts msg e =>
    obtain ⟨a, b⟩ := tries _ _ _ e
    refine .then (.need ..) fun _ => .then (hashAt ..) fun _ => .set_bind ⟨?_⟩
    refine (late (n := ts.tail.length) hG d keep _ ?_).1.mono fun _ u => ⟨_, u⟩
    exact ⟨⟨⟨ht, b, Nat.zero_le _, fun z => absurd (List.length_eq_zero_iff.1 z) a, fun _ => rfl⟩,
      .inr (.inl le_rfl)⟩, rfl⟩
  · exact .halt _
end Refine.MoulinMajorityFull.Short
