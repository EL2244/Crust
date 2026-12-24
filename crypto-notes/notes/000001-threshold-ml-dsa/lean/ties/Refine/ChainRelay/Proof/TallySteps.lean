import Refine.ChainRelay.Proof.Tally
/-! Refusals, announcements that arrive and asks that are taken keep the counts. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf} {E : List Event} {an an' ak ak' : ℕ → ℕ} {out : List Action} {B : List Bill} {s t : State} {now : ℕ}

theorem tagged_ne {a b : ℕ} (h : (byte a == byte b) = false) (d l : Bytes) : Tagged a d (byte b :: l) = false := by
  simp [Tagged, List.isPrefixOf, h]
theorem Good.refuse (g : Good C E an ak out B s) (p : ℕ) (d : Bytes) (h : ∀ q, ak q + (if q = p then 1 else 0) ≤ ak' q) :
    Good C E an ak' out B (refuse s p d) := by
  have e : out ++ (Spec.refuse s p d).actions = (out ++ s.actions) ++ [.send p (byte 0x83 :: d)] :=
    (List.append_assoc ..).symm
  have t1 := fun x => tagged_ne (a := 0x81) (b := 0x83) (by decide) x d
  have t2 := fun x => tagged_ne (a := 0x82) (b := 0x83) (by decide) x d
  refine ⟨fun q x hx => ?_, fun q => ?_, fun q => ?_, g.named, fun n hn q a ha ht => ?_, g.kept, g.waits, ?_, g.fair,
    g.cycles, fun share len a b => ⟨(g.credit share len a b).1, ?_⟩⟩
  · rw [e]; show _ + s.waiting.countP _ + spare s.kept _ _ ≤ _
    simpa [List.countP_append, Action.sendsTo, Action.announces, t2] using g.fills q x hx
  · simpa [pot, Tally.asks, Spec.refuse, State.emit, State.count, Message.encode, Action.sendsTo, t1] using g.asks q
  · have := g.replies q
    have := h q
    rw [e]
    show Tally.replies _ s.waiting q ≤ _
    have a : [Action.send p (byte 0x83 :: d)].countP (Action.sendsTo q 0x82 []) = 0 := by simp [Action.sendsTo, t2]
    have b : [Action.send p (byte 0x83 :: d)].countP (Action.sendsTo q 0x83 []) ≤ if q = p then 1 else 0 := by
      split
      · exact List.countP_le_length
      · rename_i c; simp [Action.sendsTo, Ne.symm c]
    simp only [Tally.replies, List.countP_append] at *
    omega
  · rw [e] at ha
    rcases List.mem_append.1 ha with c | c
    · exact g.short n hn q a c ht
    · cases List.mem_singleton.1 c; simp [t1] at ht
  · rw [e, List.filter_append, g.sent]; simp [isFill, t2]
  · rw [e]; show s.earned ≤ _
    simpa [List.countP_append, Action.announces] using (g.credit share len a b).2

theorem countP_eraseIdx {α : Type} (f : α → Bool) (l : List α) {i : ℕ} (h : i < l.length) :
    (l.eraseIdx i).countP f + (if f l[i] then 1 else 0) = l.countP f := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp [List.countP_cons]
    | succ i =>
      have := ih (i := i) (by simpa using h)
      simp only [List.eraseIdx_cons_succ, List.countP_cons, List.getElem_cons_succ]; omega
theorem Good.turnAway (g : Good C E an ak out B s) {i : ℕ} (h : i < s.waiting.length) :
    Good C E an ak out B (turnAway C s now i) := by
  obtain ⟨c, e⟩ := drained_eq (C := C) (now := now) { s with waiting := s.waiting.eraseIdx i }
  have g' := (g.quiet ((Quiet.fewer (List.eraseIdx_sublist s.waiting i)).trans (.drained (C := C) (now := now) _))).tight
  refine g'.refuse _ _ fun q => le_trans ?_ (g.replies q)
  have := countP_eraseIdx (fun w : Waiting => decide (w.peer = q)) s.waiting h
  rw [e, ask_mem s h]
  simp only [Tally.replies, decide_eq_true_eq] at *
  split_ifs at * <;> omega

theorem Good.heardBy (g : Good C E an ak out B s) {p : ℕ} {x : Slot} (h : E.any (·.names C p x)) :
    Good C E an ak out B (heardBy s p x) := by
  obtain ⟨l, e, hl⟩ := heardBy_eq s p x
  rw [e]
  refine { g with fills := fun q d hd => le_trans (Nat.add_le_add_left (spare_le fun k hk a b => ?_) _) (g.fills q d hd),
                  kept := fun k hk => ?_ }
  · rcases hl k hk with c | ⟨j, hj, -, rfl⟩
    exacts [⟨k, c, a, b⟩, ⟨j, hj, a, b⟩]
  · rcases hl k hk with c | ⟨j, hj, rfl, rfl⟩
    · exact g.kept k c
    · obtain ⟨a, b, c⟩ := g.kept j hj
      exact ⟨a, b, fun q hq => (mem_add.1 hq).elim (c q) fun e => e ▸ h⟩

theorem Good.hear (g : Good C E an ak out B s) {w due : ℕ} {o : Offer} {x : Slot} (hx : ∀ y, s.wants[w]? = some y → y.slot = x)
    (ho : Named C E (x, o.peer, o.digest, o.shape)) (h : ∀ q, an q + (if q = o.peer then 1 else 0) ≤ an' q) :
    Good C E an' ak out B (s.onWant w (·.hear o due)) := by
  refine { g with asks := fun q => ?_, named := fun c hc => ?_ }
  · have := g.asks q
    have := h q
    have := sum_modify (freshIn q) (·.hear o due) _ (fun y => freshIn_hear q y o due) s.wants w
    simp only [pot, State.onWant] at *; omega
  · obtain ⟨y, hy, hc⟩ := List.mem_flatMap.1 hc
    rcases mem_modify hy with hy | ⟨z, hz, rfl⟩
    · exact g.named c (List.mem_flatMap.2 ⟨y, hy, hc⟩)
    · rcases List.mem_cons.1 (cards_hear z o due hc) with rfl | hc
      · exact hx z hz ▸ ho
      · exact g.named c (List.mem_flatMap.2 ⟨z, List.mem_of_getElem? hz, hc⟩)

theorem Good.took (g : Good C E an ak out B s) (hn : (s.kept.map (·.digest)).Nodup) {k : ℕ} {x : Kept} {w : Waiting}
    (hk : s.kept[k]? = some x) (hd : w.digest = x.digest) (ht : w.peer ∉ x.taken) (hr : after x.first C.hold ≤ w.ready)
    (h : ∀ q, ak q + (if q = w.peer then 1 else 0) ≤ ak' q) : Good C E an ak' out B (took s k x w) := by
  have hx := List.mem_of_getElem? hk
  refine { g with fills := fun q d hq => ?_, replies := fun q => ?_, kept := fun y hy => ?_, waits := fun y hy => ?_ }
  · have := g.fills q d hq
    simp only [Tally.took, List.countP_append (l₂ := [w]), List.countP_singleton, decide_eq_true_eq]
    split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c
      have a : spare s.kept w.peer w.digest = 1 := if_pos (List.any_eq_true.2 ⟨x, hx, by simp [hd, ht]⟩)
      have b : spare (s.kept.set k { x with taken := x.taken ++ [w.peer] }) w.peer w.digest = 0 := by
        refine if_neg fun c => ?_
        obtain ⟨y, hy, c⟩ := List.any_eq_true.1 c
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hk
        rw [List.getElem_set] at c
        split at c
        · simp at c
        · rename_i ne
          have hj : j < s.kept.length := by simpa using hj
          exact ne ((List.nodup_iff_injective_getElem.1 hn).eq_iff (a := ⟨k, by simpa⟩) (b := ⟨j, by simpa⟩) |>.1
            (by simpa [← hd] using (of_decide_eq_true c).1.symm) |> congrArg Fin.val)
      omega
    · have : spare (s.kept.set k { x with taken := x.taken ++ [w.peer] }) q d ≤ spare s.kept q d :=
        spare_le fun y hy a b => by
          rcases List.mem_or_eq_of_mem_set hy with hy | rfl
          · exact ⟨y, hy, a, b⟩
          · exact ⟨x, hx, a, fun c => b (List.mem_append_left _ c)⟩
      omega
  · have := g.replies q
    have := h q
    simp only [Tally.took, Tally.replies, List.countP_append (l₂ := [w]), List.countP_singleton, decide_eq_true_eq] at *
    split_ifs at * <;> omega
  · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    exacts [g.kept y hy, g.kept x hx]
  · rcases List.mem_append.1 hy with hy | hy
    · exact g.waits y hy
    · cases List.mem_singleton.1 hy
      obtain ⟨⟨m, j, a, b, -⟩, -⟩ := g.kept x hx
      exact ⟨_, m, j, a, b.trans hd.symm, hr⟩

theorem Good.receive (g : Good C E an ak out B s) (hn : (s.kept.map (·.digest)).Nodup) {p : ℕ} {m : Bytes}
    (he : .receive now p m ∈ E)
    (h1 : ∀ q, an q + (if ((Event.receive now p m).brings C q).any (·.isAnnounce) then 1 else 0) ≤ an' q)
    (h2 : ∀ q, ak q + (if ((Event.receive now p m).brings C q).any (·.isAsk) then 1 else 0) ≤ ak' q) :
    Good C E an' ak' out B (receive C s now p m) := by
  have up : ∀ {t}, Good C E an ak out B t → Good C E an' ak' out B t := fun g =>
    g.mono (fun _ h => h) (fun q => le_trans (Nat.le_add_right ..) (h1 q)) fun q => le_trans (Nat.le_add_right ..) (h2 q)
  have g₁ := g.quiet (.admit s p)
  rcases receive_cases (C := C) (now := now) s p m with q | ⟨subject, frame, d, e, q⟩ | ⟨d, salt, held, e, q⟩
  · exact up (g.quiet q)
  · refine Good.quiet ?_ q
    rcases announced_steps (C := C) (now := now) (s.admit p) p subject frame d with c | ⟨x, sh, t, e1, e2, q₁, c⟩
    · rw [c]; exact up g₁
    · have names : E.any (·.names C p x.slot) :=
        List.any_eq_true.2 ⟨_, he, by simp [Event.names, Event.brings, e, e1]⟩
      have g₂ := (g₁.quiet q₁).heardBy names
      rcases c with c | ⟨u, w, due, q₂, hw, q₃⟩
      · rw [c]; exact up g₂
      · refine Good.quiet (Good.mono ((g₂.quiet q₂).hear hw ⟨⟨frame, e2⟩, (decode_fields e).1, names⟩ fun q => ?_)
          (fun _ h => h) (fun _ => le_rfl) fun q => le_trans (Nat.le_add_right ..) (h2 q)) q₃
        have := h1 q
        by_cases c : q = p
        · simpa [Event.brings, c, e, Message.isAnnounce] using this
        · simp only [c, if_false]; omega
  · refine Good.quiet ?_ q
    have more : ∀ q, ak q + (if q = p then 1 else 0) ≤ ak' q := fun q => by
      have := h2 q
      by_cases c : q = p
      · simpa [Event.brings, c, e, Message.isAsk] using this
      · simp only [c, if_false]; omega
    have up' : ∀ {t}, Good C E an ak' out B t → Good C E an' ak' out B t := fun g =>
      g.mono (fun _ h => h) (fun q => le_trans (Nat.le_add_right ..) (h1 q)) fun _ => le_rfl
    rcases asked_cases (C := C) (now := now) (s.admit p) p d salt held with c | c | ⟨k, x, w, u, a1, a2, a3, rfl, a5, q₁, c⟩
    · rw [c]; exact up g₁
    · rw [c]; exact up' (g₁.refuse p d more)
    · have g₂ := (g₁.took hn a1 a2 a3 a5 more).quiet q₁
      rcases c with c | ⟨i, hi, c⟩ <;> rw [c]
      exacts [up' g₂, up' (g₂.turnAway hi)]

end Refine.ChainRelay.Spec.Tally
