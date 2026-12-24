import NunatakCores.Witness.Batch
import NunatakCores.Proof.Honest
/-! # An honest run: the steps after the message, the release and the signature -/
noncomputable section
namespace NunatakCores.Witness
open Classical Finset Function Common Common.KeyOnly

/-- Both signers open a block, and are told the true sum. -/
def stage (b : row.Slot) : Network row five Unit := do
  let _ ← act (.openBlock 0 0 b); let ψ' ← act (.openBlock 0 1 b)
  let _ ← act (.tell 0 0 ((ψ'.getD none).getD 0)); let _ ← act (.tell 0 1 ((ψ'.getD none).getD 0))
  pure ()
/-- Steps 1 to 4. The result holds `w₁`, `ψ` and the release. -/
def message (msg : Bytes) : Network row five (High × Vec 5 Fq × Option (Vec 5 ℤ)) := do
  let _ ← act (.top 0 0 msg); let w ← act (.top 0 1 msg)
  let _ ← act (.hear 0 0 ((w.getD none).getD 0)); let _ ← act (.hear 0 1 ((w.getD none).getD 0))
  stage 0; stage 1; stage 2
  let _ ← act (.openNonce 0 0); let ψ ← act (.openNonce 0 1)
  let _ ← act (.finish 0 0 ((ψ.getD none).getD 0)); let rel ← act (.finish 0 1 ((ψ.getD none).getD 0))
  pure ((w.getD none).getD 0, (ψ.getD none).getD 0, rel.getD none)

variable {Q : ℕ} {g : Bytes → Out} {key : Key} {α : Type} {B : Book row five} {s : Seen row} {V : Vault row}
  {Φ : α × Book row five → Seen row → Vault row → Prop}
/-- The true view before stage `st`. -/
def told (p : Profile) (msg : Bytes) (w : High) (c : Chal) (ψ' : Vec 6 Fq) (st : ℕ) : Told :=
  ⟨msg, w, c, fun i => if p.slot i < st then ψ' i else 0⟩
theorem told_next (p : Profile) (msg w c ψ') (b : p.Slot) : ({ told p msg w c ψ' b with
    low := fun l => if p.slot l = (b : ℕ) then onSlot b ψ' l else (told p msg w c ψ' b).low l } : Told) = told p msg w c ψ' (b + 1) := by
  simp only [told, Told.mk.injEq, true_and]
  funext l
  by_cases e : p.slot l = b
  · simp [onSlot, e]
  · have : (p.slot l : ℕ) ≠ b := fun e' => e (Fin.ext e')
    rw [if_neg this]; exact if_congr (by omega) rfl rfl
theorem low_next (p : Profile) (msg w c ψ') (b : p.Slot) : (told p msg w c ψ' b).low + onSlot b ψ' = (told p msg w c ψ' (b + 1)).low := by
  rw [← told_next]
  funext l
  by_cases e : p.slot l = b
  · simp [told, e]
  · have : (p.slot l : ℕ) ≠ b := fun e' => e (Fin.ext e')
    simp only [Pi.add_apply, onSlot, if_neg e, if_neg this, add_zero]
theorem told_zero (p : Profile) (msg w c ψ') : told p msg w c ψ' 0 = ⟨msg, w, c, 0⟩ := by simp [told]; rfl
theorem low_all (p : Profile) (msg w c ψ') : (told p msg w c ψ' p.slots).low = ψ' := funext fun l => if_pos (p.slot l).2
/-- The state before stage `st`, where both signers stand at `ph`. -/
structure Mid (key : Key) (x : Draw row) (ρ : Round row) (msg : Bytes) (w : High) (c : Chal) (st : ℕ) (ph : Phase × Told) (B : Book row five)
    (s : Seen row) (V : Vault row) : Prop where
  (key' : B.key = some key.pub) (req : B.requests[0]? = some one) (sent : B.sent first = ∅) (signed : B.signed = [msg])
  phase : ∀ j ∈ five.honest (), B.phase j first = some ph
  kept : ∀ j ∈ five.honest (), ∀ s', st ≤ s' → s' ≤ 3 → B.kept j (items.at s') = some (.bound first)
  opens : ∀ s', st ≤ s' → ∀ l, B.opens first s' l = none
  truth : B.truth first = (w, (told row msg w c (x.low key.2 ρ.J c) st).low, 0)
  (copies : V.copies first = none) (round : (s.tries first).round = ρ) (draw : V.draw s first = x)
theorem at_ne {a b : ℕ} (h : a < b) (h' : b ≤ 3) : items.at b ≠ items.at a := by
  interval_cases b <;> interval_cases a <;> simp [Plan.at, items, Plan.block]
theorem calls_phase (j a st v y l) : (B.calls j a st v y).phase l a = if l = j then some (.after st, v) else B.phase l a := by
  by_cases e : l = j <;> simp [Book.calls, Book.setPhase, Book.mark, e]
theorem calls_kept (j a st v y l z) : (B.calls j a st v y).kept l z = if l = j ∧ z = y then some .spent else B.kept l z :=
  B.mark_kept ..
theorem calls_opens (j a st v y s' l) : (B.calls j a st v y).opens a s' l = if s' = st ∧ l = j then some v else B.opens a s' l := by
  by_cases e : s' = st <;> simp [Book.calls, e, update_apply]
theorem opened_none {β : Type} [Fintype β] [Nonempty β] (h : V.copies first = none) (c v) : V.opened s first c (v : β) = pure v :=
  if_neg fun e => e.1 h

variable {σ : Setting row} {x : Draw row} {ρ : Round row} {msg : Bytes} {w : High} {c : Chal}
theorem one_ne : ¬ (1 : Fin 5) = 0 := by decide
/-- Both signers call step 7 at stage `st`. The second call opens the item by `y`. -/
theorem both_call {st v} (h : Mid key x ρ msg w c st (.before st, v) B s V) (h3 : st ≤ 3) :
    let B₁ := B.calls 0 first st v (items.at st); let B₂ := B₁.calls 1 first st v (items.at st)
    (¬ ∀ l ∈ five.honest (), B₁.opens first st l = some v) ∧ B₁.phase 1 first = some (.before st, v) ∧
      B₁.kept 1 (items.at st) = some (.bound first) ∧ (∀ l ∈ five.honest (), B₂.opens first st l = some v) ∧
      (∀ j ∈ five.honest (), B₂.phase j first = some (.after st, v)) ∧
      (∀ j ∈ five.honest (), ∀ s', st + 1 ≤ s' → s' ≤ 3 → B₂.kept j (items.at s') = some (.bound first)) ∧
      ∀ s', st + 1 ≤ s' → ∀ l, B₂.opens first s' l = none := by
  refine ⟨fun e => ?_, ?_, ?_, all_honest.2 ?_, all_honest.2 ?_, fun j hj s' a a' => ?_, fun s' a l => ?_⟩
  · have := (all_honest.1 e).2
    rw [calls_opens, if_neg fun e => one_ne e.2, h.opens st le_rfl] at this; cases this
  · rw [calls_phase, if_neg one_ne]; exact (all_honest.1 h.phase).2
  · rw [calls_kept, if_neg fun e => one_ne e.1]; exact (all_honest.1 h.kept).2 st le_rfl h3
  · simp only [calls_opens, true_and, Ne.symm one_ne, if_true, if_false, and_self]
  · simp only [calls_phase, Ne.symm one_ne, if_true, if_false, and_self]
  · simp only [calls_kept, at_ne (show st < s' from a) a', and_false, if_false]
    exact h.kept j hj s' (by omega) a'
  · simp only [calls_opens, show s' ≠ st by omega, false_and, if_false]
    exact h.opens s' (by omega) l
theorem net_opens (b : row.Slot) {k : Option (Option (Vec 6 Fq)) → Network row five α}
    (h : Mid key x ρ msg w c b (.before b, told row msg w c (x.low key.2 ρ.J c) b) B s V)
    (go : ∀ B' s', Mid key x ρ msg w c (b + 1) (.after b, told row msg w c (x.low key.2 ρ.J c) b) B' s' V →
      Net Q g key Φ (k (some (some (onSlot b (x.low key.2 ρ.J c))))) B' s' V) :
    Net Q g key Φ (act (.openBlock 0 0 b) >>= fun _ => act (.openBlock 0 1 b) >>= k) B s V := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := both_call h b.2.le
  generalize hv : told row msg w c (x.low key.2 ρ.J c) b = v at *
  have vc : v.chal = c := hv ▸ rfl
  refine Net.quiet (o := some none) (B' := B.calls 0 first b v (items.at b)) h.key' h.req
    ((act_openBlock Q _ one (all_honest.1 h.phase).1 ((all_honest.1 h.kept).1 b le_rfl b.2.le)).trans (if_neg a1)) ?_
  refine Net.asks h.key' h.req ((act_openBlock Q _ one a2 a3).trans (if_pos a4)) (by simp) fun z hz => ?_
  rw [truly, direct_low, opened_none h.copies, h.draw, h.round, vc] at hz
  obtain ⟨_, e, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
  simp only [Option.elim_some]
  refine go _ _ ⟨h.key', h.req, h.sent, h.signed, a5, a6, a7, ?_, h.copies, ?_, ?_⟩
  · simp only [update_self, Book.calls, Book.setPhase, Book.mark, h.truth, low_next]
  · simp only [Seen.note, Seen.mark, h.round]
  · simp only [Seen.note, Seen.mark, Vault.draw, ← h.draw]
theorem net_tells (b : row.Slot) {k : Network row five α} (t : row.Window (x.low key.2 ρ.J c))
    (h : Mid key x ρ msg w c (b + 1) (.after b, told row msg w c (x.low key.2 ρ.J c) b) B s V)
    (go : ∀ B', Mid key x ρ msg w c (b + 1) (.before (b + 1), told row msg w c (x.low key.2 ρ.J c) (b + 1)) B' s V → Net Q g key Φ k B' s V) :
    Net Q g key Φ (act (.tell 0 0 (onSlot b (x.low key.2 ρ.J c))) >>= fun _ =>
      act (.tell 0 1 (onSlot b (x.low key.2 ρ.J c))) >>= fun _ => k) B s V := by
  have inside (l) (e : (row.slot l : ℕ) = b) : row.above' l + 16 * 196 ≤ (onSlot b (x.low key.2 ρ.J c) l).val ∧
      (onSlot b (x.low key.2 ρ.J c) l).val + row.below' l + 16 * 196 < q := by
    rw [onSlot, if_pos (Fin.ext e)]; exact t l
  let v := told row msg w c (x.low key.2 ρ.J c) (b + 1)
  refine Net.quiet (o := some ()) (B' := B.setPhase 0 first (some (.before (b + 1), v))) h.key' h.req
    ((act_tell Q _ one (all_honest.1 h.phase).1 b.2 inside).trans (by rw [told_next])) ?_
  have p1 := ((B.setPhase_phase 0 first (some (.before (b + 1), v)) 1 first).trans (if_neg fun e => one_ne e.1)).trans (all_honest.1 h.phase).2
  refine Net.quiet (o := some ()) (B' := (B.setPhase 0 first (some (.before (b + 1), v))).setPhase 1 first (some (.before (b + 1), v)))
    h.key' h.req ((act_tell Q _ one p1 b.2 inside).trans (by rw [told_next])) (go _ { h with phase := all_honest.2 ⟨?_, ?_⟩ })
  · rw [Book.setPhase_phase, if_neg fun e => one_ne e.1.symm, Book.setPhase_phase, if_pos ⟨rfl, rfl⟩]
  · rw [Book.setPhase_phase, if_pos ⟨rfl, rfl⟩]
theorem stage_ends (b : row.Slot) {n : ℕ} (n' : ℕ) (e : b = n ∧ n + 1 = n') (t : row.Window (x.low key.2 ρ.J c))
    (h : Mid key x ρ msg w c n (.before n, told row msg w c (x.low key.2 ρ.J c) n) B s V) : Net Q g key (fun o s V =>
      Mid key x ρ msg w c n' (.before n', told row msg w c (x.low key.2 ρ.J c) n') o.2 s V) (stage b) B s V := by
  obtain ⟨rfl, rfl⟩ := e
  exact net_opens b h fun _ _ h => net_tells b t h fun _ h => Net.pure h

theorem net_last {k : Vec 5 Fq → Option (Option (Vec 5 ℤ)) → Network row five α} (t : row.Test (x.view key.2 σ ρ c))
    (h : Mid key x ρ msg w c 3 (.before 3, told row msg w c (x.low key.2 ρ.J c) 3) B s V)
    (go : ∀ B' s', B'.signed = [msg] → Net Q g key Φ (k (x.resp key.2 c) (some (some x.release))) B' s' V) :
    Net Q g key Φ (act (.openNonce 0 0) >>= fun _ => act (.openNonce 0 1) >>= fun ψ => act (.finish 0 0 ((ψ.getD none).getD 0)) >>=
      fun _ => act (.finish 0 1 ((ψ.getD none).getD 0)) >>= k ((ψ.getD none).getD 0)) B s V := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := both_call h le_rfl
  have tr := h.truth
  generalize hv : told row msg w c (x.low key.2 ρ.J c) 3 = v at *
  have vc : v.chal = c ∧ v.top = w := hv ▸ ⟨rfl, rfl⟩
  refine Net.quiet (o := some none) (B' := B.calls 0 first 3 v (items.at 3)) h.key' h.req
    ((act_openNonce Q _ one (all_honest.1 h.phase).1 ((all_honest.1 h.kept).1 3 le_rfl le_rfl)).trans (if_neg a1)) ?_
  refine Net.asks h.key' h.req ((act_openNonce Q _ one a2 a3).trans (if_pos a4)) (by simp) fun z hz => ?_
  rw [truly, direct_resp, opened_none h.copies, h.draw, vc.1] at hz
  obtain ⟨_, e, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
  simp only [Option.elim_some, Option.getD_some]
  generalize hB : Book.mk .. = B₃
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ : B₃.key = some key.pub ∧ B₃.requests[0]? = some one ∧ B₃.sent first = ∅ ∧ B₃.signed = [msg] ∧
      (∀ j ∈ five.honest (), B₃.phase j first = some (.after 3, v)) ∧ (∀ l ∈ five.honest (), B₃.opens first 3 l = some v) ∧
      (v.top, v.low, x.resp key.2 c) = B₃.truth first := by
    subst hB
    refine ⟨h.key', h.req, h.sent, h.signed, a5, a4, ?_⟩
    simp only [update_self, Book.calls, Book.setPhase, Book.mark, tr, vc.2]
  refine Net.quiet b1 b2 ((act_finish Q _ one (all_honest.1 b5).1 b6 b7 t.2).trans
    (if_neg fun e => by simpa [b3] using (all_honest.1 e).2)) (Net.act b1 b2 ?_)
  have p1 : (B₃.close 0 first).phase 1 first = some (.after 3, v) := by
    rw [Book.close, Book.setPhase_phase, if_neg fun e => one_ne e.1]; exact (all_honest.1 b5).2
  generalize hB : Book.mk .. = B₄
  obtain ⟨c1, c2, c3, c4, c5⟩ : B₄.phase 1 first = some (.after 3, v) ∧ (∀ l ∈ five.honest (), B₄.opens first 3 l = some v) ∧
      (v.top, v.low, x.resp key.2 c) = B₄.truth first ∧ 0 ∈ B₄.sent first ∧ B₄.signed = [msg] := by
    subst hB; exact ⟨p1, b6, b7, by simp, b4⟩
  rw [(act_finish Q _ one c1 c2 c3 t.2).trans (if_pos (all_honest.2 (by simp [c4])))]
  refine Ends.seq (Ends.release (Ends.pure ?_))
  have hd : V.draw (s.note (.resp first v.chal) (x.resp key.2 c)) first = x := by simp only [Seen.note, Seen.mark, Vault.draw, ← h.draw]
  simp only [Option.elim_some, hd]
  exact go _ _ c5

theorem net_tops {k : Option (Option High) → Network row five α} (h : Ready key ρ B s V) (hx : V.draw s first = x)
    (hw : x.top (s.tries first).setting ρ = w)
    (go : ∀ B' s', Mid key x ρ msg w c 0 (.topped, { msg }) B' s' V → Net Q g key Φ (k (some (some w))) B' s' V) :
    Net Q g key Φ (act (.top 0 0 msg) >>= fun _ => act (.top 0 1 msg) >>= k) B s V := by
  obtain ⟨p0, p1⟩ := all_honest.1 h.phase
  refine Net.quiet h.key h.req ((act_top Q _ one p0 h.rounds).trans (if_neg fun e => by simpa [h.tops] using (all_honest.1 e).2)) ?_
  refine Net.act h.key h.req ?_
  rw [act_top (ρ := ρ) (u := false) (v := { msg := [] }) Q _ one ?_ ?_, if_pos (all_honest.2 (by simp))]
  rotate_left
  · simp only [Book.setPhase, update_of_ne one_ne, p1]
  · exact h.rounds
  refine Ends.seq (Ends.vault (by simp) fun z hz => Ends.pure ?_)
  rw [truly, direct_settle, hx, hw] at hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
  simp only [Option.elim_some]
  refine go _ _ ⟨h.key, h.req, h.sent, congrArg (msg :: ·) h.signed, all_honest.2 ⟨?_, ?_⟩,
    fun j hj s' _ _ => h.kept j hj _ (items.names_at s'), fun s' _ l => by simp only [Book.setPhase, h.opens], ?_, h.copies,
    by simp only [Seen.note, update_self], ?_⟩
  · simp only [Book.setPhase, update_of_ne (Ne.symm one_ne), update_self]
  · simp only [Book.setPhase, update_self]
  · simp only [update_self, told_zero]
  · simp only [← hx, Vault.draw, Seen.note, update_self]
theorem net_hears {k : Network row five α} (h : Mid key x ρ msg w c 0 (.topped, { msg }) B s V) (hc : chalOf g key.pub.pk msg w = c)
    (go : ∀ B', Mid key x ρ msg w c 0 (.before 0, told row msg w c (x.low key.2 ρ.J c) 0) B' s V → Net Q g key Φ k B' s V) :
    Net Q g key Φ (act (.hear 0 0 w) >>= fun _ => act (.hear 0 1 w) >>= fun _ => k) B s V := by
  refine Net.act h.key' h.req (act_hear Q _ one (all_honest.1 h.phase).1 (Net.act h.key' h.req (act_hear Q _ one (v := { msg })
    (by simp only [Book.setPhase, update_of_ne one_ne, (all_honest.1 h.phase).2]) (go _ { h with phase := all_honest.2 ⟨?_, ?_⟩ }))))
  · simp only [Book.setPhase, update_of_ne (Ne.symm one_ne), update_self, told_zero, hc]
  · simp only [Book.setPhase, update_self, told_zero, hc]
theorem message_ends (h : Ready key ρ B s V) (hx : V.draw s first = x) (hw : x.top (s.tries first).setting ρ = w)
    (hc : chalOf g key.pub.pk msg w = c) (t : row.Test (x.view key.2 σ ρ c)) :
    Net Q g key (fun o _ _ => o.1 = (w, x.resp key.2 c, some x.release) ∧ o.2.signed = [msg]) (message msg) B s V := by
  refine net_tops (c := c) h hx hw fun B s m => net_hears m hc fun B m => ?_
  refine Net.seq ((stage_ends 0 1 ⟨rfl, rfl⟩ t.1 m).mono fun o s V m => Net.seq ((stage_ends 1 2 ⟨rfl, rfl⟩ t.1 m).mono fun o s V m =>
    Net.seq ((stage_ends 2 3 ⟨rfl, rfl⟩ t.1 m).mono fun o s V m => ?_)))
  exact net_last (k := fun ψ rel => pure (w, ψ, rel.getD none)) t m fun B' s' e => Net.pure ⟨rfl, e⟩
end NunatakCores.Witness
