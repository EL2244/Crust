import HelpersCores.Witness.Batch
/-! # An honest run with keyed locks: the steps after the message, and a run on different messages -/
noncomputable section
namespace HelpersCores.Witness
open Classical Finset Function Common Common.KeyOnly
open Nunatak.Protocol (ModPair)
open NunatakCores (Item Vault Draw Told Chal View onSlot)
open NunatakCores.Plain (Seen Scene truly chalOf direct_settle direct_low direct_resp)
open NunatakCores.Plain.Witness (crew line nine one first items all_honest one_names one_plan act_top)

variable {L : Locks} {α : Type}
/-- Steps 1 to 3 with one staged block. The result holds `(w₁, ψ', ψ)`. -/
def opening (msg : Bytes) : Calling L View := do
  let _ ← move (.same (.top 0 0 msg)); let w ← move (.same (.top 0 1 msg)); let w := (w.getD none).getD 0
  let _ ← move (.reply 0 0 w); let _ ← move (.reply 0 1 w)
  let _ ← move (.bits 0 0 0); let _ ← move (.bits 0 1 0); let a ← move (.low 0 0)
  let _ ← move (.third 0 0); let _ ← move (.third 0 1)
  let b ← move (.low 0 1); let c ← move (.low 0 2); let ψ ← move (.resp 0)
  pure (w, a.getD 0 + b.getD 0 + c.getD 0, ψ.getD 0)
/-- The sums of the locks for `j`, a call at its cover, and the test. -/
def unlock (j : Fin 25) : Calling L Unit := do
  let γ ← move (.locks 0 j); let _ ← ask (.cover first j ((γ.getD none).getD 0)); let _ ← move (.uncover 0 j)
  pure ()
/-- Step 4 on the values `u`, both covers and the release. -/
def closing (u : ModPair) : Calling L (Option (Option (Vec 5 ℤ))) := do
  let _ ← move (.fourth 0 0 u); let _ ← move (.fourth 0 1 u)
  unlock 0; unlock 1
  let rel ← move (.release 0); pure rel
/-- Steps 1 to 3 on a message for each signer, with any reply, and then `V`. -/
def apart (msg msg' : Bytes) (w : High) : Calling L (Option (Vec 6 Fq)) := do
  let _ ← move (.same (.top 0 0 msg)); let _ ← move (.same (.top 0 1 msg'))
  let _ ← move (.reply 0 0 w); let _ ← move (.reply 0 1 w); let _ ← move (.third 0 0); let _ ← move (.third 0 1)
  let v ← move (.stored 0); pure v

variable {Q : ℕ} {g : Bytes → Out} {key : Key} {K : Fin 25 → L.Key} {B : Book line crew} {c : Cells crew L} {s : Seen line} {V : Vault line}
  {Φ : α → Book line crew → Cells crew L → Seen line → Vault line → Prop} {x : Draw line} {κ : Scene line}
theorem one_ne : ¬ (1 : Fin 25) = 0 := by decide
theorem common_both {β : Type} {f : Fin 25 → Option β} {v} (h0 : f 0 = some v) (h1 : f 1 = some v) : Book.common (Γ := crew) (crew.honest ()) f = some v := by
  have e : ∃ v, ∀ l ∈ crew.honest (), f l = some v := ⟨v, all_honest.2 ⟨h0, h1⟩⟩
  rw [Book.common, dif_pos e, ← (all_honest.1 e.choose_spec).1, h0]
/-- After both replies, where signer `j` holds `v j`. -/
structure Mid (κ : Scene line) (v : Fin 25 → Told) (sg : List Bytes) (t : View) (op : Set (Item line)) (B : Book line crew) : Prop where
  (req : B.requests[0]? = some one) (rounds : B.rounds first = some κ) (signed : B.signed = sg) (truth : B.truth first = t)
  (phase : ∀ j ∈ crew.honest (), B.phase j first = some (.before 0, v j)) (replies : ∀ j ∈ crew.honest (), B.replies first j = some (v j))
  (usable : ∀ j ∈ crew.honest (), B.Usable j first items.Names) (opened : B.opened first = op) (bared : first ∉ B.bared)
variable {v : Fin 25 → Told} {sg t op}
theorem spend_mem (j P l y) : y ∈ (B.spend j first P).spentFor first l ↔ y ∈ B.spentFor first l ∨ l = j ∧ P y := by
  by_cases e : l = j <;> simp [Book.spend, e]
theorem Mid.spend (h : Mid κ v sg t op B) (j P) : Mid κ v sg t op (B.spend j first P) := { h with
  usable := fun l hl y hy => by
    rw [spend_mem, show (B.spend j first P).kept l y = _ from B.toBook.mark_kept ..]
    split_ifs with e
    exacts [.inr (.inr ⟨e.1, e.2.1⟩), (h.usable l hl y hy).imp_right .inl] }
theorem can_replies {k : Calling L α} {m : Fin 25 → Bytes} (w : High) (req : B.requests[0]? = some one) (rd : B.rounds first = some κ)
    (ph : ∀ j ∈ crew.honest (), B.phase j first = some (.topped, { msg := m j })) (kept : ∀ j ∈ crew.honest (), ∀ y, items.Names y → B.kept j y = some (.bound first))
    (bared : first ∉ B.bared) (go : ∀ B', Mid κ (fun j => ⟨m j, w, chalOf g key.pub.pk (m j) w, 0⟩) B.signed (B.truth first) (B.opened first) B' →
      Can Q g key K Φ k B' c s V) : Can Q g key K Φ (move (.reply 0 0 w) >>= fun _ => move (.reply 0 1 w) >>= fun _ => k) B c s V := by
  obtain ⟨p0, p1⟩ := all_honest.1 ph
  refine Can.quiet ((step_move req _).trans (by simp only [Book.move, p0]; rfl)) ?_
  refine Can.quiet ((step_move (by exact req) _).trans (by
    simp only [Book.move, Book.base, NunatakCores.Plain.Book.setPhase, update_of_ne one_ne, p1]; rfl)) (go _ ?_)
  exact ⟨req, rd, rfl, rfl, all_honest.2 (by simp [chalOf]), all_honest.2 (by simp [chalOf]), fun j hj y hy => .inl (kept j hj y hy), rfl, bared⟩
theorem can_third {k : Calling L α} (j) (hj : j ∈ crew.honest ()) (h : Mid κ v sg t op B)
    (go : ∀ B', Mid κ v sg t op B' → (∀ l, l ∈ B'.third first ↔ l = j ∨ l ∈ B.third first) →
      (∀ l y, y ∈ B'.spentFor first l ↔ y ∈ B.spentFor first l ∨ l = j ∧ items.Names y) → Can Q g key K Φ k B' c s V) :
    Can Q g key K Φ (move (.third 0 j) >>= fun _ => k) B c s V := by
  refine Can.quiet ((step_move h.req _).trans (by
    simp only [Book.move, h.phase j hj]; exact if_pos (c := B.Usable j first (one.Names 0 0)) fun y hy => h.usable j hj y (one_names.1 hy).2)) ?_
  exact go _ { h.spend j (one.Names 0 0) with } (by simp) fun l y => (spend_mem j (one.Names 0 0) l y).trans (by simp [one_names])
/-- The secrets behind a settled attempt. -/
structure Behind (key : Key) (κ : Scene line) (x : Draw line) (s : Seen line) (V : Vault line) : Prop where
  (copies : V.copies first = none) (round : s.scene nine key.1.2 first (s.tries first).known = κ) (draw : s.draw V first = x)
theorem opened_none {β : Type} [Fintype β] [Nonempty β] (h : V.copies first = none) (c v) : s.opened V first c (v : β) = pure v := if_neg fun e => e.1 h
variable {u : Told}
theorem can_low (b : line.Slot) {k : Option (Vec 6 Fq) → Calling L α} (h : Mid κ (fun _ => u) sg t op B) (bh : Behind key κ x s V)
    (sp : ∀ l ∈ crew.honest (), Item.block (first, b) ∈ B.spentFor first l) (new : Item.block (first, b) ∉ op)
    (go : ∀ B' s', Mid κ (fun _ => u) sg (t.1, t.2.1 + onSlot b (κ.low x key.2 u.chal), t.2.2) (insert (.block (first, b)) op) B' → Behind key κ x s' V →
      B'.spentFor = B.spentFor → B'.third = B.third → Can Q g key K Φ (k (some (onSlot b (κ.low x key.2 u.chal)))) B' c s' V) :
    Can Q g key K Φ (move (.low 0 b) >>= k) B c s V := by
  obtain ⟨r0, r1⟩ := all_honest.1 h.replies
  refine Can.asks (y := .low first b u.chal) ((step_move h.req _).trans (by
    simp only [Book.move, show Book.common (crew.honest one.crew) (B.replies (0, 0)) = some u from common_both r0 r1, Option.elim_some]
    exact if_pos ⟨.inl sp, h.opened ▸ new⟩)) (by simp) (z := (onSlot b (κ.low x key.2 u.chal), V)) ?_ ?_
  · rw [truly, direct_low, opened_none bh.copies, bh.draw, bh.round]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩
  simp only [Option.elim_some]
  refine go _ _ ?_ ⟨bh.copies, bh.round, ?_⟩ rfl rfl
  · exact { h with truth := by simp [h.truth], opened := by simp [h.opened, one_plan, items, NunatakCores.Plan.block] }
  · simp only [Seen.note, Seen.mark, Seen.draw, ← bh.draw]

/-- After step 3 on one view, where all sums have shown. -/
structure Shown (κ : Scene line) (u : Told) (sg : List Bytes) (t : View) (B : Book line crew) : Prop where
  (req : B.requests[0]? = some one) (rounds : B.rounds first = some κ) (signed : B.signed = sg) (truth : B.truth first = t)
  (replies : ∀ j ∈ crew.honest (), B.replies first j = some u) (opened : ∀ y, items.Names y → y ∈ B.opened first)
theorem opening_ends {msg : Bytes} (h : Ready key κ x B s V) : let w := κ.top x; let u : Told := ⟨msg, w, chalOf g key.pub.pk msg w, 0⟩
    Can Q g key K (fun o B c' s V => c' = c ∧ o = κ.view x key.2 u.chal ∧ Shown κ u [msg] o B ∧ s.draw V first = x ∧
      ∀ j ∈ crew.honest (), B.phase j first = some (.before 0, u) ∧ j ∈ B.third first) (opening msg) B c s V := by
  intro w u
  obtain ⟨p0, p1⟩ := all_honest.1 h.phase
  refine Can.quiet (step_same (x := .top 0 0 msg) h.req ((act_top nine Q g _ one p0 h.rounds).trans
    (if_neg fun e => by simpa [h.tops] using (all_honest.1 e).2))) ?_
  refine Can.asks (y := .settle first msg κ.known) ((step_same (x := .top 0 1 msg) (by exact h.req)
    ((act_top (κ := κ) (v := { msg := [] }) nine Q g _ one (by simp only [NunatakCores.Plain.Book.setPhase, update_of_ne one_ne, p1]) (by exact h.rounds)).trans
      (if_pos (all_honest.2 (by simp))))).trans (lift_ask _)) (by simp) (z := ((w, u.chal), V))
    (by rw [truly, direct_settle, h.draw, h.scene]; simp only [PMF.mem_support_pure_iff, w, u]) ?_
  simp only [Option.elim_some, Option.getD_some]
  have bh : Behind key κ x (s.note (.settle first msg κ.known) (w, u.chal)) V :=
    ⟨h.copies, by rw [← h.scene]; simp only [Seen.note, Seen.scene, update_self], by simp only [← h.draw, Seen.draw, Seen.note, update_self]⟩
  refine can_replies (m := fun _ => msg) (κ := κ) w h.req h.rounds (all_honest.2 (by simp [NunatakCores.Plain.Book.setPhase])) h.kept h.bared fun B₀ m => ?_
  simp only [update_self, show (B.toBook.setPhase 0 (0, 0) (some (.topped, { msg }))).signed = _ from h.signed, h.opened] at m
  have names (b : line.Slot) : items.Names (.block (first, b)) := .inr ⟨b, rfl⟩
  refine Can.quiet ((step_move m.req _).trans (by
    simp only [Book.move, (all_honest.1 m.phase).1]; exact if_pos (by rintro _ rfl; exact (all_honest.1 m.usable).1 _ (names 0)))) ?_
  have m₁ := m.spend 0 (· = Item.block (first, 0))
  refine Can.quiet ((step_move (by exact m.req) _).trans (by
    simp only [Book.move, show (B₀.spend 0 (0, 0) (· = Item.block ((one.plan 0 0).block 0))).phase 1 (0, 0) = _ from (all_honest.1 m₁.phase).2]
    exact if_pos (by rintro _ rfl; exact (all_honest.1 m₁.usable).2 _ (names 0)))) ?_
  refine can_low 0 (m₁.spend 1 (· = Item.block (first, 0))) bh (all_honest.2 (by simp [spend_mem, one_plan, items, NunatakCores.Plan.block])) (by simp) fun B s m bh _ _ => ?_
  refine can_third 0 (by decide) m fun B₁ m t₁ s₁ => can_third 1 (by decide) m fun B₂ m t₂ s₂ => ?_
  have sp (y) (hy : items.Names y) : ∀ l ∈ crew.honest (), y ∈ B₂.spentFor first l := all_honest.2 (by simp [s₁, s₂, hy])
  have th : ∀ l ∈ crew.honest (), l ∈ B₂.third first := all_honest.2 (by simp [t₁, t₂])
  refine can_low 1 m bh (sp _ (names 1)) (by simp) fun B s m bh e e' => can_low 2 m bh (e ▸ sp _ (names 2)) (by simp) fun B s m bh f f' => ?_
  obtain ⟨r0, r1⟩ := all_honest.1 m.replies
  refine Can.asks (y := .resp first u.chal) ((step_move m.req _).trans (by
    simp only [Book.move, show Book.common (crew.honest one.crew) (B.replies (0, 0)) = some u from common_both r0 r1, Option.elim_some]
    exact if_pos ⟨.inl (f ▸ e ▸ sp _ (.inl rfl)), by simp [m.opened]⟩)) (by simp) (z := (x.resp key.2 u.chal, V))
    (by rw [truly, direct_resp, opened_none bh.copies, bh.draw]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩) ?_
  have all (ψ' : Vec 6 Fq) : onSlot (p := line) 0 ψ' + onSlot (p := line) 1 ψ' + onSlot (p := line) 2 ψ' = ψ' := funext fun i => by
    exact (show ∀ (b : Fin 3) (y : Fq), (if b = 0 then y else 0) + (if b = 1 then y else 0) + (if b = 2 then y else 0) = y from fun b y => by
      fin_cases b <;> simp) _ _
  refine Can.pure ⟨rfl, by simp only [Option.elim_some, Option.getD_some, all, Scene.view, w, u], ⟨m.req, m.rounds, m.signed, by simp [m.truth], m.replies, ?_⟩,
    by simp only [Seen.note, Seen.mark, Seen.draw, ← bh.draw], fun j hj => ⟨m.phase j hj, f' ▸ e' ▸ th j hj⟩⟩
  rintro y (rfl | ⟨b, rfl⟩)
  · simp [one_plan]
  · fin_cases b <;> simp [m.opened, items, NunatakCores.Plan.block]

theorem unlock_ends (j : Fin 25) (hj : j ∈ crew.honest ()) {a : ModPair} (h : Shown κ u sg (u.top, a.2, a.1) B) (ans : ∀ l ∈ crew.honest (), B.answers first l = some a)
    (new : (c (first, j)).shut = none) : Can Q g key K (fun _ B' c' s' V' => Shown κ u sg (u.top, a.2, a.1) B' ∧ B'.answers = B.answers ∧
      (∀ l, l ∈ B'.uncovered first ↔ l = j ∨ l ∈ B.uncovered first) ∧ (∀ l, l ≠ j → c' (first, l) = c (first, l)) ∧ s' = s ∧ V' = V) (unlock j) B c s V := by
  obtain ⟨r0, r1⟩ := all_honest.1 h.replies
  obtain ⟨a0, a1⟩ := all_honest.1 ans
  refine Can.locks ((step_move h.req _).trans ((if_pos ⟨hj, fun l hl => by simp [ans l hl]⟩).trans (by
    simp only [show Book.common (crew.honest one.crew) (B.replies (0, 0)) = some u from common_both r0 r1,
      show Book.common (crew.honest one.crew) (B.answers (0, 0)) = some a from common_both a0 a1, h.rounds]
    exact if_pos fun y hy => h.opened y (one_names.1 hy).2))) (by
      simp only [Cell.real, new, if_true]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩) ?_
  refine Can.locks (y := ((first, j), .cover _)) rfl ((PMF.mem_support_pure_iff _ _).2 rfl) ?_
  refine Can.locks (y := ((first, j), .bare)) (step_move h.req _) ((PMF.mem_support_pure_iff _ _).2 rfl) (Can.pure ?_)
  dsimp only
  rw [if_pos (by simp [h.truth])]
  exact ⟨{ h with }, rfl, by simp, fun l hl => by simp [hl], rfl, rfl⟩
theorem closing_ends {a : ModPair} (h : Shown κ u sg (u.top, a.2, a.1) B) (test : κ.Test nine key.pub.2 u.chal (u.top, a.2, a.1))
    (ph : ∀ j ∈ crew.honest (), B.phase j first = some (.before 0, u) ∧ j ∈ B.third first) (new : ∀ j, (c (first, j)).shut = none) :
    Can Q g key K (fun o B _ _ _ => o = some (some (s.draw V first).release) ∧ B.signed = sg) (closing a) B c s V := by
  obtain ⟨p0, p1⟩ := all_honest.1 ph
  refine Can.quiet ((step_move h.req _).trans (by simp only [Book.move, p0.1, h.rounds, p0.2, test, and_self, if_true]; rfl)) ?_
  have q1 : (B.toBook.close 0 first).phase 1 first = some (.before 0, u) := by
    rw [NunatakCores.Plain.Book.close, NunatakCores.Plain.Book.setPhase_phase, if_neg fun e => one_ne e.1]; exact p1.1
  refine Can.quiet ((step_move (by exact h.req) _).trans (by
    simp only [Book.move, Book.base, q1, show (B.toBook.close 0 first).rounds first = _ from h.rounds, p1.2, test, and_self, if_true]; rfl)) ?_
  generalize hB : Book.mk .. = B₀
  obtain ⟨h₀, a₀⟩ : Shown κ u sg (u.top, a.2, a.1) B₀ ∧ ∀ l ∈ crew.honest (), B₀.answers first l = some a := by
    subst hB; exact ⟨{ h with }, all_honest.2 (by simp)⟩
  refine Can.seq ((unlock_ends 0 (by decide) h₀ a₀ (new 0)).mono ?_)
  rintro _ B₁ c₁ _ _ ⟨h₁, a₁, u₁, n₁, rfl, rfl⟩
  refine Can.seq ((unlock_ends 1 (by decide) h₁ (a₁ ▸ a₀) (n₁ 1 one_ne ▸ new 1)).mono ?_)
  rintro _ B₂ c₂ _ _ ⟨h₂, -, u₂, -, rfl, rfl⟩
  exact Can.needs (y := .old (.release first)) ((step_move h₂.req _).trans (if_pos (all_honest.2 (by simp [u₁, u₂]))))
    (z := ((_, _), c₂)) ((PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩) (Can.pure ⟨rfl, h₂.signed⟩)
theorem closing_view {msg d} (h : Shown κ ⟨msg, κ.top x, d, 0⟩ sg (κ.view x key.2 d) B) (test : κ.Test nine key.pub.2 d (κ.view x key.2 d))
    (ph : ∀ j ∈ crew.honest (), B.phase j first = some (.before 0, ⟨msg, κ.top x, d, 0⟩) ∧ j ∈ B.third first) (new : ∀ j, (c (first, j)).shut = none) :
    Can Q g key K (fun o B _ _ _ => o = some (some (s.draw V first).release) ∧ B.signed = sg) (closing ((κ.view x key.2 d).2.2, (κ.view x key.2 d).2.1)) B c s V :=
  closing_ends h test ph new

theorem apart_ends {msg msg' : Bytes} (ne : msg ≠ msg') (w : High) (h : Ready key κ x B s V) :
    Can Q g key K (fun o B _ _ _ => o = some (stored κ key.1.2 x.items) ∧ B.signed = []) (apart msg msg' w) B c s V := by
  obtain ⟨p0, p1⟩ := all_honest.1 h.phase
  refine Can.quiet (step_same (x := .top 0 0 msg) h.req ((act_top nine Q g _ one p0 h.rounds).trans
    (if_neg fun e => by simpa [h.tops] using (all_honest.1 e).2))) ?_
  refine Can.quiet (step_same (x := .top 0 1 msg') (by exact h.req)
    ((act_top (κ := κ) (v := { msg := [] }) nine Q g _ one (by simp only [NunatakCores.Plain.Book.setPhase, update_of_ne one_ne, p1]) (by exact h.rounds)).trans
      (if_neg fun e => ne (by simpa using (all_honest.1 e).1)))) ?_
  refine can_replies (m := fun j => if j = 0 then msg else msg') (κ := κ) w h.req h.rounds (all_honest.2 (by simp [NunatakCores.Plain.Book.setPhase]))
    h.kept h.bared fun B m => can_third 0 (by decide) m fun B₁ m t₁ _ => can_third 1 (by decide) m fun B₂ m t₂ _ => ?_
  refine Can.needs (y := .stored items κ) ((step_move m.req _).trans (by
    simp only [Book.move, m.rounds, Option.elim_some]
    refine if_pos ⟨all_honest.2 (by simp [t₁, t₂]), dif_neg ?_, m.bared⟩
    rintro ⟨v, e⟩
    have := ((all_honest.1 m.replies).1.symm.trans (all_honest.1 e).1).trans ((all_honest.1 e).2.symm.trans (all_honest.1 m.replies).2)
    exact ne (by simpa using congrArg (Option.map (·.msg)) this))) (z := ((_, _), c)) (mem_lawWith_pure.2 rfl) (Can.pure ⟨by rw [h.whole], m.signed.trans h.signed⟩)
end HelpersCores.Witness
