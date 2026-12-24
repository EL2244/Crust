import NunatakCores.Plain.Proof.Detach.Near
/-! # Off `E_k` nothing else reads the items of attempt `k`, so it may read copies -/
noncomputable section
namespace NunatakCores.Plain
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q k : ℕ} {s : Seen p} {x : Ask p} {V V' : Vault p}

/-- Attempt `k` names the item. -/
def Seen.Of (k : ℕ) (s : Seen p) (y : Item p) : Prop := ∃ a, (s.tries a).number = some k ∧ (s.tries a).plan.Names y
theorem Seen.Of.note (h : s.Allows ω Q x) (r : x.Shows) {y : Item p} (l : s.Of k y) : (s.note x r).Of k y := by
  obtain ⟨a, ha, hy⟩ := l
  obtain ⟨e1, e2, -⟩ := Seen.note_entered h r (a := a) (by simp [ha])
  exact ⟨a, e1.trans ha, e2 ▸ hy⟩
/-- An item of attempt `k` in a state that names another attempt, or none, gives `E_k`. -/
theorem Seen.Of.lost {y : Item p} (l : s.Of k y) {t : Hold} (e : s.hold y = t)
    (h : ∀ a, (s.tries a).number = some k → t ≠ .held a ∧ t ≠ .spoiled a ∧ ∀ c, t ≠ .read a c) : s.Lost k := by
  obtain ⟨a, ha, hy⟩ := l
  exact ⟨a, y, ha, hy, e ▸ (h a ha).1, e ▸ (h a ha).2.1, fun c _ => e ▸ (h a ha).2.2 c⟩

/-- The first vault holds the values of attempt `k` in its items, and the second in copies. -/
structure Split (k : ℕ) (s : Seen p) (V V' : Vault p) : Prop where
  masks : V.masks = V'.masks
  dithers : V.dithers = V'.dithers
  copies : ∀ a, (s.tries a).number ≠ some k → V.copies a = V'.copies a
  blank : ∀ a, (s.tries a).number = none → V.copies a = none
  mine : ∀ a, (s.tries a).number = some k → V.copies a = none ∧ V'.copies a = some (V.items (s.tries a).plan)
  nonces : ∀ n, ¬ s.Of k (.nonce n) → V.nonces n = V'.nonces n
  cores : ∀ b, ¬ s.Of k (.block b) → V.cores b = V'.cores b

theorem Split.note (h : s.Allows ω Q x) (r : x.Shows) (hx : ∀ a π, x ≠ .enter a π) (n : Split k s V V') :
    Split k (s.note x r) V V' := by
  have st (a) := Seen.note_static (s := s) r (hx a)
  exact ⟨n.masks, n.dithers, fun a ha => n.copies a ((st a).1 ▸ ha), fun a ha => n.blank a ((st a).1 ▸ ha),
    fun a ha => (st a).2.1 ▸ n.mine a ((st a).1 ▸ ha), fun m hm => n.nonces m fun l => hm (l.note h r),
    fun b hb => n.cores b fun l => hb (l.note h r)⟩
theorem Split.items (n : Split k s V V') {π : Plan p} (h : ∀ y, π.Names y → ¬ s.Of k y) : V.items π = V'.items π := by
  simp only [Vault.items, n.nonces _ (h _ π.names_nonce), fun b => n.cores _ (h _ (π.names_block b))]
theorem Split.draw_mine (n : Split k s V V') {a : Name} (h : (s.tries a).number = some k) : s.draw V a = s.draw V' a := by
  simp only [Seen.draw, n.masks, n.dithers, n.mine a h, Option.getD_none, Option.getD_some]
theorem Split.draw (n : Split k s V V') (d : ¬ s.Lost k) {a : Name} {t : Hold} (all : s.All a t)
    (ht : t = .held a ∨ ∃ c, t = .read a c) : s.draw V a = s.draw V' a := by
  by_cases e : (s.tries a).number = some k
  · exact n.draw_mine e
  · simp only [Seen.draw, n.masks, n.dithers, n.copies a e]
    rw [n.items fun y hy l => d (l.lost (all y hy) fun a' ha' => ?_)]
    have : a ≠ a' := fun e' => e (e' ▸ ha')
    rcases ht with rfl | ⟨c, rfl⟩ <;> simp [this]
/-- A nonce that attempt `k` does not name is set to one value in both vaults. -/
theorem Split.renew (n : Split k s V V') {m : Name} (y : Nonce p) (h : ∀ a, (s.tries a).number = some k → (s.tries a).plan.nonce ≠ m) :
    Split k s { V with nonces := update V.nonces m y } { V' with nonces := update V'.nonces m y } := by
  refine ⟨n.masks, n.dithers, n.copies, n.blank, fun a ha => ⟨(n.mine a ha).1, (n.mine a ha).2.trans ?_⟩, fun m' hm => ?_, n.cores⟩
  · show some (V.nonces (s.tries a).plan.nonce, _) = some (update V.nonces m y (s.tries a).plan.nonce, _)
    rw [update_of_ne (h a ha)]
  · simp only [update_apply, n.nonces m' hm]
/-- An entry other than that of attempt `k`. -/
theorem Split.enter {a π} (h : s.Allows ω Q (.enter a π)) (o : Vec 6 Fq) (n : Split k s V V') (hk : s.count ≠ k)
    (y : Draw p) : Split k (s.note (.enter a π) o) (V.keep a y) (V'.keep a y) ∧
      Split k (s.note (.enter a π) o) (V.copy a y) (V'.copy a y) := by
  have st (a') (e : a' ≠ a) := Seen.note_static (s := s) (x := .enter a π) o (a := a') fun _ e' => e (by cases e'; rfl)
  have new : (s.tries a).number ≠ some k := by simp [h.1]
  have num : ((s.note (.enter a π) o).tries a).number = some s.count := by simp [Seen.note]
  have ne {a'} (ha : ((s.note (.enter a π) o).tries a').number = none) : a' ≠ a := by rintro rfl; simp [num] at ha
  have ne' {a'} (ha : ((s.note (.enter a π) o).tries a').number = some k) : a' ≠ a := by
    rintro rfl; rw [num] at ha; exact hk (Option.some.inj ha)
  have c (a') (ha : ((s.note (.enter a π) o).tries a').number ≠ some k) : V.copies a' = V'.copies a' := by
    by_cases e : a' = a
    · exact e ▸ n.copies a new
    · exact n.copies a' ((st a' e).1 ▸ ha)
  refine ⟨⟨by simp [Vault.keep, n.masks], by simp [Vault.keep, n.dithers], c, fun a' ha => n.blank a' ((st a' (ne ha)).1 ▸ ha),
    fun a' ha => (st a' (ne' ha)).2.1 ▸ n.mine a' ((st a' (ne' ha)).1 ▸ ha), fun m hm => n.nonces m fun l => hm (l.note h o),
    fun b hb => n.cores b fun l => hb (l.note h o)⟩,
    by simp [Vault.copy, Vault.keep, n.masks], by simp [Vault.copy, Vault.keep, n.dithers], fun a' ha => ?_, fun a' ha => ?_,
    fun a' ha => ?_, fun m hm => n.nonces m fun l => hm (l.note h o), fun b hb => n.cores b fun l => hb (l.note h o)⟩
  · simp only [Vault.copy, update_apply, c a' ha]
  · simp only [Vault.copy, update_of_ne (ne ha)]; exact n.blank a' ((st a' (ne ha)).1 ▸ ha)
  · simp only [Vault.copy, update_of_ne (ne' ha)]; exact (st a' (ne' ha)).2.1 ▸ n.mine a' ((st a' (ne' ha)).1 ▸ ha)
/-- The entry of attempt `k`. -/
theorem Split.enter_mine (w : s.Wf ω Q) {a π} (h : s.Allows ω Q (.enter a π)) (o : Vec 6 Fq) (n : Split k s V V')
    (hk : s.count = k) (y : Draw p) : Split k (s.note (.enter a π) o) (V.plant a π y) (V'.copy a y) := by
  have st (a') (e : a' ≠ a) := Seen.note_static (s := s) (x := .enter a π) o (a := a') fun _ e' => e (by cases e'; rfl)
  have num : ((s.note (.enter a π) o).tries a).number = some k := by simp [Seen.note, hk]
  have plan : ((s.note (.enter a π) o).tries a).plan = π := by simp [Seen.note]
  have of {y} (hy : π.Names y) : (s.note (.enter a π) o).Of k y := ⟨a, num, by rw [plan]; exact hy⟩
  refine ⟨by simp [Vault.plant, Vault.copy, Vault.keep, n.masks], by simp [Vault.plant, Vault.copy, Vault.keep, n.dithers],
    fun a' ha => ?_, fun a' ha => ?_, fun a' ha => ?_, fun m hm => ?_, fun b hb => ?_⟩
  · have e : a' ≠ a := by rintro rfl; exact ha num
    simp only [Vault.copy, update_of_ne e]; exact n.copies a' ((st a' e).1 ▸ ha)
  · have e : a' ≠ a := by rintro rfl; simp [num] at ha
    exact n.blank a' ((st a' e).1 ▸ ha)
  · by_cases e : a' = a
    · subst e
      refine ⟨n.blank a' h.1, ?_⟩
      simp [plan, Vault.copy, Vault.plant, Vault.items, Plan.block]
    · exact absurd (w.below a' k ((st a' e).1 ▸ ha)) (by omega)
  · have e : m ≠ π.nonce := by rintro rfl; exact hm (of π.names_nonce)
    simp only [Vault.plant, update_of_ne e]; exact n.nonces m fun l => hm (l.note h o)
  · have e : b ≠ π.block b.2 := fun e => hb (of (.inr ⟨b.2, congrArg _ e⟩))
    simp only [Vault.plant, if_neg e]; exact n.cores b fun l => hb (l.note h o)

theorem value_keep (g : Bytes → Out) (key : Key) {α : Type} (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value ω Q (answer ω g key (mix ω key.1.2 k (redrawEntry ω key.1.2))) {} D (fun r => F r * ind (¬ r.2.Lost k)) ≤
      value ω Q (answer ω g key (mix ω key.1.2 k (copyEntry ω key.1.2))) {} D (fun r => F r * ind (¬ r.2.Lost k)) := by
  refine value_le (Rel := Split k) (Doom := (·.Lost k)) (fun x s r w h d => d.note w h r) ?_
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => (nomatch h), fun _ _ => rfl, fun _ _ => rfl⟩ D
    (fun r => mul_le_one' (one r) (ind_le_one _)) fun a s w d => by rw [ind_neg (not_not.2 d), mul_zero]
  intro x s V V' w h n d
  have still {x : Ask p} (h : s.Allows ω Q x) (hx : ∀ a π, x ≠ .enter a π) (r : x.Shows) :
      (s.note x r).Lost k ∨ r = r ∧ Split k (s.note x r) V V' := .inr ⟨rfl, n.note h r hx⟩
  have opening {x : Ask p} {a : Name} {c : Chal} {y : Item p} (e : (s.tries a).number = some k) (hy : (s.tries a).plan.Names y)
      (hc : (s.tries a).chal ≠ some c) (r : x.Shows) (e1 : (s.note x r).tries = s.tries) (e2 : (s.note x r).hold y = .read a c) :
      (s.note x r).Lost k :=
    ⟨a, y, e1 ▸ e, e1 ▸ hy, e2 ▸ nofun, e2 ▸ nofun, fun c' hc' => by
      rw [e2]; intro e'; cases e'; exact hc (e1 ▸ hc')⟩
  have true {β : Type} [Fintype β] [Nonempty β] {a : Name} {c : Chal} (U : Vault p) (hc : (s.tries a).chal = some c) (v : β) :
      s.opened U a c v = pure v := if_neg fun e => e.2 hc
  cases x with
  | nonce m v v' U =>
    refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro y _ rfl
    exact .inr ⟨rfl, (n.note h (arcOf y v' U) nofun).renew y fun a ha (e : (s.tries a).plan.nonce = m) =>
      (w.born a _ (by simp [show (s.tries a).number = some k from ha]) (Plan.names_nonce _)).1 (e ▸ h.1)⟩
  | early m v =>
    refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro y _ rfl
    exact .inr ⟨rfl, (n.note h () nofun).renew y fun a ha (e : (s.tries a).plan.nonce = m) =>
      (w.born a _ (by simp [show (s.tries a).number = some k from ha]) (Plan.names_nonce _)).1 (e ▸ h)⟩
  | arc m v U =>
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨na, pa⟩ := w.holder ha
    rw [direct_arc, direct_arc, Seen.holder_eq ha]
    by_cases e : (s.tries a).number = some k
    · rw [n.draw_mine e, if_pos (n.mine a e).1, if_neg (by rw [(n.mine a e).2]; nofun), ← PMF.bind_const (Born.again _) (.pure _)]
      refine .map (f := fun _ => (_, V)) ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro y _ rfl
      have f := n.note h (arcOf (s.draw V' a).items.1 v U) nofun
      refine .inr ⟨rfl, f.masks, f.dithers, f.copies, f.blank, f.mine, fun m' hm => ?_, f.cores⟩
      have : m' ≠ m := by rintro rfl; exact hm ⟨a, e, pa ▸ Plan.names_nonce _⟩
      exact (f.nonces m' hm).trans (update_of_ne this ..).symm
    · have off : ¬ s.Of k (.nonce m) := fun l => d (l.lost ha fun a' ha' => by simpa using fun e' : a = a' => e (e' ▸ ha'))
      have : (s.draw V a).items.1 = (s.draw V' a).items.1 := by
        simp only [Seen.draw, n.copies a e]
        cases V'.copies a
        · simp only [Option.getD_none, Vault.items, pa, n.nonces m off]
        · rfl
      rw [this, n.copies a e]
      split_ifs
      · exact .pure (still h nofun _)
      · refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
        rintro y _ rfl
        exact .inr ⟨rfl, (n.note h _ nofun).renew y fun a' ha' e' => off ⟨a', ha', e' ▸ Plan.names_nonce _⟩⟩
  | block b v =>
    refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro y _ rfl
    have e := n.note h () nofun
    refine .inr ⟨rfl, e.masks, e.dithers, e.copies, e.blank, fun a ha => ?_, e.nonces, fun b' hb => ?_⟩
    · have this (b' : p.Slot) : (s.tries a).plan.block b' ≠ b := by
        rintro rfl; exact (w.born a _ (by simp [show (s.tries a).number = some k from ha]) (Plan.names_block _ _)).1 h
      refine ⟨(e.mine a ha).1, (e.mine a ha).2.trans ?_⟩
      show some (_, fun b' => V.cores ((s.tries a).plan.block b')) = some (_, fun b' => update V.cores b y ((s.tries a).plan.block b'))
      simp only [update_of_ne (this _)]
    · simp only [update_apply, e.cores b' hb]
  | enter a π =>
    rw [direct_enter, direct_enter]
    simp only [mix]
    split_ifs with h1 h2
    · refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro y _ rfl
      exact .inr ⟨rfl, (n.enter h _ h1.ne y).2⟩
    · refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro y _ rfl
      exact .inr ⟨rfl, n.enter_mine w h _ h2 y⟩
    · by_cases e : ∃ y, π.Names y ∧ s.Of k y
      · obtain ⟨y, hy, l⟩ := e
        refine .of_forall _ fun _ _ r => .inl ((l.note h r.1).lost (t := .held a) (if_pos hy) fun a' ha => ?_)
        have : a ≠ a' := by rintro rfl; simp [Seen.note] at ha; exact h2 ha
        simp [this]
      · simp only [trueEntry, n.items fun y hy l => e ⟨y, hy, l⟩]
        refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
        rintro y _ rfl
        exact .inr ⟨rfl, (n.enter h _ h2 y).1⟩
  | showNonce m =>
    by_cases e : s.Of k (.nonce m)
    · exact .pure (.inl ((e.note h _).lost (t := .shown) (if_pos rfl) fun _ _ => by simp))
    · rw [direct_showNonce, direct_showNonce, n.nonces m e]; exact .pure (still h nofun _)
  | showBlock b =>
    by_cases e : s.Of k (.block b)
    · exact .pure (.inl ((e.note h _).lost (t := .shown) (if_pos rfl) fun _ _ => by simp))
    · rw [direct_showBlock, direct_showBlock, n.cores b e]; exact .pure (still h nofun _)
  | spoil a => rw [direct_spoil, direct_spoil, n.draw d h.2 (.inl rfl)]; exact .pure (still h nofun _)
  | settle a msg ρ => rw [direct_settle, direct_settle, n.draw d h.2.1 (.inl rfl)]; exact .pure (still h nofun _)
  | low a b c =>
    rw [direct_low, direct_low]
    by_cases e : (s.tries a).number = some k
    · by_cases hc : (s.tries a).chal = some c
      · rw [true V hc, true V' hc, n.draw_mine e]; exact coupled_reply rfl (still h nofun)
      · exact .of_forall _ fun _ _ r => .inl (opening e (Plan.names_block _ b) hc r.1 rfl (if_pos rfl))
    · refine coupled_reply (opened_map (by rw [n.copies a e]) c _ (onSlot_low ?_ ..)) (still h nofun)
      have := n.cores _ fun l => d (l.lost h.2 fun a' ha => by simpa using fun e' : a = a' => e (e' ▸ ha))
      simp only [Seen.draw, n.copies a e]
      cases V'.copies a
      exacts [this, rfl]
  | resp a c =>
    rw [direct_resp, direct_resp]
    by_cases e : (s.tries a).number = some k
    · by_cases hc : (s.tries a).chal = some c
      · rw [true V hc, true V' hc, n.draw_mine e]; exact coupled_reply (f := id) (f' := id) rfl (still h nofun)
      · exact .of_forall _ fun _ _ r => .inl (opening e (Plan.names_nonce _) hc r.1 rfl (if_pos rfl))
    · refine coupled_reply (f := id) (f' := id) (opened_map (by rw [n.copies a e]) c _ ?_) (still h nofun)
      have := n.nonces _ fun l => d (l.lost h.2 fun a' ha => by simpa using fun e' : a = a' => e (e' ▸ ha))
      simp only [id, Draw.resp, Seen.draw, n.copies a e]
      cases V'.copies a
      · simp only [Option.getD_none, Vault.items, this]
      · rfl
  | release a =>
    obtain ⟨c, -, all⟩ := id h
    rw [direct_release, direct_release, n.draw d all (.inr ⟨c, rfl⟩)]
    exact .pure (still h nofun _)
end NunatakCores.Plain
