import NunatakCores.Plain.Proof.Store.Record
import NunatakCores.Plain.Proof.Store.Link
/-! # The items of an attempt are unread when it starts, so they may be drawn again -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store hiding lawOf laws laws_setting Mode modes mix_eq Copied home putItems getDraw reading entering lowOf code Touched
  within_putItems within_getDraw within_reading target_real target_copy target_redraw target_false target_true within_code worth worth_late
  Link Flat Apart stepBlind_of value_image each_laws law_putItems law_reading
  Marks newHold hold_note about entered lawOf_note count_note count_le try_note Live live_of_takes touched_about touched_own touched_other
  Unread unread_first law_nonce law_block born_law
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q : ℕ} {s : Seen p} {x : Ask p} (g : Bytes → Out) (key : Key) (flat : ℕ → Prop)
  (turn : Option ℕ → Turn)

theorem modes_below {k : ℕ} (X : Mode) : ∀ j < k, (modes k X j).Copies := fun j h => by rw [modes, if_pos h]; trivial
theorem modes_at (k : ℕ) (X : Mode) : modes k X k = X := by simp [modes]
theorem modes_ne {k j : ℕ} (X Y : Mode) (h : j ≠ k) : modes k X j = modes k Y j := by simp [modes, h]
/-- The code reads the modes at the count of an entry, and through `Copied` at the attempt of a later call. -/
theorem code_congr {mode mode' : ℕ → Mode} (h : ∀ a π, x = .enter a π → mode s.count = mode' s.count)
    (h' : ∀ a, about s x = some a → (Copied mode s a ↔ Copied mode' s a)) (m) :
    code ω g key mode flat turn x s m = code ω g key mode' flat turn x s m := by
  have hm {a} (e : Copied mode s a ↔ Copied mode' s a) : home mode s a = home mode' s a := by simp only [home, e]
  cases x with
  | enter a π => simp only [code, h a π rfl]
  | arc n => simp only [code, hm (h' _ rfl), h' _ rfl]
  | spoil a => simp only [code, getDraw, hm (h' a rfl)]
  | settle a => simp only [code, getDraw, hm (h' a rfl)]
  | low a => simp only [code, hm (h' a rfl), h' a rfl]
  | resp a => simp only [code, hm (h' a rfl), h' a rfl]
  | release a => simp only [code, getDraw, hm (h' a rfl)]
  | _ => rfl
theorem law_putItems_late {h : Pos p → Cell p} (hi : Injective h) (σ : Start p) (c : Cells p) :
    lawWith (store fun _ => True) (putItems h σ) c = .pure ((), extend h (laws σ) c) := by
  rw [putItems, lawWith_map, law_puts_late _ hi fun _ => trivial, PMF.pure_map]
/-- Unread originals already hold the distributions of fresh items. -/
theorem Unread.extend {c : Cells p} (u : Unread s c) {a π} (h : s.Allows ω Q (.enter a π)) :
    extend (orig π) (laws (s.start π)) c = c := by
  funext i
  by_cases e : ∃ o, orig π o = i
  · obtain ⟨o, rfl⟩ := e
    rw [(orig_injective π).extend_apply, laws_setting]
    exact (u _ (live_of_takes (h.2.2 _ (names_at π o)))).symm
  · exact extend_apply' _ _ _ e
/-- One run beside itself keeps `Unread` while the count has not passed `k`. -/
theorem unread_run {k : ℕ} {mode : ℕ → Mode} (hm : ∀ j < k, (mode j).Copies) (w : s.Wf ω Q) (h : s.Allows ω Q x)
    {u : (Name → Pair) × Cells p} (inv : s.count ≤ k → Unread s u.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = r'.2 ∧ ((s.note x r.1).count ≤ k → Unread (s.note x r.1) r.2.2)) 1 0
      (onStore (fun _ => True) (code ω g key mode flat turn) x s u) (onStore (fun _ => True) (code ω g key mode flat turn) x s u) := by
  refine Coupled.map ((coupled_support (Coupled.refl _)).mono ?_ le_rfl le_rfl)
  rintro r _ ⟨rfl, hr, -⟩
  exact ⟨rfl, rfl, fun hk => (inv ((count_le s x _).trans hk)).step g key flat turn hm w h _ r hr hk⟩

theorem redraw_eq {k : ℕ} (h : s.Allows ω Q x) {u : (Name → Pair) × Cells p} (inv : s.count ≤ k → Unread s u.2) :
    onStore (fun _ => True) (code ω g key (modes k .real) flat turn) x s u = onStore (fun _ => True) (code ω g key (modes k .redraw) flat turn) x s u := by
  have cp (a : Name) : Copied (modes k .real) s a ↔ Copied (modes k .redraw) s a := by
    refine exists_congr fun j => and_congr_right fun _ => ?_
    by_cases e : j = k
    · rw [e, modes_at, modes_at]; rfl
    · rw [modes_ne _ .redraw e]
  by_cases e : (∃ a π, x = .enter a π) ∧ s.count = k
  · obtain ⟨⟨a, π, rfl⟩, e⟩ := e
    simp only [onStore, code, e, modes_at, entering, lawWith_seq, law_putItems_late (orig_injective π), PMF.pure_bind,
      (inv e.le).extend h]
  · rw [onStore, onStore, code_congr g key flat turn (fun a π f => modes_ne _ _ fun c => e ⟨⟨a, π, f⟩, c⟩) fun a _ => cp a]

theorem stepRedraw (hr : Rounding) : StepRedraw := by
  intro p ω Q k g key α D F one
  rw [show trueEntry (p := p) ω key.1.2 = Mode.real.entry ω key.1.2 from rfl,
    show redrawEntry (p := p) ω key.1.2 = Mode.redraw.entry ω key.1.2 from rfl, mix_eq, mix_eq, link hr _ _ _ _ _ one,
    link hr _ _ _ _ _ one, worth_late (late' := fun _ => True), worth_late (mode := modes k .redraw) (late' := fun _ => True)]
  refine le_antisymm ?_ ?_ <;>
    refine value_le' (Rel := fun s u u' => u = u' ∧ (s.count ≤ k → Unread s u.2)) ?_ ⟨rfl, fun _ => unread_first⟩ D one <;>
    rintro x s u _ w h ⟨rfl, inv⟩
  · rw [← redraw_eq g key _ _ h inv]; exact unread_run g key _ _ (modes_below _) w h inv
  · rw [← redraw_eq g key _ _ h inv]; exact unread_run g key _ _ (modes_below _) w h inv
end NunatakCores.Plain.Store
