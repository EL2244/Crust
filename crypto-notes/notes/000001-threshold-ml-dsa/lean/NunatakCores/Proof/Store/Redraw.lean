import NunatakCores.Proof.Store.Record
/-! # The items of an attempt are unread when it starts, so they may be drawn again -/
noncomputable section
namespace NunatakCores.Store
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Q : ℕ} {s : Seen p} {x : Ask p} (g : Bytes → Out) (key : Key) (flat : ℕ → Prop)

theorem modes_below {k : ℕ} (X : Mode) : ∀ j < k, (modes k X j).Copies := fun j h => by rw [modes, if_pos h]; trivial
theorem modes_at (k : ℕ) (X : Mode) : modes k X k = X := by simp [modes]
theorem modes_ne {k j : ℕ} (X Y : Mode) (h : j ≠ k) : modes k X j = modes k Y j := by simp [modes, h]
/-- The code reads the modes at the count of an entry, and through `Copied` at the attempt of a later call. -/
theorem code_congr {mode mode' : ℕ → Mode} (h : ∀ a π R, x = .enter a π R → mode s.count = mode' s.count)
    (h' : ∀ a, about x = some a → (Copied mode s a ↔ Copied mode' s a)) (m) :
    code g key mode flat x s m = code g key mode' flat x s m := by
  have hm {a} (e : Copied mode s a ↔ Copied mode' s a) : home mode s a = home mode' s a := by simp only [home, e]
  cases x with
  | enter a π R => simp only [code, h a π R rfl]
  | spoil a => simp only [code, getDraw, hm (h' a rfl)]
  | settle a => simp only [code, getDraw, hm (h' a rfl)]
  | low a => simp only [code, hm (h' a rfl), h' a rfl]
  | resp a => simp only [code, hm (h' a rfl), h' a rfl]
  | release a => simp only [code, getDraw, hm (h' a rfl)]
  | _ => rfl
theorem law_putItems_late {h : Pos p → Cell p} (hi : Injective h) (σ : Setting p) (c : Cells p) :
    lawWith (store fun _ => True) (putItems h σ) c = .pure ((), extend h (laws σ) c) := by
  rw [putItems, lawWith_map, law_puts_late _ hi fun _ => trivial, PMF.pure_map]
/-- Unread originals already hold the distributions of fresh items. -/
theorem Unread.extend {c : Cells p} (u : Unread s c) {a π R} (h : s.Allows Q (.enter a π R)) :
    extend (orig π) (laws (s.setting π R)) c = c := by
  funext i
  by_cases e : ∃ o, orig π o = i
  · obtain ⟨o, rfl⟩ := e
    rw [(orig_injective π).extend_apply, laws_setting]
    exact (u _ (live_of_takes (h.2.2 _ (names_at π o)))).symm
  · exact extend_apply' _ _ _ e
/-- One run beside itself keeps `Unread` while the count has not passed `k`. -/
theorem unread_run {k : ℕ} {mode : ℕ → Mode} (hm : ∀ j < k, (mode j).Copies) (w : s.Wf Q) (h : s.Allows Q x)
    {u : (Name → Pair) × Cells p} (inv : s.count ≤ k → Unread s u.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = r'.2 ∧ ((s.note x r.1).count ≤ k → Unread (s.note x r.1) r.2.2)) 1 0
      (onStore (fun _ => True) (code g key mode flat) x s u) (onStore (fun _ => True) (code g key mode flat) x s u) := by
  refine Coupled.map ((coupled_support (Coupled.refl _)).mono ?_ le_rfl le_rfl)
  rintro r _ ⟨rfl, hr, -⟩
  exact ⟨rfl, rfl, fun hk => (inv ((count_le s x _).trans hk)).step g key flat hm w h _ r hr hk⟩

theorem redraw_eq {k : ℕ} (h : s.Allows Q x) {u : (Name → Pair) × Cells p} (inv : s.count ≤ k → Unread s u.2) :
    onStore (fun _ => True) (code g key (modes k .real) flat) x s u = onStore (fun _ => True) (code g key (modes k .redraw) flat) x s u := by
  have cp (a : Name) : Copied (modes k .real) s a ↔ Copied (modes k .redraw) s a := by
    refine exists_congr fun j => and_congr_right fun _ => ?_
    by_cases e : j = k
    · rw [e, modes_at, modes_at]; rfl
    · rw [modes_ne _ .redraw e]
  by_cases e : (∃ a π R, x = .enter a π R) ∧ s.count = k
  · obtain ⟨⟨a, π, R, rfl⟩, e⟩ := e
    simp only [onStore, code, e, modes_at, entering, lawWith_seq, law_putItems_late (orig_injective π), PMF.pure_bind,
      (inv e.le).extend h]
  · rw [onStore, onStore, code_congr g key flat (fun a π R f => modes_ne _ _ fun c => e ⟨⟨a, π, R, f⟩, c⟩) fun a _ => cp a]

theorem stepRedraw_of (link : Link) : StepRedraw := by
  intro p Q k g key α D F one
  rw [show trueEntry (p := p) key.1.2 = Mode.real.entry key.1.2 from rfl,
    show redrawEntry (p := p) key.1.2 = Mode.redraw.entry key.1.2 from rfl, mix_eq, mix_eq, link _ _ _ _ _ _ _ _ one,
    link _ _ _ _ _ _ _ _ one, worth_late (late' := fun _ => True), worth_late (mode := modes k .redraw) (late' := fun _ => True)]
  refine le_antisymm ?_ ?_ <;>
    refine value_le' (Rel := fun s u u' => u = u' ∧ (s.count ≤ k → Unread s u.2)) ?_ ⟨rfl, fun _ => unread_first⟩ D one <;>
    rintro x s u _ w h ⟨rfl, inv⟩
  · rw [← redraw_eq g key _ h inv]; exact unread_run g key _ (modes_below _) w h inv
  · rw [← redraw_eq g key _ h inv]; exact unread_run g key _ (modes_below _) w h inv
end NunatakCores.Store
