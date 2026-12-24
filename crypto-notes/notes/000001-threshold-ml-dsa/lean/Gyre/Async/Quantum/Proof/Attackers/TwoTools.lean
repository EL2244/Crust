import Gyre.Async.Quantum.Statement.BuiltTwo
import Quantum.Proof.BuiltSame
noncomputable section
namespace Quantum
open Classical Function Common
variable {I Q G Γ Z α β : Type} {C : Type*} {R : Q → Type} {RG : G → Type} {K : Keeps R RG}
  {o : Q → Bool} {a : G → Bool} {k k' n n' : ℕ} {P P' : C → Prop} {view : C → I → Prog Q R α} {F F' : C → Prog G RG β}

theorem spends_grow {m : G → Bool} {p : Prog G RG α} {T T' : α → ℕ → Prop} (u : Law.Spends m p n T) (l : n ≤ n')
    (i : ∀ y j j', j ≤ j' → T y j → T' y j') : Law.Spends m p n' T' := by
  induction p generalizing n n' with
  | ret y => exact i _ _ _ l u
  | draw q f ih => exact fun b hb => ih b (u b hb) l
  | ask x f ih => exact ⟨u.1.trans l, fun r => ih r (u.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Wrap.Own.more {w : Wrap K I α β} {m : G ⊕ K.Z → Bool} {p : Prog Q R α} {s} (u : w.Own o m p s n) (l : n ≤ n') :
    w.Own o m p s n' := by
  induction p generalizing s n n' with
  | ret y => exact ⟨u.1, Law.calls_mono u.2 l⟩
  | draw q f ih => exact fun b hb => ih b (u b hb) l
  | ask x f ih =>
    by_cases hx : o x
    · have u := (if_pos hx).mp u; exact (if_pos hx).mpr ⟨u.1, fun r => ih r (u.2 r) l⟩
    · exact (if_neg hx).mpr (spends_grow ((if_neg hx).mp u) l fun _ _ _ j h => ih _ h j)
namespace BuiltTwo
theorem mono (b : BuiltTwo K o a k n P view F) (l : n ≤ n') (i : ∀ c, P' c → P c) : BuiltTwo K o a k n' P' view F :=
  let ⟨w, ok, h⟩ := b; ⟨w, ok, fun c => ⟨(h c).1, fun hP =>
    ⟨spends_grow ((h c).2 (i c hP)).1 (by omega) fun _ _ _ j u => u.more j,
      spends_grow ((h c).2 (i c hP)).2 l fun _ _ _ j u => u.more j⟩⟩⟩
theorem congr {T : Type} {fits : T → Prop} {ans : T → (x : Q) → Prog (G ⊕ K.Z) (Two RG K.V) (R x)}
    (b : BuiltTwo K o a k n P view F) (d : K.T → T) (hd : ∀ t, K.fits t → fits (d t))
    (e : ∀ t x, o x → ans (d t) x = K.ans t x) : BuiltTwo ⟨K.Z, K.V, K.ν, T, fits, ans⟩ o a k n P view F := by
  obtain ⟨w, ok, h⟩ := b
  let w' : Wrap ⟨K.Z, K.V, K.ν, T, fits, ans⟩ I α β := ⟨w.σ, w.first, w.host, w.last, fun s => d (w.data s)⟩
  have own (m) (p : Prog Q R α) : ∀ s j, w.Own o m p s j → w'.Own o m p s j := by
    induction p with
    | ret y => exact fun s j u => ⟨hd _ u.1, u.2⟩
    | draw q f ih => exact fun s j u b hb => ih b s j (u b hb)
    | ask x f ih =>
      intro s j u
      by_cases hx : o x
      · have u := (if_pos hx).mp u; exact (if_pos hx).mpr ⟨hd _ u.1, fun r => ih r s j (u.2 r)⟩
      · exact (if_neg hx).mpr (spends_grow ((if_neg hx).mp u) le_rfl fun _ _ _ l v => ih _ _ _ (v.more l))
  refine ⟨w', fun s x hx => ?_, fun c => ⟨(h c).1, fun hP =>
    ⟨spends_grow ((h c).2 hP).1 le_rfl fun _ _ _ l v => own _ _ _ _ (v.more l),
      spends_grow ((h c).2 hP).2 le_rfl fun _ _ _ l v => own _ _ _ _ (v.more l)⟩⟩⟩
  have := ok s x hx
  rw [← e _ x hx] at this
  exact this
end BuiltTwo
end Quantum
