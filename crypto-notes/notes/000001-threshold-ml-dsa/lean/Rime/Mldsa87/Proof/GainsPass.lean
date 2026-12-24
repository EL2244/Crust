import Common.Hops.Proof.PassTop
import Common.Hops.Proof.SolveSolve
import Common.Tools.Prog
import Rime.Mldsa87.Proof.Gains
open Common.Hop Common.Hop.Pass
noncomputable section
namespace Rime.More
open Classical Function Common
variable {Q' G Z Z₀ β : Type} {R' : Q' → Type} {RG : G → Type} {V₀ : Z₀ → Type} {o' : Q' → Bool}

theorem calls_right {V : Z → Type} {t : Prog (G ⊕ Z) (Two RG V) β} {n : ℕ} (h : Law.Calls Sum.isLeft t n) :
    Law.Calls Sum.isLeft (right (V₀ := V₀) t) n := by
  induction t generalizing n with
  | ret a => trivial
  | draw p c ih => exact fun b hb => ih b (h b hb)
  | ask y c ih => rcases y with g | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_serve (W : Relay R' RG) (one : ∀ x s, o' x → Law.Calls Sum.isLeft (W.answer x s) 1) {k : ℕ}
    (f : Prog (Q' ⊕ Z₀) (Two R' V₀) β) : ∀ m j s, Weigh o' k f m → m < (j + 1) * k →
      Law.Calls Sum.isLeft (f.serve (W.inner V₀) s) j := by
  induction f with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw p c ih => exact fun _ _ _ h _ => h.elim
  | ask y c ih =>
    intro m j s h l
    rcases y with x | z
    · obtain ⟨hx, le, h⟩ := h
      obtain _ | j := j
      · omega
      · refine Law.calls_bind.2 (Law.spends_of_calls (calls_right (one x s hx)) (by omega) fun r i li => ?_)
        refine Law.calls_mono (ih r.1 (m - k) j r.2 (h r.1) ?_) (by omega)
        rw [Nat.add_mul (j + 1), one_mul] at l; omega
    · exact ⟨Nat.zero_le _, fun r => ih r (m - 1) j s (h.2 r) (by omega)⟩
theorem passes : Passes := by
  intro I Q α I' Q' α' R R' L o o' c A w n₀ h ⟨s₀⟩ u
  have e (G : Type) (RG : G → Type) (W : Relay (Frame.Reply R' I') RG) :
      W.run (framed (L.run A)) = ((relay L s₀).comp W).run (framed A) := by rw [run_comp, run_relay]
  refine ⟨fun hw k n => ?_, fun ⟨k₀, lt⟩ hw k n E _ W f one => ?_⟩
  · obtain ⟨h1, h2⟩ := hw (c k) (n + k * n₀)
    refine ⟨fun M hM => ⟨(h1 M hM).1, (h1 M hM).2.1, fun X P Y Z _ _ _ _ s W l f => ?_⟩,
      fun μ hμ => ⟨(h2 μ hμ).1, (h2 μ hμ).2.1, fun Q'' X R'' Y W f => ?_⟩⟩
    · rw [e]; exact (h1 M hM).2.2 X P Y Z s _ l (fits_layer s₀ h u W f)
    · rw [e]; exact (h2 μ hμ).2.2 Q'' X R'' Y _ (fits_layer s₀ h u W f)
  · rw [e]
    refine hw (c k) (n + k * n₀) E _ (fits_layer s₀ h u W f) fun x s hx => ?_
    obtain ⟨g, eg, wg⟩ := weigh_relay s₀ h k₀ x s.1 hx
    have one' : Law.Calls Sum.isLeft (((relay L s₀).answer x s.1).serve (W.inner _) s.2) 1 := by
      rw [eg, Law.map_eq _ g, Law.serve_bind, Law.calls_bind]
      exact Law.spends_of_calls (calls_serve W one g _ 1 s.2 wg (by omega)) le_rfl fun _ _ _ => trivial
    exact Law.calls_map.2 one'
theorem through : Through := fun _ _ _ _ _ _ _ _ _ L o o' data ans c Inv m N A w p s ne n =>
  passes _ _ _ _ _ _ _ _ L o o' c A w _ (Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans c p).1 ne
    ((owns _ _ _ _ _ _ _ _ L o _ A N n).1 Inv m s)
end Rime.More
