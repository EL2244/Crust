import Common.Hops.Proof.LawVal
import MoulinUnaided.Proof.Whole.Flat.SumBase
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} {β : Type} (O : (z : Ora) → z.Ans)

theorem bind_le (p : X β) {f f' : β → X Bool} (h : ∀ a, fixed O (f a) true ≤ fixed O (f' a) true) :
    fixed O (p >>= f) true ≤ fixed O (p >>= f') true := by
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  exact avg_le_on fun a _ => h a
theorem pure_le {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p → q) : fixed O (pure (decide p) : X Bool) true ≤ fixed O (pure (decide q) : X Bool) true := by
  by_cases e : p
  · simp [e, h e]
  · simp [e, fixed_pure]
theorem ends_verdict (New : State G → StoredShare → (m mu : Bytes) → Prop)
    (h : ∀ {z z' y y' m mu}, (∀ a' ∈ z'.requests, z'.Signs a' y'.of → ∃ a ∈ z.requests, z.Signs a y.of ∧ a'.m = a.m ∧ a'.mu = a.mu) →
      New z y m mu → New z' y' m mu) : Ends (verdict New) onClaim := fun O a z => by
  have key (no : ℕ) (L : Party G × StoredShare → X Bool) : z.stored[no]? = none → fixed O (z.stored[no]?.elim (pure false) L) true = 0 := fun e => by
    simp [e, fixed_pure]
  rcases a with ⟨no, m, σ⟩ | ⟨no, k⟩ <;> cases e : z.stored[no]? with
  | none => exact ⟨0, fun _ _ _ _ _ => (key no _ e).trans_le zero_le⟩
  | some y =>
    refine ⟨y.2.of, fun gs x t ⟨M, H⟩ hx => ?_⟩
    have w := M.on (M.recs y (List.mem_of_getElem? e)) (hx (M.key_lt (M.recs y (List.mem_of_getElem? e))))
    simp only [verdict, onClaim, e, (H true).place M e w, Option.elim]
    first
    | exact bind_le O _ fun A => bind_le O _ fun ok => bind_le O _ fun mu =>
        pure_le O fun c => ⟨c.1, h (fun _ ha => (H true).signs w M ha) c.2⟩
    | exact le_of_eq rfl
theorem ends_leaked : Ends (leaked (G := G)) onLeak := fun O a z => by
  rcases a with ⟨no, v⟩ | ⟨no, v⟩ <;> cases e : z.stored[no]? with
  | none => exact ⟨0, fun _ _ _ _ _ => by simp [leaked, e, fixed_pure]⟩
  | some y =>
    refine ⟨y.2.of, fun gs x t ⟨M, H⟩ hx => ?_⟩
    have w := M.on (M.recs y (List.mem_of_getElem? e)) (hx (M.key_lt (M.recs y (List.mem_of_getElem? e))))
    refine pure_le O fun ⟨y', e', c⟩ => ⟨_, (H true).place M e w, ?_⟩
    cases e.symm.trans e'
    simp only [(H true).sh_on w, (H true).sq_on w]
    exact c
theorem sum : Sum := fun _ =>
  ⟨ends_verdict _ fun h n a ha s => let ⟨b, hb, s', _, e⟩ := h a ha s; e ▸ n b hb s',
    ends_verdict _ fun h n a ha s => let ⟨b, hb, s', e, _⟩ := h a ha s; e ▸ n b hb s', ends_leaked⟩
end MoulinUnaided.Whole.Marking.Spot
