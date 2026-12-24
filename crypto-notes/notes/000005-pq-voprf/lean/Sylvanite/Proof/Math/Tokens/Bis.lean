import Sylvanite.Proof.Math.Final.Basic
/-! Programs that ask the same queries and toss the same coins, with related results. -/
namespace Sylvanite.Tok
open Final Final.Model
variable {Q : Type} {R : Q → Type} {α β γ δ : Type}

inductive Bis (Φ : α → β → Prop) : Comp Q R α → Comp Q R β → Prop
  | pure {a b} : Φ a b → Bis Φ (.pure a) (.pure b)
  | query (q) {k k'} : (∀ r, Bis Φ (k r) (k' r)) → Bis Φ (.query q k) (.query q k')
  | sample {ι : Type} (p : PMF ι) {k k'} : (∀ r, Bis Φ (k r) (k' r)) → Bis Φ (.sample p k) (.sample p k')

namespace Bis
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c : Comp Q R α} {c' : Comp Q R β}

theorem bind (h : Bis Φ c c') {f : α → Comp Q R γ} {g : β → Comp Q R δ} (hf : ∀ a b, Φ a b → Bis Ψ (f a) (g b)) :
    Bis Ψ (c >>= f) (c' >>= g) := by
  induction h with
  | pure h => exact hf _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem refl (c : Comp Q R α) : Bis Eq c c := by
  induction c with
  | pure a => exact .pure rfl
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem same (c : Comp Q R α) {f : α → Comp Q R γ} {g : α → Comp Q R δ} (hf : ∀ a, Bis Ψ (f a) (g a)) :
    Bis Ψ (c >>= f) (c >>= g) := (refl c).bind fun a _ e => e ▸ hf a

theorem map (h : Bis Φ c c') {f : α → γ} {g : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (g b)) :
    Bis Ψ (f <$> c) (g <$> c') := h.bind fun a b e => .pure (hf a b e)

theorem map_right (h : Bis Φ c c') {g : β → δ} {Ψ : α → δ → Prop} (hf : ∀ a b, Φ a b → Ψ a (g b)) :
    Bis Ψ c (g <$> c') := by
  simpa [Comp.map_def] using h.bind (f := .pure) (g := fun b => .pure (g b)) fun a b e => .pure (hf a b e)

theorem eq {c c' : Comp Q R α} (h : Bis Eq c c') : c = c' := by
  induction h with
  | pure h => rw [h]
  | query q _ ih => exact congrArg _ (funext ih)
  | sample p _ ih => exact congrArg _ (funext ih)

variable {M : Model Q R} {G G' σ τ : Type} {RG : G → Type} {RG' : G' → Type}

theorem wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {k' : ∀ q, τ → M.Adv G' RG' (RG q × τ)} (I : σ → τ → Prop)
    (h : ∀ q s t, I s t → Bis (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (k q s) (k' q t)) (A : M.Adv G RG α) {s t}
    (hs : I s t) : Bis (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (wrap k A s) (wrap k' A t) := by
  rw [wrap_eq, wrap_eq]
  induction A generalizing s t with
  | pure a => exact .pure ⟨rfl, hs⟩
  | query q f ih =>
    rw [Comp.sim_query, Comp.sim_query]
    rcases q with q | q
    · exact .query _ fun r => ih r hs
    · exact (h q s t hs).bind fun a b e => e.1 ▸ ih a.1 e.2
  | sample p f ih => exact .sample p fun r => ih r hs

theorem wrap_fst {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {k' : ∀ q, τ → M.Adv G' RG' (RG q × τ)} (I : σ → τ → Prop)
    (h : ∀ q s t, I s t → Bis (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (k q s) (k' q t)) (A : M.Adv G RG α) {s t}
    (hs : I s t) : Prod.fst <$> Model.wrap k A s = Prod.fst <$> Model.wrap k' A t :=
  ((wrap I h A hs).map fun _ _ e => e.1).eq

end Bis
end Sylvanite.Tok
