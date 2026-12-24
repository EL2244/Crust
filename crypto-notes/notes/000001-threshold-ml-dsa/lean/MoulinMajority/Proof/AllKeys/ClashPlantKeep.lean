import MoulinMajority.Proof.AllKeys.ClashPlantStep
open Common.Hop Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
variable (C : Caps)

theorem leaves_map' {Z α β : Type} {V : Z → Type} {P : β → Prop} {P' : α → Prop} {p : Prog Z V α} {f : α → β}
    (h : Leaves P' p) (hf : ∀ a, P' a → P (f a)) : Leaves P (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact leaves_bind h fun a ha => hf a ha

def Grows (l l' : List KeyState) : Prop := l.length ≤ l'.length ∧ ∀ (i : ℕ) k, l[i]? = some k →
  ∃ k' ∈ l'[i]?, (omega0 k ≠ Option.none → omega0 k' ≠ Option.none) ∧ (k.shown ≠ Option.none → k'.shown ≠ Option.none)
theorem grows_refl (l : List KeyState) : Grows l l := ⟨le_rfl, fun _ k e => ⟨k, e, id, id⟩⟩
theorem answer_grows (ω₀ : Option Omega) (qm₀ : Option Moulin.Proof.Quotient) (κ : ℕ) (y : IdealSigner.Step) (l : List KeyState) :
    Leaves (fun r => Grows l r.2) (IdealSigner.answer C (stepP C ω₀ qm₀) (.under κ y) l) := by
  simp only [IdealSigner.answer]
  rcases e : l[κ]? with _ | k0
  · exact grows_refl l
  · refine leaves_map' (stepP_keeps C ω₀ qm₀ y k0) fun o ho => ?_
    rcases o with _ | a
    · exact grows_refl l
    · have hκ : κ < l.length := by
        rcases List.getElem?_eq_some_iff.1 e with ⟨h, -⟩; exact h
      refine ⟨by simp, fun i k hk => ?_⟩
      by_cases ei : i = κ
      · subst ei
        rw [e] at hk; cases hk
        have := ho a rfl
        exact ⟨a.2, by simp [hκ], fun h => this.1 (.inl h), fun h => this.2 (.inl h)⟩
      · exact ⟨k, by rw [List.getElem?_set_ne (Ne.symm ei)]; exact hk, id, id⟩
theorem hostP_grows (w : Plants) (x : Call) (l : List KeyState) : Leaves (fun r => Grows l r.2) (hostP C w x l) := by
  rcases x with z | cls | ⟨κ, y⟩
  · exact leaves_map _ fun _ => grows_refl l
  · simp only [hostP, answerP]
    split_ifs
    · refine leaves_map _ fun s => ⟨by simp, fun i k hk => ⟨k, ?_, id, id⟩⟩
      rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.1 hk).1)]; exact hk
    · exact grows_refl l
  · cases y with
    | use u =>
      simp only [hostP]
      split_ifs
      · exact answer_grows C _ _ κ _ l
      · exact grows_refl l
    | _ => exact answer_grows C _ _ κ _ l

theorem hostP_spentS (w : Plants) (i : ℕ) (v : Pair) (hw : w.1 i = some v) (x : Call) (l : List KeyState)
    (h : DrawsS C i x l) : Leaves (fun r => i < r.2.length) (hostP C w x l) := by
  obtain ⟨⟨cls, rfl⟩, rfl, hk⟩ := h
  simp only [hostP, answerP, if_pos hk, hw, Option.elim]
  exact leaves_map _ fun s => by simp
theorem hostP_spentO (w : Plants) (i : ℕ) (v : Omega) (hw : w.2.1 i = some v) (x : Call) (l : List KeyState)
    (h : DrawsO i x l) : Leaves (fun r => ∃ k ∈ r.2[i]?, omega0 k ≠ Option.none) (hostP C w x l) := by
  obtain ⟨rfl, k, hk, ⟨rid, D, ω, Xi⟩, hr, hω⟩ := h
  obtain rfl : ω = Option.none := hω
  rw [Option.mem_def] at hk hr
  have hκ : i < l.length := (List.getElem?_eq_some_iff.1 hk).1
  simp only [hostP, answerP, IdealSigner.answer, hk, hw, stepP, hr, Option.elim, ↓reduceIte, map_pure]
  refine ⟨k.put 0 { rid := rid, D := D, ω := some v, Xi := Xi }, by simp [hκ], ?_⟩
  simp [omega0, KeyState.put, lookup_put, hr]
theorem hostP_spentQ (w : Plants) (i : ℕ) (v : Moulin.Proof.Quotient) (hw : w.2.2 i = some v) (x : Call) (l : List KeyState)
    (h : DrawsQ i x l) : Leaves (fun r => ∃ k ∈ r.2[i]?, k.shown ≠ Option.none) (hostP C w x l) := by
  obtain ⟨rfl, k, hk, ⟨⟨rid, D, _ | ω, Xi⟩, hr, hω⟩, hs⟩ := h
  · exact (hω rfl).elim
  rw [Option.mem_def] at hk hr
  have hκ : i < l.length := (List.getElem?_eq_some_iff.1 hk).1
  simp only [hostP, answerP, IdealSigner.answer, hk, hw, stepP, hr, hs, Option.elim, pure_bind]
  refine leaves_map' (P' := fun o => ∃ a ∈ o, a.2.shown ≠ Option.none)
    (Shared.Gauss.Core.Mix.leaves_any _ fun A => ⟨_, rfl, Option.some_ne_none _⟩) fun o ⟨a, ha, hsa⟩ => ?_
  rw [Option.mem_def] at ha; subst ha
  exact ⟨a.2, by simp [hκ], hsa⟩
end MoulinMajority.AllKeys
