import Rime.OpenForm.Statement.Solvers
/-! # One code for each type of answer -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Function Rime.Keygen Rime.Bound Common.Hop Rime.End
open Common hiding Dig Seed
variable {ℓ : Line} {W : World ℓ.n}
/-- One finite group codes each answer of the adversary's oracles and each cell below the reduction L. -/
def CodedAt {I' Q' α' : Type} {R' : Q' → Type} (L : Layer (Party (Open.setting ℓ W) → Option W.identity.VK)
    (Wide.Ask.Reply (ok := Wide.Plain) (Call.Reply (T := Open.signer ℓ W))) (Forgery (Open.setting ℓ W)) I' R' α') : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V),
    (∀ x : Wide.Ask (Wide.Plain (T := Open.signer ℓ W)), Wide.mark x → Injective (code (x.Reply Call.Reply))) ∧
    ∀ y, Injective (code (Two R' L.V y))
/-- The premises on codes can be met at SelfTargetMSIS, MLWE, MSIS and the four key-only rows. The code is given by choice. -/
def Coded : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (U : PieceSet (Open.setting ℓ W)) (i : Fin ℓ.n) (r tries : ℕ),
  let D := Wide.planted (Open.signer ℓ W) U i r; let L := Sess.toTries U; let J := Core.Single.toIdeal ℓ W Bound.mark
  let F := Core.Single.frame ℓ W (Constants.leastM ℓ) tries; let M := Core.toMu F
  CodedAt (D.comp (L.comp (J.comp (Core.toSis F)))) ∧ (∀ w, CodedAt (D.comp (L.comp (J.comp (Core.toKey F w))))) ∧
  CodedAt (D.comp (Sess.toMsis (Open.signer ℓ W) U)) ∧ CodedAt (D.comp (L.comp (J.comp (M.comp renamer)))) ∧
  CodedAt (D.comp (L.comp (J.comp (M.comp (renamer.comp filling))))) ∧
  CodedAt (D.comp (L.comp (J.comp (M.comp (renamer.comp (judging id)))))) ∧
  CodedAt (D.comp (L.comp (J.comp (M.comp (renamer.comp (filling.comp (judging shownHigh)))))))
namespace Codes
theorem coded (l : List Type) (fin : ∀ β ∈ l, Finite β) : ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V),
    ∀ β γ, γ ∈ l → (β ↪ γ) → Injective (code β) := by
  have : ∀ i : Fin l.length, Finite (l.get i) := fun i => fin _ (List.get_mem l i)
  let S := Σ i : Fin l.length, l.get i
  have : Fintype S := Fintype.ofFinite S
  refine ⟨S → ZMod 2, inferInstance, inferInstance, fun β b => if h : Nonempty (β ↪ (S → ZMod 2)) then h.some b else 0, fun β γ m e => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem m
  have h : Nonempty (β ↪ (S → ZMod 2)) := ⟨(e.trans (Function.Embedding.sigmaMk i)).trans
    ⟨fun s => Pi.single s 1, fun a b h => by
      by_contra n
      have := congrFun h a
      simp [n] at this⟩⟩
  simp only [h, dif_pos]; exact h.some.injective
variable (ℓ : Line) (W : World ℓ.n)
abbrev Gs := Open.setting ℓ W
def types : List Type := [Wide.Stream, Wide.Full, Mat, Out, Key, Dig, Seed, Fin (Gs ℓ W).width → Key, B (32 * (Gs ℓ W).width), Key × Key, Key × Dig,
  Dig × Key × Dig, Dig × B 8, B 8, Dig × (Open.Index ℓ → Wrap ℓ.t), Sess.Wraps ℓ, Fin 99 → Block, B 80, Fin 160 → B 8, Fin 160 → Seed × Seed, Strings,
  Σ i : Party (Gs ℓ W), Dig × (Fin (dealtBy i).length → Wide), Σ i : Party (Gs ℓ W), (Fin (dealtBy i).length → Wide)]
theorem sis (U : PieceSet (Gs ℓ W)) (i : Fin ℓ.n) (r tries : ℕ) :
    let L := (Wide.planted (Open.signer ℓ W) U i r).comp ((Sess.toTries U).comp ((Core.Single.toIdeal ℓ W Bound.mark).comp
      (Core.toSis (Core.Single.frame ℓ W (Constants.leastM ℓ) tries))))
    ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V), (∀ u : Use, Injective (code u.Ans)) ∧
      (∀ x : Wide.Ask (Wide.Plain (T := Open.signer ℓ W)), Wide.mark x → Injective (code (x.Reply Call.Reply))) ∧
      ∀ y, Injective (code (Two (fun _ : Bytes => Out) L.V y)) := by
  intro L
  obtain ⟨V, a, b, code, h⟩ := coded (types ℓ W) (by
    unfold types; simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> infer_instance)
  have hit (β : Type) (m : β ∈ types ℓ W) : Injective (code β) := h β β m (Function.Embedding.refl _)
  have img (j : Party (Gs ℓ W)) : Injective (code (Dig × (Fin (dealtBy j).length → Wide))) :=
    h _ (Σ i : Party (Gs ℓ W), Dig × (Fin (dealtBy i).length → Wide)) (by simp [types])
      (Function.Embedding.sigmaMk (β := fun i : Party (Gs ℓ W) => Dig × (Fin (dealtBy i).length → Wide)) j)
  have pad (j : Party (Gs ℓ W)) : Injective (code (Fin (dealtBy j).length → Wide)) :=
    h _ (Σ i : Party (Gs ℓ W), (Fin (dealtBy i).length → Wide)) (by simp [types])
      (Function.Embedding.sigmaMk (β := fun i : Party (Gs ℓ W) => (Fin (dealtBy i).length → Wide)) j)
  have use (u : Use) : Injective (code u.Ans) := by cases u <;> exact hit _ (by simp [types])
  have name (x : DrawName (Gs ℓ W)) : Injective (code x.Ans) := by cases x <;> exact hit _ (by simp [types])
  have deal (x : Deal (Gs ℓ W)) : Injective (code x.Ans) := by cases x <;> exact hit _ (by simp [types])
  have sd (x : SeedUse) : Injective (code (x.Ans (Gs ℓ W))) := by cases x <;> exact hit _ (by simp [types])
  have pt (x : Point (Gs ℓ W)) : Injective (code x.Ans) := by cases x <;> first | exact name _ | exact deal _ | exact img _ | exact hit _ (by simp [types])
  have op (x : Open.Point ℓ W) : Injective (code x.Ans) := by cases x <;> exact hit _ (by simp [types])
  have ora (z : Ora (Open.signer ℓ W)) : Injective (code z.Ans) := by cases z <;> first | exact pt _ | exact op _ | exact hit _ (by simp [types])
  have cl (x : Cell (Gs ℓ W)) : Injective (code x.Ans) := by cases x <;> first | exact name _ | exact deal _ | exact sd _ | exact use _ | exact img _ | exact pad _ | exact hit _ (by simp [types])
  refine ⟨V, a, b, code, use, fun x m => ?_, fun y => ?_⟩
  · rcases x with p | ⟨c, _⟩
    · exact hit _ (by simp [types])
    · cases c <;> first | exact ora _ | cases m
  · rcases y with y | (p | e | z | c) | (x | ⟨_, _, _, _⟩) | e | e
    · exact hit _ (by simp [types])
    · exact hit Wide.Full (by simp [types])
    · exact e.elim
    · exact ora z
    · exact cl c
    · exact op x
    · exact hit (Sess.Wraps ℓ) (by simp [types])
    · exact e.elim
    · exact e.elim
end Codes
theorem codesMet : Coded := by
  intro ℓ W U i r tries D L J F M
  obtain ⟨V, a, b, code, use, u, v⟩ := Codes.sis ℓ W U i r tries
  refine ⟨⟨V, a, b, code, u, v⟩, fun w => ⟨V, a, b, code, u, fun y => ?_⟩, ⟨V, a, b, code, u, fun y => ?_⟩, ⟨V, a, b, code, u, fun y => ?_⟩,
    ⟨V, a, b, code, u, fun y => ?_⟩, ⟨V, a, b, code, u, fun y => ?_⟩, ⟨V, a, b, code, u, fun y => ?_⟩⟩
  · rcases y with e | z | z | e | y
    exacts [e.elim, v (.inr (.inl z)), v (.inr (.inr (.inl z))), e.elim, v (.inl y)]
  · rcases y with y | z | z
    exacts [v (.inl y), v (.inr (.inl z)), by cases z <;> first | exact u (.send (.ora (.s _)) nofun) rfl | exact use _ | exact v (.inl [])]
  · rcases y with y | z | z | e | e | e
    exacts [v (.inl y), v (.inr (.inl z)), v (.inr (.inr (.inl z))), e.elim, e.elim, e.elim]
  · rcases y with y | z | z | e | e | e | e
    exacts [v (.inl y), v (.inr (.inl z)), v (.inr (.inr (.inl z))), e.elim, e.elim, e.elim, e.elim]
  · rcases y with e | z | z | e | e | e | y
    exacts [e.elim, v (.inr (.inl z)), v (.inr (.inr (.inl z))), e.elim, e.elim, e.elim, v (.inl y)]
  · rcases y with e | z | z | e | e | e | e | y
    exacts [e.elim, v (.inr (.inl z)), v (.inr (.inr (.inl z))), e.elim, e.elim, e.elim, e.elim, v (.inl y)]
end Rime.Tie.OpenTie.Outer
