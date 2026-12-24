import MoulinUnaided.Statement.MadeKeys
import MoulinUnaided.Proof.KeyChain.Top
/-! # From made keys to the game on a random function -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.MadeKeys
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.OneKey Prog
open EngineWire (Limits)
open IdealSigner (Oracle)
open WireKeys (square game_draw)

section
variable {τ : Types} {O O' X α β υ : Type} {RO : O → Type} {RO' : O' → Type} {RX : X → Type} {S : Scheme τ O RO} (M : Model S)
theorem left_serve {H : (y : O ⊕ X) → υ → Prog O' RO' (Two RO RX y × υ)} {g : (x : O) → Prog O' RO' (RO x)}
    (h : ∀ x U, H (.inl x) U = (·, U) <$> g x) (p : Prog O RO β) (U) : (p.via fun y => .ask (.inl y) .ret).serve H U = (·, U) <$> p.via g := by
  rw [serve_via, ← serve_still]
  exact congrArg (p.serve · U) (funext₂ fun y U => (serve_call ..).trans (h y U))
/-- The adversary may answer its further calls itself. -/
theorem beside_serve {H : (y : O ⊕ X) → υ → Prog O' RO' (Two RO RX y × υ)} {g : (x : O) → Prog O' RO' (RO x)}
    {own : (y : Move S ⊕ X) → υ → Prog (Move S) Move.Reply (Two Move.Reply RX y × υ)} (h : ∀ x U, H (.inl x) U = (·, U) <$> g x)
    (h₁ : ∀ x U, own (.inl x) U = (·, U) <$> call x)
    (h₂ : ∀ y U c, (own (.inr y) U).serve (fun x c => (M.answer x c).via g) c = (·, c) <$> H (.inr y) U) (C win)
    (A : τ.Pub × (τ.Id → Option S.State) → Prog (Move S ⊕ X) (Two Move.Reply RX) α) (U) :
    Prod.fst <$> (beside M C win A).serve H U = (M.game C win fun w => Prod.fst <$> (A w).serve own U).via g := by
  simp only [beside, Model.game, Model.play, LawfulMonad.bind_assoc, serve_seq, via_bind, left_serve h, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  rw [via_serve, serve_map]
  erw [square (g₂ := own) (h₂ := fun x c => (M.answer x c).via g) id]
  · simp only [bind_map_left, Functor.map_map, id_map', id]
  · rintro (x | y) c U
    · rw [h₁, serve_map, serve_call, Functor.map_map]; exact left_serve h ..
    · rw [h₂, Functor.map_map]; rfl
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32)
omit [Fintype K₀] [Inhabited K₀] in
theorem public_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (w y U) :
    (KeyChain.publicSide (R := R) F₀ w y U).via h = KeyChain.publicSide F₀ w y U := by
  rcases y with _ | _ | ⟨j, c, x⟩
  any_goals rfl
  simp only [KeyChain.publicSide, byOrigin, Suite.lookup]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; · rfl
  simp only [Option.elim]; split <;> rfl
theorem ideal_game (win) (A : Starting Q T L n κ σ X (Forgery τ)) : (KeyChain.ideal F₀ (game win A)).Same (OneKey.game win (alone F₀ A)) := by
  have swap : (sample drawAll >>= fun w => openGame (board Q T L n) C (logged win) (lifted fun x =>
      Prod.fst <$> (A x).serve (passing F₀ w) fun _ => none)).Same (openGame (board Q T L n) C (logged win) (lifted (alone F₀ A))) := game_draw _ _ _ _ _
  refine .trans (.of_eq ?_) (swap.via (merged T))
  rw [via_bind, via_sample]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [serve_via, game, serve_via]
  refine (beside_serve _ (g := merged T) (own := fun | .inl y, U => (·, U) <$> call y | .inr (.inl y), U => KeyChain.publicSide F₀ w y U
                                                     | .inr (.inr _), U => pure ((), U)) ?_ (fun _ _ => rfl) ?_ ..).trans ?_
  · rintro ((z | y) | y) U <;> rfl
  · rintro (y | y) U c
    · exact (KeyChain.public_serve ..).trans (congrArg _ ((bind_pure _).trans (bind_pure _)).symm)
    · rfl
  refine congrArg (Prog.via _) (congrArg (Model.game (τ := τ) _ C _) (funext fun x => ?_))
  rw [serve_via, lifted, via_map, via_map, via_serve, via_serve]
  refine congrArg (_ <$> (A x).serve · _) (funext₂ ?_)
  rintro (y | y | y) U
  · rw [passing, via_map, via_map, via_call]
    exact (left_serve (g := call) (fun _ _ => rfl) ..).trans (by rw [via_self])
  · rw [passing, public_via, public_via]; exact bind_pure (m := Prog _ _) _
  · rfl
theorem toRandom (h : KeyChain.Claim) : ToRandom := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A
  have a := h _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (game ((board Q T L n).unanswered 4) A) (.random Oracle.law)
  have b := (((ideal_game F₀ ((board Q T L n).unanswered 4) A).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)
  unfold aside at a
  unfold forgery keyTerms chance random aside
  exact a.trans_eq ((add_assoc ..).trans (congrArg (· + _) b))
theorem sameMoves : SameMoves := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ A o m h x => by
  refine .sample_bind fun w => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) (h x) _).mono (one_mul m).le)
  rcases y with y | (_ | _ | ⟨j, c, x⟩) | _
  · exact ((Prog.Calls.call y).mono (one_mul _).ge).map
  any_goals trivial
  simp only [passing, KeyChain.publicSide, byOrigin, Suite.lookup]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; · trivial
  simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
end MoulinUnaided.MadeKeys
