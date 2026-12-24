import Stateless.Steps.Main
import Stateless.Steps.Witness.Play
import Stateless.Steps.Witness.Signs
import Stateless.Steps.Witness.Mute
/-! # A session that starts has a reply, and honest runs sign at the design's sizes -/
noncomputable section
namespace Stateless.Steps.Witness
open Classical Common Finset
open Stateless.Sessions (Index Item TagKey KeyPiece Pieces label IsSignature)

section Starts
open Mute (lb la)
variable {Q : Type} {R : Q → Type} {α β : Type}
/-- The program never refuses. -/
def Sure (p : OptionT (Prog Q R) α) : Prop := Leaves (fun r => r.isSome = true) p.run
theorem sure_bind (p : OptionT (Prog Q R) α) (k : α → OptionT (Prog Q R) β) (hp : Sure p) (h : ∀ a, Sure (k a)) : Sure (p >>= k) :=
  lb _ _ hp fun r hr => by
    cases r with
    | none => cases hr
    | some a => exact h a
theorem sure_pure {a : α} : Sure (pure a : OptionT (Prog Q R) α) := rfl
theorem sure_lift (p : Prog Q R α) : Sure (OptionT.lift p) := lb _ _ (la p) fun _ _ => rfl
theorem sure_map (f : α → β) (p : OptionT (Prog Q R) α) (hp : Sure p) : Sure (f <$> p) := by
  rw [map_eq_pure_bind]; exact sure_bind _ _ hp fun _ => sure_pure
variable {P : Setup} {Memo : Type} (h : Hook P Q R Memo) (A : Mat)
theorem dealer_zero (s l inbox z) : Sure (dealerRound h A s l 0 inbox z) := by
  unfold dealerRound
  dsimp only
  rw [if_pos (Nat.zero_le _)]
  exact sure_pure
theorem evaluator_zero (s l g y inbox z) : Sure (evaluatorRound h A s l g y 0 inbox z) := by
  unfold evaluatorRound
  dsimp only
  rw [if_pos rfl]
  exact sure_pure
/-- A request with no delivery is answered once its session has started, under any hook. -/
theorem reply_zero (l : Dig) (rq : Request P) (y g) (h0 : rq.deliveries = []) : Sure (rounds h A l rq y g) := by
  unfold rounds round
  simp only [h0, List.length_nil, Nat.zero_le, need, if_true, List.zipIdx_nil, List.foldlM_nil]
  repeat' (first
    | exact sure_pure | exact sure_lift _ | exact dealer_zero h A _ _ _ _ | exact evaluator_zero h A _ _ _ _ _ _
    | exact sure_map _ _ (dealer_zero h A _ _ _ _)
    | (refine sure_bind _ _ ?_ fun _ => ?_)
    | split)
/-- **A session that starts has a reply 0.** On all draws and answers, the rounds of a request with no delivery give a reply. -/
theorem started_replies (l : Dig) (rq : Request P) (y g) (h0 : rq.deliveries = []) :
    Leaves (fun r => r.isSome = true) (rounds h A l rq y g).run := reply_zero h A l rq y g h0
end Starts

/-- `HonestRunSigns` has an instance at the design's sizes, for every hash, matrix, short key, message and corrupt party. -/
theorem signs_instance (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (sk : Pair) (J : Party) (msg : Bytes)
    (h1 : size sk.1 ≤ 4) (h2 : size sk.2 ≤ 4) (κ : Party → Party → TagKey) :
    ∃ P : Setup, Fintype.card P.F.E = 2 ^ 256 ∧ P.blocks = 1536 ∧ ∀ held : Held P,
    ∃ (key : Party → KeyPiece) (F : Pieces) (s₀ s : Sess) (x : Index), s.S.msg = msg ∧
      let t := image a.2 sk; let pk := PK.of a t; let mu := muOf H pk s.S.msg
      let h := Hook.real H a.2 pk t J held key F κ
      let run (s : Sess) := coordinate (fun _ => answer H a.2 pk J h) (fun w => StateT.lift (slotOf h w)) s
      (World.plain H expandA).Pr (aside (Own.law P) do
        let (r₀, z) ← run s₀ (fun _ => []) (s₀.C.E + 4) ⟨∅, ∅, ∅⟩
        let (r, z) ← run s (factsFrom s₀ r₀ s) (s.C.E + 7) z
        pure (∃ m ∈ r 1, ∃ σ ∈ m.sig (0, x), IsSignature H a.2 sk J F mu σ ∧
          LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 pk s.S.msg σ) True = 1 ∧
          z.Approved (label mu) ∧ s.S.msg ∈ z.asked)) = 1 := by
  obtain ⟨P, hE, hb⟩ := Witness.setup_exists
  refine ⟨P, hE, hb, fun held => ?_⟩
  obtain ⟨key, F, s₀, s, hi, x, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, -, -, k15⟩ :=
    Witness.signs_premises H a sk msg h1 h2
  exact ⟨key, F, s₀, s, x, k12, honestRunSigns' P H expandA a sk J held key F κ s₀ s hi x h1 h2 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k15⟩
end Stateless.Steps.Witness
