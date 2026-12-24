import Refine.Flat.Statement.Game
import Aggregate.Proof.Wp
/-! # The moves of the game on bytes

The game is written out for one adversary that makes each kind of move. -/
noncomputable section
namespace Refine.Flat.Witness
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) {Play : Type}
/-- An adversary among two honest keys. It asks key 0 to sign m, corrupts key 1, hashes x, and ends on the three answers. -/
def scripted (m : Bytes) (x : Slice U8) (pick : (Fin 2 → Γ.PK) → Option Γ.Sig → Γ.SK → Block → Play) : OnBytes F 2 Play :=
  fun pk => .ask (.inl (.sign 0 m)) fun s => .ask (.inl (.corrupt 1)) fun k => .ask (.inr x) fun d => .ret (pick pk s k d)
/-- **The game on these moves.** The signer, the secret key and the function that the code runs on give the answers. The
adversary makes one call of the hash, and it wins exactly where the code fails or accepts another message under key 0. -/
def Moves : Prop := ∀ [Fintype (Slice U8)] [Fintype Block] (code : Sha → Play → Result (Option (List (Γ.PK × Bytes)))) m x pick,
  (∀ pk, (scripted F m x pick pk).Calls (·.isRight) 1) ∧
  onBytes code id (scripted F m x pick) = chance (do
    let H ← sample (unif Sha)
    let keys ← each 2 fun _ => Γ.keygen
    let s ← Γ.sign (keys 0).2 m
    pure (∀ r, code H (pick (pub keys) s (keys 1).2 (H x)) = .ok r → ∃ pairs ∈ r, ∃ e ∈ pairs, e.1 = (keys 0).1 ∧ e.2 ≠ m))

theorem moves : Moves (Play := Play) F := by
  intro _ _ code m x pick
  refine ⟨fun pk => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_⟩
  unfold onBytes contest
  refine congrArg chance (congrArg _ (funext fun H => congrArg _ (funext fun keys => ?_)))
  show Prog.bind (Prog.bind (Prog.bind (inside (Γ.sign (keys 0).2 m)) _) _) _ = Prog.bind _ _
  simp only [inside_closed, bind_assoc']
  refine congrArg _ (funext fun s => congrArg Prog.ret (propext (forall₂_congr fun r _ => exists_congr fun pairs =>
    and_congr_right fun _ => ?_)))
  simp [Fin.exists_fin_two]

end Refine.Flat.Witness
