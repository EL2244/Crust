import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Witness.Controls.RunShowHubDef
import MoulinMajority.Witness.Runs.Pass
open Moulin MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def walkR (n : ℕ) : Broadcast G3 :=
  if n = 0 then { nonces := fun j => .inl j.val } else if n = 2 then { audited := range 4 } else {}
def walkReply (n : ℕ) (b : Party G3 → Message G3) : Broadcast G3 := (honest t3 false b (walkR n)).broadcast
def walkPriv (n : ℕ) (b : Party G3 → Message G3) (j : Party G3) : Private G3 := (honest t3 false b (walkR n)).priv j
def walkRounds : ℕ → ℕ → (Party G3 → Message G3) → Prog (Move G3) Move.Reply Fp
  | 0, _, _ => .ret 0
  | k + 1, n, b => .ask (.reply 1 (walkReply n b) (walkPriv n b s1')) fun (y1 : Response G3) => match y1 with
    | .sent b1 => .ask (.reply 0 (walkReply n b) (walkPriv n b s0)) fun y0 =>
        .ask (.reply 2 (walkReply n b) (walkPriv n b s2)) fun y2 => walkRounds k (n + 1) ![hubBody y0, b1, hubBody y2]
    | _ => .ask (.abort 0) fun z0 => .ask (.abort 2) fun z2 => .ret (guess (hubKeys z0) (hubKeys z2))
def A2 : Prog (Move G3) Move.Reply Fp :=
  .ask (.start s0 t3) fun y0 => .ask (.start s1' t3) fun y1 => .ask (.start s2 t3) fun y2 =>
    walkRounds 31 0 ![hubBody y0, hubBody y1, hubBody y2]

def ShowWalks2 (mem : Member) (lock : Bool) : Prop :=
  worthC mem lock Task.plan (mode' Task.plan (U1 G3) true (·.redraw Task.plan) G3.maxRuns) (pay1 G3) A2 s1 ≤
    (Fintype.card Fp : ℝ≥0∞)⁻¹ ∧
  2⁻¹ ≤ worthC mem lock Task.plan (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) (pay1 G3) A2 s1

theorem showHub_of2 {mem : Member} {lock : Bool} (h : ShowWalks2 mem lock) : ShowHub mem lock := ⟨Task.plan, A2, fits3, h⟩
end MoulinMajority.Ablation.Game
