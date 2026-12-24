import MoulinMajority.Counted.Proof.Programs.LawRoute
import MoulinMajority.Counted.Proof.Programs.LawValue
noncomputable section
namespace MoulinMajority.Counted.Programs
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common
open Moulin.Engine (nth)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α I' Q' α' Z : Type} {R' : Q' → Type}

def streamAt (P : Z × Slot → Block) (z : Z) : Stream := glue big_blocks fun j => P (z, j)
theorem worth_whole (P : Z × Slot → Block) (z : Z) : worth P (whole z) = some (streamAt P z) :=
  worth_map (worth_each (v := fun j => P (z, j)) fun _ => rfl) _

def callVal (T : Dig → Omega → Weights) : (f : Fun) → f.Ans → f.Ans
  | .g s y, z => if h : s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = tieBytes x.1 x.2.1 x.2.2 then
      fun n => if n.val < 1280 then nth (T h.2.choose.1 h.2.choose.2.1 h.2.choose.2.2) n else z n else z
  | .hash _, z => z | .prf .., z => z
variable {k : Kit G} {M : ℕ} {ideal : Bool} {A : (x : StepCall G ⊕ SecretCall G) → Beneath G x → Prop} {s t F F'}
theorem vault_ora {z v} (h : A (.inl (.move (.online (.ora z)))) v) : Yields (vault ideal (Party G → Bytes) α) t A F' (.ora z) v :=
  Returns.down h .ret
theorem vault_ask {f u} (h : A (.inr (.ask f)) u) : Yields (vault ideal (Party G → Bytes) α) t A F' (.sec (.ask f)) u :=
  Returns.down h .ret
theorem top_ora {z v} (h : A (.inl (.move (.online (.ora z)))) v) :
    Yields (wireL k M α) s (Yields (vault ideal (Party G → Bytes) α) t A F') F (.ora z) v :=
  .limited rfl (Returns.down (x := Vault.ora z) (vault_ora h) .ret)
theorem top_fn {T} (h : ∀ rid ω, A (.inl (.move (.online (.ora (.tie rid ω))))) (T rid ω)) {f u} (e : A (.inr (.ask f)) u) :
    Yields (wireL k M α) s (Yields (vault ideal (Party G → Bytes) α) t A F') F (.fn f) (callVal T f u) := by
  refine .limited rfl ?_
  cases f with
  | hash y => exact Returns.down (x := Vault.sec (.ask (.hash y))) (vault_ask e) .ret
  | prf key w y => exact Returns.down (x := Vault.sec (.ask (.prf key w y))) (vault_ask e) .ret
  | g w y =>
    change Returns _ F (Prog.via (R' := Two Vault.Reply Nothing) (fun y => .ask (.inl y) .ret) ((·, s.2) <$> callFun (.g w y))) (_, s.2)
    simp only [callVal]
    by_cases c : w = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = tieBytes x.1 x.2.1 x.2.2
    · rw [dif_pos c, show callFun (G := G) (.g w y) = _ from congrArg (Prog.ask (Vault.sec (.ask (.g w y)))) (funext fun _ => dif_pos (by exact c))]
      exact Returns.down (x := Vault.sec (.ask (.g w y))) (vault_ask e) (Returns.down (x := Vault.ora _) (vault_ora (h _ _)) .ret)
    · rw [dif_neg c, show callFun (G := G) (.g w y) = _ from congrArg (Prog.ask (Vault.sec (.ask (.g w y)))) (funext fun _ => dif_neg (by exact c))]
      exact Returns.down (x := Vault.sec (.ask (.g w y))) (vault_ask e) .ret

abbrev Never : (x : Q') → R' x → Prop := fun _ _ => False
end MoulinMajority.Counted.Programs
