import Sylvanite.Spec.Code.Pw.Limit
import Sylvanite.Spec.Math.Passwords.LimitDefs
/-! A ledger in memory, guarded steps of limit.rs, and `Behind`: a code game is the specification's behind a layer. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Limit Final Code

/-- A ledger in memory. -/
def mapLedger : limit.Ledger (ℕ → U64) where
  read t i := .ok (.Ok (t i.val), t)
  write t i x := .ok (.Ok (), Function.update t i.val x)

def mapLedger_spec : LedgerSpec mapLedger where
  view t i := (t i).val
  read _ _ := (WP.spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
  write t i x := (WP.spec_ok _).2 ⟨rfl, by funext j; by_cases e : j = i.val <;> simp [e]⟩

variable {η ρ σ T : Type}

/-- A guarded step: the refusal with the session that comes back, or the result; and the ledger. -/
def Run.guard (x : η → Result (limit.Step (Res ρ) σ × η × limit.Limit T)) : Run η ((Err × σ ⊕ Except Err ρ) × T) := fun h =>
  (Code.value (x h)).bind fun o => (match o.1 with
    | .Done r => (Run.res r).map Sum.inr
    | .Refused e s => (errV e).map fun e => Sum.inl (e, s)).map fun a => ((a, o.2.2.ledger), o.2.1)

namespace Setting
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {G G' α : Type} {RG : G → Type} {RG' : G' → Type}

/-- As `Alike`, where the code game has other calls than `g`. -/
def Across (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) G' RG' α) (g : Game G RG α)
    (f : (Bytes → Block) → ∀ {M : Model Bytes H}, Adv M (Option Bool) G' RG' α → Adv M (Option Bool) G RG α) : Prop :=
  ∀ A : Adv M (Option Bool) G' RG' α,
    (∀ O b, mean (R := H) (fun O => (cg O).play (M := N.slice O) A (some b)) =
      g.play (X.S.mapLeak noAttempt) X.hard (f O A) b) ∧
    ∀ O, (cg O).play (M := N.slice O) A =
      (g.play (M := N.slice O) (X.S.mapLeak noAttempt) X.hard (f O (M := N.slice O) A)).map some

/-- **The code's game is the specification's**, against the adversary that answers its oversized calls itself (`clip`)
and stands behind the layer `F`. -/
def Behind (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) G' RG' α) (g : Game G RG α)
    (F : Front G RG G' RG') : Prop :=
  X.Across N cg g fun O _ A => F.adv ((cg O).clip A)

end Setting

end Sylvanite.Impl.Pw
