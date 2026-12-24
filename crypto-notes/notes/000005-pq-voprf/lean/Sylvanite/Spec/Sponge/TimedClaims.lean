import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Spec.Sponge.Timed
import Sylvanite.Spec.Cost.Data
/-!
Definitions for the cost claims when only Keccak-f[1600] is ideal: `EffortP`, `drawnP`, `AlikeP`, `CheapP`, and
`coded`, the adversary with the simulator code built in. The machines run the adversary with the simulator code built
in, which adds `330000 + 748 d` steps and a string of fewer than `136 d` bytes for each call of the permutation. The
theorems take `2 ^ 15 ≤ d` and `136 d < 2 ^ 30`.
-/
open ENNReal Aeneas Aeneas.Std
namespace Sylvanite.Cost
open Final Model Scheme

variable {G α : Type} {RG : G → Type}

/-- `Effort` for an adversary that also calls the permutation. -/
structure EffortP (A : timedP.Adv G RG α) (nums : G → List ℕ) (strs : G → List Bytes)
    (out : α → List Bytes) (t l : ℕ) : Prop where
  ticks : A.Cost (Sum.elim (Sum.elim (Sum.elim (fun n => n) fun _ => 0) fun _ => 0) fun _ => 0) t
  writes :
    let w (m : List Bytes) := if m.length ≤ 2 ^ 10 ∧ ∀ b ∈ m, b.length < 2 ^ 30 then size m + 1 else l + 1
    A.Bound (Sum.elim (Sum.elim (fun _ => 0) fun b => w [b]) fun q =>
      if ∀ i ∈ nums q, i < 2 ^ 128 then w (strs q) else l + 1) l
      fun a => (∀ b ∈ out a, b.length < 2 ^ 30) ∧ size (out a) ≤ l

noncomputable abbrev silent (A : timedP.Adv G RG α) : Rpm.Adv G RG α := (dropTicks _).adv A

/-- `drawn` and `Alike` in the permutation model. -/
noncomputable def drawnP {Leak} (A : timedP.Adv Pw (Pw.Ans Leak) α) : timedP.Adv Told (Told.Out Leak) α :=
  A.subst fun
    | .inl q => alone (Comp.ask q)
    | .inr (.enrol D) => Comp.coin D >>= fun x => call (RG := Told.Out Leak) (.set x)
    | .inr q => call (RG := Told.Out Leak) (.pw q)
def AlikeP (A B : timedP.Adv G RG α) : Prop :=
  ∀ (τ : Type) (h : ∀ q, τ → PMF (_ × τ)) (t : τ), (silent A).run h t = (silent B).run h t

def isTickP : (timedP.E ⊕ Bytes) ⊕ G → Prop
  | .inl (.inl (.inl n)) => 1 ≤ n
  | _ => False

variable {Z : Suite} {Leak : Type} (d : Usize) (Γ : Play Rpm Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (L : S.Last) (Y : Simulator Rom Rom Leak) (M : Machines Z Leak)
  (k : Numbers) (extra : ℕ → Count → ℕ → ℕ)

/-- The adversary with the simulator code built in. -/
noncomputable abbrev coded (A : timedP.Adv G RG α) : timed.Adv G RG α := (Sim.emul d).adv A

/-- `Cheap`, with the premise on the coins of `A` itself. -/
def CheapP (A : timedP.Adv G RG α) (F : ℕ → Forger Z) (u t e v : ℕ) : Prop :=
  ∀ i < u, M.Run (F i) t e v ∧ (Words isTickP A → M.Fair (F i))

end Sylvanite.Cost
