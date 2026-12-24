import MoulinHelped.Sealed.Refused.Statement
import MoulinHelped.Sealed.Main
import Common.Threshold.Refused.Proof.Spoil
/-! # The sealed layer does not read the old committee of a command to reshare -/
noncomputable section
namespace MoulinHelped.Sealed.Refused.Proof
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Common.Threshold.Refused.Proof
open MoulinMajority
open MoulinHelped.Sessions (types)
theorem deaf (G : Setup) (V : Type) (D : Form G V) : (model D).Deaf := static_deaf fun _ _ x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
section
variable {G : Setup} {V : Type} (D : Form G V)
theorem never : (layered D).NeverReshares (.nothing, none) := fun _ _ _ _ _ _ _ => rfl
theorem ages_voided (w : Log (layered D)) : ages w.voided = ages w := by
  funext j rid
  simp only [ages, Log.voided, List.filterMap_map]
  refine congrArg (List.filterMap · _) (funext fun e => ?_)
  rcases e with ⟨i, r, x, ⟨y, _ | _⟩, n⟩ | _ <;> rfl
theorem budget_voided (w : Log (layered D)) : Budget w.voided ↔ Budget w := by
  simp only [Budget, Good, ages_voided, corrupt_voided]
  exact ⟨fun b i run x y t rid n notes m => b i run _ y t rid n notes (mem_voided.2 ⟨x, rfl, m⟩),
    fun b i run x y t rid n notes m => let ⟨z, _, m⟩ := mem_voided.1 m; b i run z y t rid n notes m⟩
theorem budget_add (w : Log (layered D)) (i r x) : Budget (w.add (.step i r x (.nothing, none) [])) ↔ Budget w := by
  have c : (w.add (.step i r x (.nothing, none) [])).Corrupt = w.Corrupt := by funext j; simp [Log.Corrupt, Log.add]
  have a : ages (w.add (.step i r x (.nothing, none) [])) = ages w := rfl
  simp only [Budget, Good, c, a]
  simp [Log.add]
/-- The goal with no word on commands to reshare. -/
def clean (level : Fin 5) : Goal (layered D) (Forgery (types G V)) := fun f g => do
  pure ((← (layered D).verify g.log.pub f.origin.key f.msg f.sig) ∧ Spoil.Clean (model D) level g.log f ∧ Budget g.log)
theorem goal_eq (level) : (Goal.voided fun f g => do pure ((← (model D).unapproved level f g) ∧ Budget g.log)) = clean D level := by
  funext f g
  simp only [Goal.voided, clean, Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, budget_voided]
  refine congrArg _ (funext fun v => congrArg _ (propext ?_))
  rw [Spoil.clean_iff (M := model D) (fun _ _ t => t.1), and_assoc]
theorem strict_clean (level A) : strict D level A = (model D).adv (.random (Oracle.law G)) G.corrupt (clean D level) A := by
  rw [strict, goal_eq]
theorem stricter (level A) : forgery D level A ≤ strict D level A := by
  rw [strict_clean]
  refine adv_le (fun f g => ?_) _ _ _
  simp only [clean, Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨a, p⟩, n⟩, b⟩ => ⟨a, Spoil.clean_of _ _ _ p n, b⟩
/-- The forced loss fails on the new win: at each level, for each command. -/
theorem kept (level) (a) (i h new aux) : strict D level (spoil i h new aux a) = forgery D level fun _ => pure a := by
  rw [strict_clean, Spoil.spoil_same _ (never D) _ (clean D level) a i h new aux fun g => by
    show (_ >>= fun v => pure (v ∧ Spoil.Clean (model D) level (g.log.add _) a ∧ Budget (g.log.add _))) = _
    rw [propext (Spoil.clean_add (model D) level g.log a i 0 h new aux (.nothing, none)), propext (budget_add D g.log i 0 _)]
    rfl, ← strict_clean]
  exact swap_exact _ _ _ _ _ _ (deaf G V D) ..
/-- It holds on the win of the common game. -/
theorem lost (a : Forgery (types G V)) (i aux) (m : i ∈ a.origin.com.parties) (hi : i ∉ G.corrupt) :
    forgery D 0 (spoil i a.origin ⟨0, ∅, 0⟩ aux a) = 0 :=
  Spoil.spoil_zero _ (never D) _ _ _ _ _ _ _ hi (fun _ => trivial) (fun g s => by
    simp only [Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun v _ x =>
      Spoil.lost_zero (model D) (fun _ _ t => t.1) g.log _ 0 aux i 0 m s x.1.1.2) _
end
theorem meets : Meets := fun G V X => ⟨deaf G V X, never X⟩
theorem stricter' : Stricter := fun _ _ X => ⟨stricter X, lost X, kept X⟩
theorem unforgeable : Unforgeable := fun G V D n₀ M₀ S₀ n M level A f o m =>
  (swap_exact _ _ _ _ _ _ (deaf G V D) ..).trans_le
    (Sealed.unforgeable G V D n₀ M₀ S₀ n M level _ f (swap_oracles o) (swap_sends m))
theorem quantum : UnforgeableQuantum := fun G V D n₀ M₀ S₀ n d h M level A f u m => by
  have e : strict D level A.shadow = forgery D level (A.inside (layered D).swap).shadow := swap_quantum (deaf G V D) u ..
  rw [e]
  exact Sealed.unforgeable_quantum G V D n₀ M₀ S₀ n d h M level _ f (swap_caps u) (swap_sends_quantum u m)
end MoulinHelped.Sealed.Refused.Proof
