import MoulinHelped.Sealed.OnBytes.Refused.Statement
import MoulinHelped.Sealed.OnBytes.Main
import Common.Threshold.Refused.Proof.Spoil
/-! # The process on bytes does not read the old committee of a command to reshare -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Refused.Proof
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Common.Threshold.Refused.Proof
open MoulinMajority
open MoulinHelped.Sessions (types)
theorem deaf (G : Setup) (V : Type) (N : Setting G V) : (Model.static fun c => c.T - 1 : Model (onBytes N)).Deaf := static_deaf fun _ _ x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
section
variable {G : Setup} {V : Type} (D : Form G V) (N : Setting G V)
theorem never : (onBytes N).NeverReshares (.nothing, none) := fun _ _ _ _ _ _ _ => rfl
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
/-- The reading of the log commutes with the void committees. -/
theorem read_voided (g : Config (onBytes N)) : (asRead { g with log := g.log.voided }).log = (asRead g).log.voided := by
  simp only [asRead, Log.voided, List.map_map]
  refine congrArg (fun f => Log.mk _ (List.map f _)) (funext fun e => ?_)
  rcases e with ⟨i, r, (_ | _ | _ | _ | _) | _, y, n⟩ | _ <;> rfl
/-- The goal with no word on commands to reshare. -/
def clean (level : Fin 5) : Goal (onBytes N) (Forgery (types G V)) := fun f g => do
  pure ((← (onBytes N).verify g.log.pub f.origin.key f.msg f.sig) ∧ Spoil.Clean (model N.form) level (asRead g).log f ∧ Budget (asRead g).log)
theorem goal_eq (level) : (Goal.voided fun a g => do pure ((← ((model N.form).unapproved level a (asRead g)).via N.oracle) ∧ Budget (asRead g).log)) = clean N level := by
  funext f g
  rw [Goal.voided, clean, Spoil.via_form, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun v => congrArg (Prog.ret) (propext ?_))
  rw [read_voided, budget_voided]
  rw [Spoil.clean_iff (M := model N.form) (fun _ _ t => t.1), and_assoc]
theorem strict_clean (level A) : strict N level A =
    (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt (clean N level) A := by
  rw [strict, goal_eq]
theorem stricter (level A) : forgeryOnBytes N level A ≤ strict N level A := by
  rw [strict_clean]
  refine adv_le (fun f g => ?_) _ _ _
  rw [clean, Spoil.via_form, LawfulMonad.bind_assoc]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨a, p⟩, n⟩, b⟩ => ⟨a, Spoil.clean_of _ _ _ p n, b⟩
/-- The forced loss fails on the new win: at each level, for each command. -/
theorem kept (level) (a) (i h new aux) : strict N level (spoil i h new aux a) = forgeryOnBytes N level fun _ => pure a := by
  rw [strict_clean, Spoil.spoil_same _ (never N) _ (clean N level) a i h new aux fun g => by
    show (_ >>= fun v => pure (v ∧ Spoil.Clean (model N.form) level ((asRead g).log.add (.step i 0 (.inl (.reshare h new aux)) (.nothing, none) [])) a ∧
      Budget ((asRead g).log.add (.step i 0 (.inl (.reshare h new aux)) (.nothing, none) [])))) = _
    rw [propext (Spoil.clean_add (model N.form) level (asRead g).log a i 0 h new aux (.nothing, none)), propext (budget_add N.form (asRead g).log i 0 _)]
    rfl, ← strict_clean]
  exact swap_exact _ _ _ _ _ _ (deaf G V N) ..
/-- It holds on the win of the common game. -/
theorem lost (a : Forgery (types G V)) (i aux) (m : i ∈ a.origin.com.parties) (hi : i ∉ G.corrupt) :
    forgeryOnBytes N 0 (spoil i a.origin ⟨0, ∅, 0⟩ aux a) = 0 :=
  Spoil.spoil_zero _ (never N) _ _ _ _ _ _ _ hi (fun _ => trivial) (fun g ⟨o, n, s⟩ => by
    rw [Spoil.via_form, LawfulMonad.bind_assoc]
    exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun v _ x =>
      Spoil.lost_zero (model N.form) (fun _ _ t => t.1) (asRead g).log _ 0 aux i 0 m ⟨o, n, List.mem_map.2 ⟨_, s, rfl⟩⟩ x.1.1.2) _
end
theorem meets : Meets := fun G V X => ⟨deaf G V X, never X⟩
theorem stricter' : Stricter := fun _ _ X => ⟨stricter X, lost X, kept X⟩
theorem unforgeable : Unforgeable := fun G V N n₀ M₀ S₀ n M level A f a o m =>
  (swap_exact _ _ _ _ _ _ (deaf G V N) ..).trans_le
    (bytes_unforgeable G V N n₀ M₀ S₀ n M level _ f a (swap_oracles o) (swap_sends m))
theorem quantum : UnforgeableQuantum := fun G V N n₀ M₀ S₀ n d h M level A f a u m => by
  have e : strict N level A.shadow = forgeryOnBytes N level (A.inside (onBytes N).swap).shadow := swap_quantum (deaf G V N) u ..
  rw [e]
  exact bytes_unforgeable_quantum G V N n₀ M₀ S₀ n d h M level _ f a (swap_caps u) (swap_sends_quantum u m)
end MoulinHelped.Sealed.OnBytes.Refused.Proof
