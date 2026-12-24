import Graupel.Keygen.Quantum.Proof.Acts
import Common.Hops.Proof.BoxFactor
/-! # A second part that is a function of the first, with depth -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common Common.Hop Common.Hop.Rule _root_.Quantum

theorem range_nonneg (q d h M : ℕ) : 0 ≤ smallRange q d h M := by unfold smallRange; positivity
theorem factors : Factors := by
  intro X P Y Z _ _ _ _ s B q d h M b pos le ⟨𝒜, caps, e⟩
  obtain ⟨⟨-, -, -, -, fr, -⟩, -, -, ⟨-, -, -, deep⟩, -⟩ := Quantum.allClaims
  obtain ⟨framing, c⟩ := fr _ _ _ _ 𝒜 (fun _ => true) 1 q d h
  let L := sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id
  have rule := framing ▸ deep _ _ _ _ 1 q d h (c caps) 1 0 M pos X P Y Z s (relayOf L ()) le
  replace rule := run_relayOf L () _ ▸ rule (fits_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id _ fun _ => rfl)
  have same (c : Bool) : (factoring Y Z s c).chance B = SmallRange.chance s c (L.run 𝒜.shadow ()) := by
    have moved {Z' : Type} {V : Z' → Type} (ν : (z : Z') → PMF (V z)) (g : (x : X) → Prog Z' V (Y × Z (s x))) :
        lazy ν (((B ()).via g).bind fun b => .ret (id b)) (fun _ => none) =
          lazy ν (((𝒜.shadow ()).via g).bind fun b => .ret (id b)) fun _ => none :=
      Prog.Same.lazy_eq ((Prog.Same.via (e ()) g).left _) _ _
    cases c
    · exact ((Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1).trans (congrArg (fun p : PMF Bool => (p true).toReal)
        ((congrArg (lazy _ · _) (play_route call B _ (by simp))).trans ((moved _ _).trans (congrArg (lazy _ · _)
          (served_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id _ fun c => call (R := fun x => Y × Z (s x)) c.point).symm))))
    · exact ((Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1).trans (congrArg (fun p : PMF Bool => (p true).toReal)
        ((congrArg (lazy _ · _) (play_route (SmallRange.factored s) B _ (by simp))).trans ((moved _ _).trans (congrArg (lazy _ · _)
          (served_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id _ fun c => SmallRange.factored s c.point).symm))))
  simp only [Nat.cast_one, mul_one, Nat.cast_zero, zero_add, one_mul] at rule
  cases b <;> rw [same, same]
  exacts [rule.2, rule.1]
end Graupel.Keygen.Quantum
