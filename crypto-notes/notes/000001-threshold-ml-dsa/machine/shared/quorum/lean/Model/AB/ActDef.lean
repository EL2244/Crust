import Model.AB.Truth
import Model.AB.Eng
/-! The first pass of a run of the line. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

/-- The reply y takes place i of run n through its first pass. b is the run after the plain step. -/
def StFix (c : Cx) (kd : Kind) : Prop := ∀ h s σ z τ M f f' (n : Nat) (b0 b : LR) (y y' : HR) i rp o cs f0, At c h s σ z τ → Gen (flat h) c.cap →
  c.Cont f f' → s.runs[n]? = some (b0, y) → b = { b0 with t := b.t } → b.R.kind = kd → b.cs = none → (kd = .reshare → b.md = some true) →
  (if kd = .keygen then s.nk = c.j else n ∈ σ.lin) →
  (passV (if kd = .keygen then fun b cs => lawK c.k b.w0 (b.a0 cs) else lawV) (b, y) i o cs f0).E (fun r =>
      f (.a (kept s.v n i r.1).1, ((.q (.reply n i rp) M, .a (kept s.v n i r.1).1) :: h,
        ⟨(kept s.v n i r.1).2, s.runs.set n r.2, if kd = .keygen then s.nk + 1 else s.nk⟩)) τ) ≤
    exF c.E c.k c.cap.blk (σ.fix c.E n b (cs.take (b.R.k + 6)) fun σ' b' =>
      .ret (VA.out (.pass Vec.nil.sec cs (if b'.R.kind = .reshare then f0 else b'.F i)), σ'.put n (b', y'))) z τ
      fun r z' τ' => f' (.a r.1, (r.2, z')) τ'

end E2E.AB
