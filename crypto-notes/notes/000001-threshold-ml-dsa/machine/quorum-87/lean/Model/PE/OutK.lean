import Model.Run
/-! The output of a key generation as a function of the output of its circuit. -/
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields
attribute [local irreducible] keygen

noncomputable def outKp (o : KeyOut FP) (φ : Pl → Val) (s : Val → FP) (n : Nat) : FP :=
  if n < 3840 then (o.s n).eval fun x => s (φ x) else if n < 3968 then (gam realC o.γ (n - 3840)).eval fun x => s (φ x)
  else if n < 5504 then 0
  else if n < 5506 then (o.bit (n - 5504)).eval fun x => s (φ x) else if n < 5518 then s (.inr (86 + (n - 5506)))
  else if n < 5604 then s (.inr (n - 5518)) else 0
theorem outK_p (R : Par) (c0 : List Common) (s : Val → FP) (u : Val → Fq) :
    (R.outK c0 s u).p = outKp ((keygen realC).out (R.zp c0)) (R.plc c0) s := rfl
private theorem sec_eq {a b : Sec} (e : a.p = b.p) (e' : ∀ n, a.q n = b.q n) : a = b := by
  cases a; cases b; cases e; cases funext e'; rfl
theorem outK_congr {R R' : Par} {cs cs' : List Common} (e : R.zp cs = R'.zp cs') (e' : R.plc cs = R'.plc cs') (s : Val → FP) (u : Val → Fq) :
    R.outK cs s u = R'.outK cs' s u :=
  sec_eq (by rw [outK_p, outK_p, e, e']) fun _ => rfl

end E2E.PE
