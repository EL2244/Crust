import Model.PB.RfBat
set_option linter.unusedSectionVars false
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}
attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg pickSeed hidK hidB hk d2Of tab look
  bytesOf FKey.rho liveOf HBat.w HBat.v Par.kits wsOf StH.at G2.tout G2.tkey Views.out Views.key shut zShare keyOf partOf form Views.opens

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {i : Id} {R : Par} {x : Fix} (hB : IsBat g n R x)
include hI L0 hB
theorem does_row {G I L} (hl : Legal E h cap (.form n i (.row G I L))) : Does E cap k j h g s ps τ n R x i (.row G I L) := by
  intro sh ke v ev
  obtain ⟨rfl, t, tr⟩ := truth_row hI hB (.inl hl)
  obtain ⟨-, o, c, -, all⟩ := picked hI L0 hB t
  have fin := (LB.of_link hI L0 (.form n i (.row (R.partySlot i) I L), .vec v)).to_link fun _ => ⟨trivial, trivial⟩
  simp only [What.job, work, c, if_true]
  rw [← tr o all]
  exact Sure.ret ⟨congrArg AH.vec ev.symm, fin⟩

theorem does_chk {G I l ys} (hl : Legal E h cap (.form n i (.chk G I l ys))) : Does E cap k j h g s ps τ n R x i (.chk G I l ys) := by
  intro sh ke v ev
  obtain ⟨rfl, lt, t⟩ := truth_chk hI hB (.inl hl)
  obtain ⟨-, o, c, -⟩ := picked hI L0 hB t
  have fin := (LB.of_link hI L0 (.form n i (.chk (R.partySlot i) I l ys), .vec v)).to_link fun _ => ⟨trivial, trivial⟩
  simp only [What.job, work, c, lt, if_true]
  exact Sure.ret ⟨congrArg AH.vec ev.symm, fin⟩
end

end E2E.PB.Rf
