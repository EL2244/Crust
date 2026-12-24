import Model.AG.Stmt
import Model.AG.Upper
set_option exponentiation.threshold 400
/-! All hops, joined. -/
namespace E2E.AG
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.AX E2E.AL E2E.AD E2E.Fig
variable {K : Kem1}

structure HopsL (S : Sys NQ EA) (sim : SimB) : Prop where
  a : StmtA
  e : StmtEA S
  sum : StmtSum
  c : AL.StmtC
  b : StmtBA S sim
  bb : StmtBB sim
  w : AW.StmtWN
  two : AW.StTwo
/-- x is at most z and a sum over the key generations, each part a chance of T j at the pool of seeds. -/
def Parts (G : End) (cap : Caps) (T : Nat → Env → Adv2) (a b : Nat) (x z : Rat) : Prop :=
  Within2 T a b ∧ ∃ ε : Nat → Rat, x - z ≤ Skel.lsum (List.range cap.kg) ε ∧
    ∀ j, ε j ≤ envLaw.E (fun E => succ3 G E cap.blk (T j E)) + PF2.poolLoss cap.blk a b
theorem arL {a b c d z : Rat} (h1 : a ≤ b) (h2 : b ≤ c + z) (h3 : c ≤ d) : a ≤ d + z := by grind
theorem arM {a b z : Rat} (h : a ≤ b + z) : a - z ≤ b := by grind
attribute [local irreducible] progA AW.succFS succ3 vaultSysA valA envLaw in
theorem lower {S : Sys NQ EA} {sim : SimB} (H : HopsL S sim) {G : End} (hG : G.Ok) {U : Setup} {nC : Nat} (hU : Sets U nC) (cap : Caps)
    {A : AdvA Out} {qH qM : Nat} (hA : WithinI A qH qM) :
    Parts G cap (adv2 sim U cap A (forgedA G)) (qH + 384 * qM + 3) (8 * qM) (succUFA G U cap false A) (cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384)) := by
  have b : ∀ j E, Budget AW.QS.isHash (sim E j (progA U cap false A (forgedA G) E)) (qH + 384 * qM + 3) ∧
      Budget AW.QS.isMsg (sim E j (progA U cap false A (forgedA G) E)) (8 * qM) := fun j E =>
    have c := H.c G U cap false E A qH qM (hA E).1 (hA E).2
    have d := H.bb E j _ _ _ _ c.1 c.2
    ⟨d.1.mono (by omega), d.2.mono (by omega)⟩
  refine ⟨fun j E => H.two _ _ E _ _ _ (b j E).1 (b j E).2,
    fun j => envLaw.E fun E => AW.succFS cap.run E cap.blk (finishN G E) (sim E j (progA U cap false A (forgedA G) E)), arM ?_,
    fun j => plus_const _ (PF2.poolLoss_nonneg ..) fun E => H.w _ G E _ _ _ _ hG (b j E).1 (b j E).2⟩
  rw [← E_lsum]
  unfold succUFA playA
  exact plus_const _ (Rat.mul_nonneg Rat.natCast_nonneg (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) fun E =>
    arL (H.a G U nC cap false E A hU) (H.e G E nC cap _ _ _) (Rat.le_trans (H.sum ..) (lsum_le fun j _ => H.b G E nC cap j _ _))
theorem onlyH_forgedN (G : End) : OnlyHA (K := K) (rforgedN G) := fun E o U s => by
  unfold rforgedN; split
  · exact SK.liftB_calls _
  · trivial

structure HopsA (K : Kem1) (simR : SimR K) (S : Sys NQ EA) (sim : SimB) : Prop where
  store : StmtStoreA K
  ref : StmtRefA K simR
  refB : StmtRefB K simR
  low : HopsL S sim
section
variable (simR : SimR K) (sim : SimB) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
/-- The callers of the functionality with the call chalIx for the adversary A of the typed game, and the forger. -/
noncomputable def callers (G : End) (A : RAdvA K Out) : Nat → Env → Adv2 :=
  adv2 sim (wide U cap) cap (simR cd U cap c.np c.nk c.cm named A) (forgedA G)
noncomputable def forgerA (H : AnaL) (A : RAdvA K Out) : Forger := koAll2 H cap.blk cap.kg (callers simR sim cd U cap c named .one A)
end

end E2E.AG
