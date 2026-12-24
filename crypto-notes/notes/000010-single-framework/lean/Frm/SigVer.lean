import Frm.SigFit
import Frm.EvVer
namespace Frm.Sig
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt A C : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- **The signer's output passes the verifier.** -/
theorem sign_correct (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (x : X) (m : In) (τ) :
    (S.alg (Pt := Pt)).pass S.vf uY x m τ = 1 := by
  simp only [Alg.pass, Pr, Sigma.alg, Prog.bind, Sigma.vf, E_ask, E_ret, E_coin]
  refine (E_congr _ fun k => ?_).trans (mass_unif hX)
  rw [Ev.E_again τ _ fun h r => ind (decide (S.φ (k + smul (S.chal h) x) = S.φ k + smul (S.chal r.1) (S.φ x)))]
  exact (E_congr _ fun r => by rw [S.lin]; simp).trans (Std.lazy_mass hY τ _)

/-- The signer with output (c, z), and the verifier that computes R = φ z − c · pk and tests c = H(pk, R, m). -/
def Sigma.short : Alg X (Pub Pt Y) In (K × X) HX HY where
  gen := S.gen
  pub x := .key (S.φ x)
  eval x m := .coin (Dist.unif S.uX) fun k => .ask (S.enc (S.φ x) (S.φ k) m) fun h => .ret (S.chal h, k + smul (S.chal h) x)
noncomputable def Sigma.vfShort : Pub Pt Y → In → K × X → Prog HX HY Bool
  | .key y, m, s => .ask (S.enc y (S.φ s.2 + smul (-s.1) y) m) fun h => .ret (decide (s.1 = S.chal h))
  | _, _, _ => .ret false
def simShort (_ : Nat) (p : List (Pub Pt Y)) (_ : In) (o : K × X) : Prog HX HY (List (Y × X)) :=
  .ret (match p with | .key y :: _ => [(S.φ o.2 + smul (-o.1) y, 0), (0, o.2)] | _ => [])
theorem short_recover (x k : X) (c : K) : S.φ (k + smul c x) + smul (-c) (S.φ x) = S.φ k := by rw [S.lin, add_neg]
theorem short_sim (uY : List HY) :
    Std.OutSim (late (Pt := Pt) S) S.short (fun _ => Dist.unif S.uX) mkSlot some 2 uY (simShort S) 0 where
  key _ _ _ _ _ h := by cases h
  slot k a g W m τ _ _ := fun G _ => by
    simp only [Std.trace, late, Std.hbind, Sigma.short, mkSlot, HP.prog, Std.two, simShort, Prog.bind, E_bind,
      List.nil_append, List.cons_append, Rat.add_zero, short_recover]
    exact le_of_eq' (E_coin (lazy uY) _ _ τ G).symm
/-- **Signatures (c, z) on any MPC layer**: the same program is as unforgeable as the signer with this output. -/
theorem short_engine (P : Pol Pt) (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) {uY : List HY}
    (hY : uY ≠ []) {δ : Rat} {R : Res (BH Pt (Lab Nat In) X (Y × X)) (BB (Pub Pt Y) (Y × X)) A C} {σ}
    (h : Realizes δ R σ ((box B).on (Std.stdSrc S.gen (S.short (Pt := Pt)).pub (fun _ => unif S.uX) mkSlot n))) (T) :
    forge P true S.vfShort (scheme (late S) P uY R) T ≤ cma S.short S.vfShort uY (Ev.toCma (((((σ.left HX HY).right _ _).comp
      (simRun (late S) P B _ _)).comp (Std.simStd (late S) P mkSlot some n (simShort S))).absorb T)) + δ := by
  have := Ev.engine_cma (F := S.short) P B hc hB n hY Rat.le_refl (late_shape S) (short_sim S uY) h S.vfShort T
  rwa [Rat.mul_zero, Rat.add_zero] at this

section eddsa
attribute [local instance] Ring.intCast
/-- A ring as a module over the integers. -/
@[reducible] def intMod (R : Type) [CommRing R] : Mod Int R where
  smul r a := (r : R) * a
  add_comm _ _ := by grind
  add_assoc _ _ _ := by grind
  zero_add _ := by grind
  smul_add _ _ _ := by grind
  add_smul r s a := by rw [Ring.intCast_add]; grind
  mul_smul r s a := by rw [Ring.intCast_mul]; grind
  one_smul a := by rw [Ring.intCast_one]; grind
  zero_smul a := by rw [Ring.intCast_zero]; grind
variable {G : Type} [Mod Int G] {L : Nat} [NeZero L]
omit [NeZero L] in
theorem smul_mod {g : G} (hg : smul (L : Int) g = 0) (a : Int) : smul (a % L) g = smul a g := by
  conv => rhs; rw [← Int.emod_add_ediv_mul a L, Mod.add_smul, Mod.mul_smul, hg, Lss.smul_zero, Lss.madd_zero (K := Int)]
theorem val_cast (a : Int) : (((a : Fin L).val : Nat) : Int) = a % L := by
  show ((Fin.intCast a : Fin L).val : Int) = _
  unfold Fin.intCast; split
  · next h => rw [Fin.val_ofNat, Int.natCast_emod, Int.natAbs_of_nonneg h]
  · next h =>
    have lt : a.natAbs % L < L := Nat.mod_lt _ (Nat.pos_of_neZero L)
    rw [Fin.val_neg', Fin.val_ofNat, Int.natCast_emod, Int.natCast_sub (Nat.le_of_lt lt), Int.natCast_emod,
      show ((a.natAbs : Nat) : Int) = -a by omega, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    refine Int.emod_eq_zero_of_dvd ⟨1 + -a / L, ?_⟩
    have := Int.emod_add_mul_ediv (-a) L
    grind
/-- EdDSA with uniform nonces: scalars modulo L, and points in any commutative group G with L g = 0. A forgery may name
a commitment R outside the subgroup of g, and the verifier tests z g = R + c · pk in G, with no cofactor. -/
def eddsa (g : G) (hg : smul (L : Int) g = 0) (gen : Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) :
    @Sigma Int (Fin L) G In HX HY _ (intMod _) _ :=
  @Sigma.mk Int (Fin L) G In HX HY _ (intMod _) _ (fun x => smul (x.val : Int) g) (fun a b r => by
    show smul (((a + (r : Fin L) * b).val : Nat) : Int) g = _
    rw [← Mod.mul_smul, ← Mod.add_smul, ← smul_mod hg (a + _), Fin.val_add, Fin.val_mul, Int.natCast_emod, Int.natCast_add,
      Int.natCast_emod, Int.natCast_mul, val_cast]
    congr 1
    rw [Int.add_emod_emod, Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod])
    gen (List.finRange L) enc chal
theorem eddsa_vf (g : G) (hg : smul (L : Int) g = 0) (gen enc) (chal : HY → Int) (y R : G) (m : In) (z : Fin L) :
    @Sigma.vf Int (Fin L) G In HX HY Pt _ (intMod _) _ (eddsa g hg gen enc chal) (.key y) m (R, z) =
      .ask (enc y R m) fun h => .ret (decide (smul (z.val : Int) g = R + smul (chal h) y)) := rfl
end eddsa

end Frm.Sig
