import Frm.SigVer
import Frm.CmaAbs
namespace Frm
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)

section wide
variable {Pt Pb In K Out Sg HX HY A C : Type}
/-- The simulator that passes every call on and reads each output of the algorithm through back. -/
def narrow (Pt Pb In HX HY : Type) (back : Sg → Out) : Simu (FA Pt In HX) (FC Pt Pb In Out HY) (FA Pt In HX) (FC Pt Pb In Sg HY) :=
  ⟨Unit, (), fun _ q => (call q).map fun c => (match c with
    | .y y => .y y | .appr l => .appr l | .pub p => .pub p | .unit => .unit | .out o => .out (back o), ())⟩
theorem narrow_realizes (F : Alg K Pb In Out HX HY) (ev : K → In → Prog HX HY Sg) (back : Sg → Out) {uY : List HY}
    (h : ∀ k m τ G, ((F.eval k m).run (lazy uY) τ).E G = ((ev k m).run (lazy uY) τ).E fun r => G (back r.1, r.2))
    (P : Pol Pt) (once : Bool) :
    Realizes 0 (F.res P once uY) (narrow Pt Pb In HX HY back) ((⟨F.gen, F.pub, ev⟩ : Alg K Pb In Sg HX HY).res P once uY) :=
  Le.of_map (R := F.res P once uY)
    (R' := (narrow Pt Pb In HX HY back).on ((⟨F.gen, F.pub, ev⟩ : Alg K Pb In Sg HX HY).res P once uY)) (fun s => ((), s))
    (fun G => E_map _ _ _) (fun s q G => (E_map _ _ _).trans (by cases q <;> rfl)) fun s q G => by
      refine (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ?_))
      cases q with
      | eval m =>
        simp only [Alg.res]
        split
        · rw [E_map, E_map, h]
        · rw [E_zero_dist, E_zero_dist]
      | _ => simp only [Alg.res, E_map, E_pure]
/-- **Forgeries in a larger set of signatures.** Let ev be F's algorithm with its outputs written in a set Sg, from which back
reads them again. Whatever realizes F is as unforgeable, for any verifier on Sg, as the signer ev. -/
theorem Ev.realizes_cma_wide {δ : Rat} (P : Pol Pt) (once : Bool) (F : Alg K Pb In Out HX HY) (ev : K → In → Prog HX HY Sg)
    (back : Sg → Out) {uY : List HY}
    (hb : ∀ k m τ G, ((F.eval k m).run (lazy uY) τ).E G = ((ev k m).run (lazy uY) τ).E fun r => G (back r.1, r.2))
    (vf : Pb → In → Sg → Prog HX HY Bool) {R : Res (SH Pt In HX) (SB Pb HY) A C} {σ} (h : Realizes δ R σ (F.res P once uY)) (T) :
    forge P once vf R T ≤ cma ⟨F.gen, F.pub, ev⟩ vf uY (Ev.toCma ((σ.comp (narrow Pt Pb In HX HY back)).absorb T)) + δ := by
  have := Ev.realizes_cma P once vf _ uY (h.trans (narrow_realizes F ev back hb P once)) T
  rwa [Rat.add_zero] at this
end wide

namespace Sig
open Arith (ZP)
attribute [local instance] Ring.intCast
variable {G In HX HY Pt A C : Type} [Mod Int G] {L : Nat} [NeZero L]
/-- The points P with L P = 0: on a curve with 8 L points and L an odd prime, the subgroup of order L. -/
def Tors (G : Type) [Mod Int G] (L : Nat) : Type := {P : G // smul (L : Int) P = 0}
theorem smul_swap (a b : Int) (P : G) : smul a (smul b P) = smul b (smul a P) := by
  rw [← Mod.mul_smul, ← Mod.mul_smul, Int.mul_comm]
/-- These points are a module over the integers modulo L. -/
instance torsMod : Mod (ZP L) (Tors G L) where
  add P Q := ⟨P.1 + Q.1, by rw [Mod.smul_add, P.2, Q.2, Mod.zero_add (K := Int)]⟩
  zero := ⟨0, Lss.smul_zero (K := Int) _⟩
  smul r P := ⟨smul ((show Fin L from r).val : Int) P.1, by rw [smul_swap, P.2, Lss.smul_zero]⟩
  add_comm P Q := Subtype.ext (Mod.add_comm (K := Int) P.1 Q.1)
  add_assoc P Q R := Subtype.ext (Mod.add_assoc (K := Int) P.1 Q.1 R.1)
  zero_add P := Subtype.ext (Mod.zero_add (K := Int) P.1)
  smul_add r P Q := Subtype.ext (Mod.smul_add _ P.1 Q.1)
  add_smul r s P := Subtype.ext (by
    show smul ((((show Fin L from r) + (show Fin L from s)).val : Nat) : Int) P.1 = smul _ P.1 + smul _ P.1
    rw [Fin.val_add, Int.natCast_emod, smul_mod P.2, Int.natCast_add, Mod.add_smul])
  mul_smul r s P := Subtype.ext (by
    show smul ((((show Fin L from r) * (show Fin L from s)).val : Nat) : Int) P.1 = smul _ (smul _ P.1)
    rw [Fin.val_mul, Int.natCast_emod, smul_mod P.2, Int.natCast_mul, Mod.mul_smul])
  one_smul P := Subtype.ext (by
    show smul (((1 % L : Nat)) : Int) P.1 = P.1
    rw [Int.natCast_emod, smul_mod P.2]; exact Mod.one_smul (K := Int) P.1)
  zero_smul P := Subtype.ext (Mod.zero_smul (K := Int) P.1)

variable (g : G) (hg : smul (L : Int) g = 0) (gen : Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int)
/-- The parties' view of EdDSA: scalars and challenges modulo L, and points in the subgroup. -/
def eddsaSub : Sigma (ZP L) (ZP L) (Tors G L) In HX HY :=
  ⟨fun x => smul x (⟨g, hg⟩ : Tors G L), Ev.smul_lin _, gen, List.finRange L, fun y R => enc y.1 R.1, fun h => (chal h : Fin L)⟩
/-- The signer of `eddsa`, with the public key as a point of the subgroup. -/
def eddsaAlg (Pt : Type) : Alg (ZP L) (Pub Pt (Tors G L)) In (G × Fin L) HX HY :=
  ⟨gen, (eddsaSub g hg gen enc chal).alg.pub, (@Sigma.alg Int (Fin L) G In HX HY Pt _ (intMod _) _ (eddsa g hg gen enc chal)).eval⟩
/-- The verifier on commitments R in the whole group, with the factor κ on both sides: κ = 8 is the equation with cofactor of
Ed25519, κ = 1 the equation without. -/
noncomputable def eddsaVf (κ : Int) : Pub Pt (Tors G L) → In → G × Fin L → Prog HX HY Bool
  | .key y, m, s => .ask (enc y.1 s.1 m) fun h => .ret (decide (smul κ (smul (s.2.val : Int) g) = smul κ (s.1 + smul (chal h) y.1)))
  | _, _, _ => .ret false
theorem eddsaVf_one (y : Tors G L) (m : In) (s : G × Fin L) : eddsaVf (Pt := Pt) g enc chal 1 (.key y) m s =
    @Sigma.vf Int (Fin L) G In HX HY Pt _ (intMod _) _ (eddsa g hg gen enc chal) (.key y.1) m s := by
  simp only [eddsaVf, Mod.one_smul]; rfl
/-- The signer's output passes the verifier, for each factor. -/
theorem eddsa_passes (κ : Int) {uY : List HY} (hY : uY ≠ []) (x : ZP L) (m : In) (τ) :
    (eddsaAlg g hg gen enc chal Pt).pass (eddsaVf g enc chal κ) uY x m τ = 1 := by
  letI := intMod (Fin L)
  simp only [Alg.pass, Pr, eddsaAlg, Sigma.alg, Prog.bind, eddsaVf, E_ask, E_ret, E_coin]
  refine (E_congr _ fun k => ?_).trans (mass_unif (List.ne_nil_of_mem (List.mem_finRange (0 : Fin L))))
  let S := eddsa (In := In) g hg gen enc chal
  refine (Ev.E_again τ _ fun h r => ind (decide (smul κ (S.φ (k + smul (chal h) (show Fin L from x))) =
    smul κ (S.φ k + smul (chal r.1) (S.φ x))))).trans ?_
  exact (E_congr _ fun r => by rw [S.lin]; simp).trans (Std.lazy_mass hY τ _)
/-- A signature with R in the subgroup, read as a pair of opened values. -/
noncomputable def toSub (s : G × Fin L) : Tors G L × ZP L := (if h : smul (L : Int) s.1 = 0 then ⟨s.1, h⟩ else 0, s.2)
/-- **EdDSA on layers over the field of scalars.** The parties open points of the subgroup only. Whatever realizes the signing
oracle there is as unforgeable as EdDSA, with either equation and with R anywhere in the group. -/
theorem eddsa_wide (κ : Int) {δ : Rat} (P : Pol Pt) (once : Bool) {uY : List HY} {R : Res (SH Pt In HX) (SB (Pub Pt (Tors G L)) HY) A C} {σ}
    (h : Realizes δ R σ ((eddsaSub g hg gen enc chal).alg.res P once uY)) (T) :
    forge P once (eddsaVf g enc chal κ) R T ≤ cma (eddsaAlg g hg gen enc chal Pt) (eddsaVf g enc chal κ) uY
      (Ev.toCma ((σ.comp (narrow Pt _ In HX HY toSub)).absorb T)) + δ :=
  Ev.realizes_cma_wide P once _ (eddsaAlg g hg gen enc chal Pt).eval toSub (fun x m τ Φ => by
    simp only [eddsaAlg, Sigma.alg, E_coin, E_ask, E_ret]
    refine E_congr _ fun k => E_congr _ fun r => congrArg (fun y => Φ (y, r.2)) (Prod.ext ?_ rfl)
    exact (dif_pos ((eddsaSub g hg gen enc chal).φ k).2).symm) _ h T
omit [NeZero L] in
include hg in
/-- Without cofactor, an accepted R lies in the subgroup. -/
theorem eddsa_inside {y : Tors G L} {R : G} {z c : Int} (e : smul z g = R + smul c y.1) : smul (L : Int) R = 0 := by
  have := congrArg (smul (L : Int)) e
  rw [smul_swap, hg, Lss.smul_zero, Mod.smul_add, smul_swap _ c, y.2, Lss.smul_zero, Lss.madd_zero (K := Int)] at this
  exact this.symm
/-- **Without cofactor, every bound on forgery in the subgroup is a bound for EdDSA**, against any system. -/
theorem eddsa_sub (P : Pol Pt) (once : Bool) (R : Res (SH Pt In HX) (SB (Pub Pt (Tors G L)) HY) A C) (T) :
    forge P once (eddsaVf g enc chal 1) R T ≤
      forge P once (eddsaSub g hg gen enc chal).vf R (T.map fun x => (x.1, x.2.1, toSub x.2.2)) := by
  unfold forge Pr game
  rw [E_out, E_out]
  refine E_mono _ fun s => ?_
  have vm : ∀ {α β : Type} (f : α → β) (T : Prog _ _ α) Φ, (((T.map f).via note []).run R.sys.step s).E Φ =
      ((T.via note []).run R.sys.step s).E fun r => Φ ((f r.1.1, r.1.2), r.2) := fun f T Φ =>
    (E_run_via note _ _ [] s fun r => Φ ((r.1, r.2.1), r.2.2)).trans ((E_run_map _ _ _ _ _).trans
      (E_run_via note _ T [] s fun r => Φ ((f r.1, r.2.1), r.2.2)).symm)
  rw [E_run_bind, E_run_bind, vm]
  refine E_mono _ fun r => ?_
  rw [E_ask, E_ask]
  refine E_mono _ fun a => ?_
  have nn : ∀ (d : Dist (Bool × R.sys.σ)), 0 ≤ d.E fun r => ind (id r.1) := fun d => E_nonneg _ fun _ => ind_nonneg _
  split
  · next k _ =>
    split
    · exact Rat.le_refl
    · cases k with
      | slot => exact Rat.le_refl
      | key y =>
        by_cases h : smul (L : Int) r.1.1.2.2.1 = 0
        · have c : ∀ u : HY, smul (chal u) y.1 = (smul (K := ZP L) (chal u : Fin L) y).1 := fun u => by
            show _ = smul (((chal u : Fin L).val : Nat) : Int) y.1
            rw [val_cast, smul_mod y.2]
          have e : toSub r.1.1.2.2 = (⟨_, h⟩, r.1.1.2.2.2) := Prod.ext (dif_pos h) rfl
          simp only [e, eddsaVf, Sigma.vf, eddsaSub, Mod.one_smul, c]
          refine le_of_eq' (congrArg (fun p => ((viaHash (Prog.ask _ p)).run _ _).E _) (funext fun u => congrArg Prog.ret ?_))
          exact decide_eq_decide.2 ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
        · refine Rat.le_trans (le_of_eq' ?_) (nn _)
          simp only [eddsaVf, Mod.one_smul, viaHash, E_ask]
          refine (E_congr _ fun b => ?_).trans (E_zero _)
          split
          · rw [E_ret, decide_eq_false fun e => h (eddsa_inside g hg e)]; rfl
          · exact (E_coin _ _ _ _ _).trans (E_zero_dist _)
  · exact Rat.le_refl
end Sig
end Frm
