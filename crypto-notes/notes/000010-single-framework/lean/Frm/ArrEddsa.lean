import Frm.ArrDealt
import Frm.DlVs
import Frm.SigCurve
import Frm.SigWide
namespace Frm.Arr
open Skel Comp Lean.Grind Frm.Sig
open Frm.Mod (smul)
open Arith (ZP)
variable {G In HX HY : Type} [Mod Int G] {L : Nat} [NeZero L]

/-- **EdDSA on the ordinary dealer**: Shamir shares over the field of scalars, with or without MACs. Forgery, with R anywhere in
the group, is at most EUF-CMA success against EdDSA, plus q L^-λ for MAC openings. -/
theorem eddsa_field [Arith.PrimeMod L] (g : G) (hg : smul (L : Int) g = 0) (gen : Dist (Fin L)) (enc : G → G → In → HX)
    (chal : HY → Int) (κ : Int) {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (hd : a.cls.depthOne = false)
    (w : World a) (n : Nat) {pt : Fin a.N → ZP L} (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j)
    {uO : List (Tors G L × ZP L)} (hO : Lists uO) {uY : List HY} (hU : uY ≠ []) (T) :
    let S := eddsaSub g hg gen enc chal
    let u : List (ZP L) := List.finRange L
    let E : Env a (ZP L) (ZP L) (Tors G L × ZP L) :=
      fieldEnv a pt h0 h1 (uK := u) (List.nodup_finRange L) hO.1 hO.2 (.pure (fun _ => none, none))
    let p := Dl.onDealer w E _ (Dl.stdBorn S.gen (S.alg (Pt := Fin a.N)).pub (fun _ => Dist.unif S.uX) mkSlot n) (Sig.late S) uY u
      (fun e => (hf e).elim) fun e => (hf e).elim
    forge (target a w) true (eddsaVf g enc chal κ) p.R T ≤
      cma (eddsaAlg g hg gen enc chal (Fin a.N)) (eddsaVf g enc chal κ) uY (Ev.toCma
        (((p.σ.comp (Std.simStd (Sig.late S) (target a w) mkSlot some n (simLate (K := ZP L)))).comp
          (narrow _ _ In HX HY toSub)).absorb T)) +
      match a.eng with | .macs lam q => q * ((L : Rat)⁻¹) ^ lam | _ => 0 := by
  intro S u E p
  have := eddsa_wide g hg gen enc chal κ _ _ ((sigma_pick hv ho hf w n S E hd hU).2 (Dl.stdBorn ..) u (List.nodup_finRange L)
    List.mem_finRange fun lam _ _ => Mac.indep_unif List.mem_finRange (List.ne_nil_of_mem (List.mem_finRange (0 : Fin L))) lam) T
  rw [Rat.add_zero] at this
  refine Rat.le_trans this (le_of_eq' (congrArg _ ?_))
  unfold err; cases a.eng <;> first | rfl | (show _ * ((u.length : Rat)⁻¹) ^ _ = _; rw [show u.length = L from List.length_finRange])

open Frm.Mac.Vs in
/-- **EdDSA in two rounds over verified sums**, on the ordinary dealer: the same bound. -/
theorem eddsa_two [Arith.PrimeMod L] (g : G) (hg : smul (L : Int) g = 0) (gen : Dist (Fin L)) (enc : G → G → In → HX)
    (chal : HY → Int) (κ : Int) {Pt : Type} {lam : Nat} (P : Pol Pt) (m n : Nat) {uY : List HY} {f : Nat} {pt inv : Pt → ZP L}
    {Q : List Pt → Prop} (U : Mac.Vs.Lists Pt (ZP L) (ZP L) (Tors G L × ZP L) lam (m + 1)) (hY : uY ≠ []) {bad : List Pt}
    (h : Dl.Few f pt inv bad P.cor) (hQ : ∀ W, Q W → Dl.Big (f + 1) W) (T) :
    let S := eddsaSub g hg gen enc chal
    forge P true (eddsaVf g enc chal κ) (twoOrdinary S P m n uY f pt inv Q U) T ≤
      cma (eddsaAlg g hg gen enc chal Pt) (eddsaVf g enc chal κ) uY
        (Ev.toCma (((twoSimO S P m n f pt inv Q U bad).comp (narrow _ _ In HX HY toSub)).absorb T)) +
      n * ((U.fld.length : Rat)⁻¹) ^ lam := by
  intro S
  have := eddsa_wide g hg gen enc chal κ P true ((Ad.W.noEcho_engine (Sig.late S) P (capBox (ZP L) P.cor Q (m + 1)) rfl
    (fun _ _ h => h.1.reads) uY (vsum_ordinary (capBox (ZP L) P.cor Q (m + 1)) h hQ (fun _ _ h => h.1) (fun _ _ h => h.2) n U (Dl.stdBorn ..))).trans
    (late_realizes S P m hY)) T
  rwa [Rat.add_zero] at this

/-- With the integers as scalars and the whole group as the place of R, the premise of MAC openings fails. -/
theorem eddsa_not_free (h : 1 < L) : ¬ @Mac.Free Int (G × Fin L) _ (@prodMod Int G (Fin L) _ _ (intMod _)) := fun f => by
  letI : Mod Int (Fin L) := intMod _
  refine (f L (0, 1) (Prod.ext (Lss.smul_zero (K := Int) _) (Fin.ext ?_))).elim (by omega) fun e => ?_
  · have := val_cast (L := L) L
    show ((Ring.intCast.intCast (L : Int) : Fin L) * 1).val = 0
    rw [Semiring.mul_one]; rw [Int.emod_self] at this; exact Int.natCast_eq_zero.1 this
  · have : (1 % L : Nat) = 0 := congrArg (fun x : G × Fin L => x.2.val) e
    rw [Nat.mod_eq_of_lt h] at this; omega

omit [NeZero L] in
open Classical in
theorem tors_lists {u : List G} (h : ∀ x, x ∈ u) : ∃ l : List (Tors G L × ZP L), Lists l :=
  lists_prod (u := u.filterMap fun x => if c : smul (L : Int) x = 0 then some (⟨x, c⟩ : Tors G L) else none)
    (fun x => List.mem_filterMap.2 ⟨x.1, h _, dif_pos x.2⟩) List.mem_finRange
open Standards.Rfc8032 in
/-- **The premises are met at the order of Ed25519**, in a cyclic group of order 8 L, where 8 lies in the subgroup and 1 does not,
with distinct nonzero points for any number of parties below L. -/
theorem eddsa_setting : letI := intMod (Fin (8 * Ed25519.L))
    Arith.PrimeMod Ed25519.L ∧ smul (Ed25519.L : Int) (8 : Fin (8 * Ed25519.L)) = 0 ∧ (8 : Fin (8 * Ed25519.L)) ≠ 0 ∧
      smul (Ed25519.L : Int) (1 : Fin (8 * Ed25519.L)) ≠ 0 ∧
      (∃ l : List (Tors (Fin (8 * Ed25519.L)) Ed25519.L × ZP Ed25519.L), Lists l) ∧
      ∀ N, N < Ed25519.L → ∃ pt : Fin N → ZP Ed25519.L, (∀ i, pt i ≠ 0) ∧ ∀ i j, i ≠ j → pt i ≠ pt j :=
  letI := intMod (Fin (8 * Ed25519.L))
  ⟨inferInstance, by decide +kernel, by decide +kernel, by decide +kernel, tors_lists List.mem_finRange, fun N h =>
    points (K := ZP Ed25519.L) (uK := List.finRange Ed25519.L) ⟨List.nodup_finRange _, List.mem_finRange⟩ (Nat.lt_of_lt_of_eq h List.length_finRange.symm)⟩

end Frm.Arr
