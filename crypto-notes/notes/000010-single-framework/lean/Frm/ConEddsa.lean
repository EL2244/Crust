import Frm.ConCom
import Frm.SigVer
import Frm.SigCurve
namespace Frm.Con
open Skel Skel.Dist Skel.Prog Comp Lean.Grind Frm.Sig Frm.Lss Arith
open Frm.Mod (smul)
attribute [local instance] Ring.intCast
variable {G In HX HY Pt : Type} [Mod Int G] {L : Nat} [FermatPrime L]

/-- The integer in [0, L) that stands for a residue. -/
def up (a : Zp L) : Int := ((a : Fin L).val : Nat)
theorem cast_up (a : Zp L) : ((up a : Int) : Zp L) = a := Fin.ext (by
  have := val_cast (L := L) (up a)
  have h := (a : Fin L).isLt
  rw [up, Int.emod_eq_of_lt (by omega) (by omega)] at this
  exact Int.ofNat_inj.1 this)
theorem cast_ksum (W : List Pt) (f : Pt → Int) : ((ksum W f : Int) : Zp L) = ksum W fun i => (f i : Zp L) := by
  induction W with
  | nil => exact Ring.intCast_zero
  | cons i W ih => exact (Ring.intCast_add (f i) (ksum W f)).trans (congrArg (_ + ·) ih)
theorem up_unit {pt : Pt → Zp L} (hp : Points pt) (c : Pt) (x : Zp L) : ((1 + up (-(pt c)⁻¹) * up (pt c) : Int) : Zp L) * x = 0 := by
  rw [Ring.intCast_add, Ring.intCast_mul, cast_up, cast_up, hp.unit c, Ring.intCast_one]; grind
theorem up_weights {pt w : Pt → Zp L} {d : Nat} {W : List Pt} (h : Weights pt d W w) :
    @WeightsOn Int Pt _ (Fin L) (intMod _) (fun i => up (pt i)) d W fun i => up (w i) := by
  refine ⟨fun x : Zp L => ?_, fun j hj (x : Zp L) => ?_⟩
  · show ((ksum W fun i => up (w i) : Int) : Zp L) * x = x
    simp only [cast_ksum, cast_up, h.1, Semiring.one_mul]
  · show ((ksum W fun i => up (w i) * up (pt i) ^ (j + 1) : Int) : Zp L) * x = 0
    simp only [cast_ksum, Ring.intCast_mul, Ring.intCast_pow, cast_up, h.2 j hj, Semiring.zero_mul]
theorem eddsa_fit {g : G} (hg : smul (L : Int) g = 0) (g0 : g ≠ 0) (gen) {enc : G → G → In → HX} (chal : HY → Int)
    (he : ∀ y r r' m m', enc y r m = enc y r' m' → r = r' ∧ m = m') :
    @Sigma.Fit Int (Fin L) G In HX HY _ (intMod _) _ (eddsa g hg gen enc chal) (1 / (L : Nat)) := by
  letI := intMod (Fin L)
  let S := eddsa (In := In) g hg gen enc chal
  have inj : ∀ a b : Zp L, S.φ a = S.φ b → a = b := fun a b e => Classical.byContradiction fun c => g0 <| by
    have u := Field.mul_inv_cancel (show a - b ≠ 0 by grind)
    have z : S.φ (a - b : Zp L) = 0 := by
      have := S.lin a b (-1)
      rw [e, Lss.add_neg] at this
      refine (congrArg S.φ ?_).trans this
      show a - b = a + ((-1 : Int) : Zp L) * b
      rw [Ring.intCast_neg, Ring.intCast_one]; grind
    have := S.lin 0 (a - b : Zp L) (up (a - b)⁻¹)
    rw [z, Sig.phi_zero, Lss.smul_zero, Mod.zero_add (K := Int) (0 : G)] at this
    have one : S.φ (1 : Zp L) = g := by
      show smul (((1 % L : Nat) : Nat) : Int) g = g
      rw [Nat.mod_eq_of_lt (by have := FermatPrime.three_le (p := L); omega)]; exact Mod.one_smul g
    refine one.symm.trans ((congrArg S.φ ?_).trans this)
    show (1 : Zp L) = 0 + ((up (a - b)⁻¹ : Int) : Zp L) * (a - b)
    rw [cast_up]; grind
  refine ⟨List.ne_nil_of_mem (List.mem_finRange 0), shift_univ (K := Zp L), fun r => ?_, he⟩
  have := point_le (K := Zp L) (fun d => S.φ d = r) fun a b ha hb => inj a b (ha.trans hb.symm)
  rwa [show card (Zp L) = L from List.length_finRange] at this

variable {pt : Pt → Zp L} (hp : Points pt) {gen : Dist (Fin L)} (chal : HY → Int) {g : G} (hg : smul (L : Int) g = 0) (g0 : g ≠ 0)
  {enc : G → G → In → HX} (he : ∀ y r r' m m', enc y r m = enc y r' m' → r = r' ∧ m = m') {cor : Pt → Bool} {C : List Pt}
  (hC : ∀ i, cor i = true → i ∈ C)
/-- Shamir's coefficients modulo L, read as integers. -/
noncomputable def upShr (pt : Pt → Zp L) (C : List Pt) : Shr Pt Int :=
  ⟨fun i => ell (fun c => up (-(pt c)⁻¹)) C (up (pt i)), fun W i => up (lagrange pt W i)⟩
include hp hg g0 he hC
/-- **EdDSA on Shamir shares modulo L meets the premises** of the theorems on commit and reveal and on binding factors. -/
theorem eddsa_shares : letI := intMod (Fin L)
    let S := eddsa g hg gen enc chal
    let pt' := fun i => up (pt i)
    S.Fit (1 / (L : Nat)) ∧ (upShr pt C).Ok (Fin L) (tOf cor (C.length + 1)) ∧
      Splits cor (shamirDeal S pt' C.length) (linSplit S.gen S.φ (upShr pt C).μ) (shamirKnown S pt' C.length) (fun a j => a j) ∧
      (∀ c, ∀ x : Fin L, smul (1 + up (-(pt c)⁻¹) * pt' c) x = 0) ∧
      ∀ W, (tOf cor (C.length + 1)).ok W → WeightsOn (Fin L) pt' C.length W ((upShr pt C).lam W) :=
  letI := intMod (Fin L)
  have f := eddsa_fit hg g0 gen chal he
  ⟨f, ok_of_weights (tOf cor _) _ _ C hC (fun c _ => up_unit hp c) _ fun W o => ⟨o.1, up_weights (hp.weights cor _ W o).2⟩,
    shamir_splits cor _ _ f.shift _ _ C hC fun c _ => up_unit hp c, up_unit hp, fun W o => up_weights (hp.weights cor _ W o).2⟩
/-- **EdDSA in four rounds or three, T of N**, with images in the whole group G. -/
theorem rounds_eddsa (early : Bool) {uY : List HY} (hm : gen.mass = 1) (hY : uY ≠ []) {qH qS : Nat} (T)
    (h1 : Budget nHash T qH) (h2 : Budget nOpen T qS) :
    letI := intMod (Fin L)
    let S := eddsa g hg gen enc chal
    let P := tOf cor (C.length + 1)
    let pt' := fun i => up (pt i)
    let Z := upShr pt C
    forge P true S.vf (rounds S early Z.lam P id uY (dealer (withImages S (shamirDeal S pt' C.length)) cor)) T ≤
      ko S uY (toKoO S uY ((simCr S P Z).absorb ((simNetD S early P Z (shamirKnown S pt' C.length) id 0).absorb T))) +
        ((qS * (qH + qS) : Nat) : Rat) * (1 / (L : Nat)) :=
  letI := intMod (Fin L)
  have h := eddsa_shares hp chal hg g0 he hC (gen := gen)
  rounds_ko _ early (tOf cor (C.length + 1)) _ uY h.1 hY hm h.2.1 h.2.2.1 T h1 h2
/-- **A session of T or more parties gives an EdDSA signature.** -/
theorem eddsa_runs (early : Bool) {uY : List HY} (hm : gen.mass = 1) (hY : uY ≠ []) (s) (ho : (tOf cor (C.length + 1)).ok s.2.1) :
    letI := intMod (Fin L)
    let S := eddsa g hg gen enc chal
    let P := tOf cor (C.length + 1)
    let R := dealer (withImages S (shamirDeal S (fun i => up (pt i)) C.length)) cor
    ((run1 S (upShr pt C).lam P s).out (rounds S early (upShr pt C).lam P id uY R).sys).Pr id = 1 := by
  letI := intMod (Fin L)
  have h := eddsa_shares hp chal hg g0 he hC (gen := gen)
  have hX := List.ne_nil_of_mem (List.mem_finRange (0 : Fin L))
  refine rounds_runs _ early _ (tOf cor (C.length + 1)) s _ uY hX hY ho ho.1 ((Unif.map_mass _ _).trans (mass_bind_supp hm fun _ _ =>
    (Unif.map_mass _ _).trans (@prodF_mass _ _ (fun _ _ => Classical.propDecidable _) _ _ (fun _ => mass_unif hX) _))) fun k hk => ?_
  obtain ⟨z, hz, rfl⟩ := supp_map hk
  obtain ⟨x, -, hz⟩ := supp_bind hz
  obtain ⟨c, -, rfl⟩ := supp_map hz
  have w := h.2.2.2.2 _ ho
  refine congrArg (eddsa g hg gen enc chal).φ ?_
  simp only [Mod.smul_add, Mod.one_smul, row, smul_msum, ← Mod.mul_smul]
  rw [msum_add, msum_swap, msum_congr (g := fun _ => 0) fun n hn => by rw [← ksum_smul]; exact w.2 n (List.mem_range.1 hn) _, msum_zero,
    ← ksum_smul, Mod.zero_add (K := Int)]
  exact w.1 x
omit hp hg g0 he hC

/-- **The premises are met at the order of Ed25519**: in a group of order 8 L that has elements outside the subgroup of g, and at
the points 1, …, 5, of which only the first is invertible in ℤ. -/
theorem eddsa_met : let L := Standards.Rfc8032.Ed25519.L
    letI := intMod (Fin (8 * L))
    smul (L : Int) (8 : Fin (8 * L)) = 0 ∧ (8 : Fin (8 * L)) ≠ 0 ∧ smul (L : Int) (1 : Fin (8 * L)) ≠ 0 ∧
      Points (fun i : Fin 5 => Vec.res L (i.val + 1)) ∧ ∀ i : Fin 5, up (Vec.res L (i.val + 1)) = i.val + 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
/-- **The equation of the weights has to be read on the scalars modulo L**: with two of five parties, the weight of the first in
{1, 2} is 2, so with the second corrupt no integer coefficient of the key makes the product 1. -/
theorem eddsa_not_int (μ : Int) :
    up (lagrange (fun i : Fin 5 => Vec.res Standards.Rfc8032.Ed25519.L (i.val + 1)) [0, 1] 0) * μ ≠ 1 := by
  have w := weights_lagrange (pt := fun i : Fin 5 => Vec.res Standards.Rfc8032.Ed25519.L (i.val + 1)) (W := [0, 1]) (d := 1)
    (nodup_map_of_injOn _ (by decide) fun a _ b _ e => eddsa_met.2.2.2.1.inj a b e) (by decide)
  have a := w.1
  have b := w.2 0 (by decide)
  simp only [ksum, List.foldr] at a b
  have e1 : Vec.res Standards.Rfc8032.Ed25519.L ((0 : Fin 5).val + 1) = 1 := by decide +kernel
  have e2 : Vec.res Standards.Rfc8032.Ed25519.L ((1 : Fin 5).val + 1) = 2 := by decide +kernel
  rw [e1, e2] at b
  have x : lagrange (fun i : Fin 5 => Vec.res Standards.Rfc8032.Ed25519.L (i.val + 1)) [0, 1] 0 = 2 := by grind
  rw [x, show up (2 : Zp Standards.Rfc8032.Ed25519.L) = 2 by decide +kernel]
  omega

end Frm.Con
