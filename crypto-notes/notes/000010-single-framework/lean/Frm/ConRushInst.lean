import Frm.ConRush
import Frm.ConFinal
import Frm.SigInst
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)

section field
variable {K X Y In HX HY Pt : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (lam : List Pt → Pt → K) (P : Pol Pt) (uY : List HY) (A : Ros Pt In K Y)
/-- Over a field, on Shamir shares of degree 1, the forgery succeeds except with the largest probability p of one challenge. -/
theorem rush_shamir {p : Rat} (hX : S.uX ≠ []) (hY : uY ≠ []) (hg : S.gen.mass = 1) (hA : A.Ok P) (hi : A.inv = (·⁻¹))
    (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (he : ∀ y r r' m, S.enc y r m = S.enc y r' m → r = r')
    (hp : ∀ c, (unif uY).Pr (fun y => decide (S.chal y = c)) ≤ p) (pt : Pt → K) (hW : Weights pt 1 [A.h, A.c] (lam [A.h, A.c])) :
    1 - p ≤ forge P true (fun y => S.vf (Pt := Pt) (.key y))
      (real (oneNonce S lam) P (linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range 1) fun _ => 1) uY) (A.adv S lam) := by
  refine Rat.le_trans ?_ (rush_forges S lam P _ uY A hX hA hP he
    (mass_bind_supp hg fun _ _ => (Unif.map_mass _ _).trans (@prodF_mass _ _ (fun _ _ => propDecidable _) _ _ (fun _ => mass_unif hX) _)) fun k hk => ?_)
  · refine Rat.le_trans (le_of_eq' (by rw [E_const, mass_unif hY, Rat.one_mul])) (E_mono (unif uY) (f := fun _ => 1 - p) fun y₀ => ?_)
    have h := hp (S.chal y₀)
    have e : (unif uY).Pr (fun y₁ => decide (A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1)) =
        (unif uY).mass - (unif uY).Pr fun y => decide (S.chal y = S.chal y₀) := by
      unfold Pr mass; rw [← E_sub]
      refine E_congr _ fun y => ?_
      dsimp only
      by_cases c : S.chal y = S.chal y₀
      · rw [decide_eq_true c, _root_.decide_eq_false (p := _ * _ = _) (by rw [hi, c]; grind)]; decide +kernel
      · rw [decide_eq_false c, _root_.decide_eq_true (p := _ * _ = _) (by rw [hi]; grind)]; decide +kernel
    rw [e, mass_unif hY]; grind
  · obtain ⟨x, -, hk⟩ := supp_bind hk
    obtain ⟨c, -, rfl⟩ := supp_map hk
    have h1 := hW.1
    have h2 := hW.2 0 (by decide)
    simp only [ksum, List.foldr_cons, List.foldr_nil] at h1 h2
    refine congrArg S.φ ?_
    show x = smul _ (smul (pt A.h ^ 1) (c 0) + 0 + smul 1 x) + smul _ (smul (pt A.c ^ 1) (c 0) + 0 + smul 1 x)
    rw [madd_zero (K := K), madd_zero (K := K), Mod.one_smul, Mod.smul_add, Mod.smul_add, Lss.add4 (K := K), ← Mod.mul_smul,
      ← Mod.mul_smul, ← Mod.add_smul, ← Mod.add_smul, show _ * pt A.h ^ 1 + _ * pt A.c ^ 1 = 0 by grind,
      show lam _ A.h + lam _ A.c = 1 by grind, Mod.zero_smul, Mod.one_smul, Mod.zero_add (K := K)]
end field

attribute [local instance] Semiring.natCast
theorem bits {K : Type} [CommRing K] (v n : Nat) :
    ksum (List.range n) (fun a => if v.testBit a then (2 : K) ^ a else 0) = ((v % 2 ^ n : Nat) : K) := by
  induction n with
  | zero => simp only [List.range_zero, ksum, List.foldr_nil, Nat.pow_zero, Nat.mod_one]; grind
  | succ n ih =>
    rw [List.range_succ, ksum_app, ih, Nat.mod_pow_succ]
    simp only [ksum, List.foldr_cons, List.foldr_nil, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ n) with h | h <;> simp only [h] <;> simp <;> grind
/-- Modulo p, n sessions with p ≤ 2^n suffice: the weights are the powers of 2 and the digits are the bits. -/
theorem binary_digits {p n : Nat} [Arith.FermatPrime p] (h : p ≤ 2 ^ n) (e : Arith.Zp p) :
    ksum (List.range n) (fun a => if (show Fin p from e).val.testBit a then (2 : Arith.Zp p) ^ a else 0) = e := by
  have l := (show Fin p from e).isLt
  rw [bits, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le l h)]
  exact Fin.ext (Nat.mod_eq_of_lt l)

/-- The attack modulo p with n sessions. -/
def Ros.binary {Pt In Y : Type} (p n : Nat) [Arith.FermatPrime p] (h c : Pt) (m m' : In) (t : Bool → Y) : Ros Pt In (Arith.Zp p) Y :=
  ⟨h, c, m, m', t, List.range n, (2 ^ ·), fun e a => (show Fin p from e).val.testBit a, (·⁻¹)⟩
/-- **Schnorr signatures in a group of prime order p**, two of three parties, one corrupt, uniform challenges: without
commitments, n sessions on m with p ≤ 2^n give a forgery on m' with probability at least 1 − 1/p. -/
theorem rush_schnorr {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y In : Type} [Mod (Arith.Zp p) Y] (g : Y) (hg : g ≠ 0)
    {m m' : In} (hm : m' ≠ m) (pt : Fin 3 → Arith.Zp p) (lam : List (Fin 3) → Fin 3 → Arith.Zp p) (hW : Weights pt 1 [0, 2] (lam [0, 2])) :
    let u := Arith.univ (Arith.Zp p)
    let S : Sigma _ _ Y In (Y × Y × In) _ := schnorr (unif u) u id g fun y r m => (y, r, m)
    let P : Pol (Fin 3) := ⟨(· = 2), fun W => W.Nodup ∧ 2 ≤ W.length⟩
    1 - 1 / (Arith.card (Arith.Zp p) : Nat) ≤ forge P true (fun y => S.vf (Pt := Fin 3) (.key y))
      (real (oneNonce S lam) P (linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range 1) fun _ => 1) u)
      ((Ros.binary p n 0 2 m m' fun b => if b then g else 0).adv S lam) := by
  intro u S P
  have hu : u ≠ [] := fun e => by have : (0 : Arith.Zp p) ∈ u := Arith.mem_univ _; rw [e] at this; cases this
  refine rush_shamir S lam P u _ hu hu (mass_unif hu) ⟨rfl, rfl, (by decide : [(0 : Fin 3), 2].Nodup ∧ 2 ≤ [(0 : Fin 3), 2].length), hm, hg.symm, List.nodup_range, binary_digits hn⟩
    rfl (fun W o => ?_) (fun _ _ _ _ h => by cases h; rfl) (fun c => le_of_eq' ?_) pt hW
  · match W, o with
    | a :: b :: _, o =>
      have : a ≠ b := fun e => (List.nodup_cons.1 o.1).1 (e ▸ List.mem_cons_self)
      by_cases e : a = 2
      · exact ⟨b, by simp, decide_eq_false fun e' => this (e.trans e'.symm)⟩
      · exact ⟨a, by simp, decide_eq_false e⟩
    | [], o => exact absurd o.2 (by decide)
    | [_], o => exact absurd o.2 (by simp)
  · exact (E_congr _ fun y => congrArg ind (decide_eq_decide.2 Iff.rfl)).trans (Comp.Mac.unif_point c)

end Frm.Con
