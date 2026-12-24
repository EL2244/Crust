import Frm.ConBind
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)

section field
variable {K X Y In HX HY Pt : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (b : Y → List Pt → In → HX)
  (lam : List Pt → Pt → K) (P : Pol Pt) (uY : List HY) (A : Ros Pt In K Y)
/-- Over a field, on Shamir shares of degree 1, the forgery succeeds except with the largest probability p of one challenge. -/
theorem unbound_shamir {p : Rat} (hX : S.uX ≠ []) (hY : uY ≠ []) (hg : S.gen.mass = 1) (hA : A.Ok P) (hi : A.inv = (·⁻¹))
    (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (he : ∀ y r r' m, S.enc y r m = S.enc y r' m → r = r')
    (hp : ∀ c, (unif uY).Pr (fun y => decide (S.chal y = c)) ≤ p) (pt : Pt → K) (hW : Weights pt 1 [A.h, A.c] (lam [A.h, A.c])) :
    1 - p ≤ forge P true (fun y => S.vf (Pt := Pt) (.key y))
      (real (unbound S b lam) P (linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range 1) fun _ => 1) uY) (Unb.adv S b lam A) := by
  refine Rat.le_trans ?_ (unbound_forges S b lam P _ uY A hX hA hP he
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

/-- **Schnorr signatures in a group of prime order p**, two of three parties, one corrupt, uniform challenges: if the factor
does not read the images, n sessions on m with p ≤ 2^n give a forgery on m' with probability at least 1 − 1/p. -/
theorem unbound_schnorr {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y In : Type} [Mod (Arith.Zp p) Y] (g : Y) (hg : g ≠ 0)
    (b : Y → List (Fin 3) → In → Y × Y × In) {m m' : In} (hm : m' ≠ m) (pt : Fin 3 → Arith.Zp p) (lam : List (Fin 3) → Fin 3 → Arith.Zp p) (hW : Weights pt 1 [0, 2] (lam [0, 2])) :
    let u := Arith.univ (Arith.Zp p)
    let S : Sigma _ _ Y In (Y × Y × In) _ := schnorr (unif u) u id g fun y r m => (y, r, m)
    let P : Pol (Fin 3) := ⟨(· = 2), fun W => W.Nodup ∧ 2 ≤ W.length⟩
    1 - 1 / (Arith.card (Arith.Zp p) : Nat) ≤ forge P true (fun y => S.vf (Pt := Fin 3) (.key y))
      (real (unbound S b lam) P (linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range 1) fun _ => 1) u)
      (Unb.adv S b lam (Ros.binary p n 0 2 m m' fun b => if b then g else 0)) := by
  intro u S P
  have hu : u ≠ [] := fun e => by have : (0 : Arith.Zp p) ∈ u := Arith.mem_univ _; rw [e] at this; cases this
  refine unbound_shamir S b lam P u _ hu hu (mass_unif hu) ⟨rfl, rfl, (by decide : [(0 : Fin 3), 2].Nodup ∧ 2 ≤ [(0 : Fin 3), 2].length), hm, hg.symm, List.nodup_range, binary_digits hn⟩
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
