import Frm.MacSumTop
import Frm.GatEx
import Frm.AdWStatic
import Frm.SigTop
namespace Frm.Mac.Vs
open Skel Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (Res Simu Realizes)
variable {Pt K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat}

theorem mix_realizes {W H B : Type} {δ : Rat} (hδ : 0 ≤ δ) (d : Dist W) {R : W → Res H B A' C'} {I : W → Res H B A C} {τ : Simu A' C' A C}
    (h : ∀ ω, Realizes δ (R ω) τ (I ω)) : Realizes δ (mix d R) τ (mix d I) := fun γ T g hg => by
  rw [Comp.out_absorb, out_mix, out_mix]
  refine Rat.le_trans (E_mono d fun ω => h ω γ T g hg) ?_
  rw [E_add, E_congr d fun ω => Comp.out_absorb τ (I ω) T g]
  exact Rat.add_le_add_left.2 (d.E_le_const hδ fun _ _ => Rat.le_refl)

section
variable (B : BoxPar Pt X O) (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)} {ε : Rat}
  (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat) (a0 : Al Pt K) (Z : Src Pt Pb X A C)
include hL hN hG hε hD
/-- **On any MPC layer for sums** over the source with MAC values. -/
theorem vsum_of {δ : Rat} (hδ : 0 ≤ δ) {R : Al Pt K → Be Pt X lam → Res _ _ A' C'} {τ}
    (h : ∀ α β, Realizes δ (R α β) τ ((gbox (lowB K lam B) (lowQ B)).on (macSrc α β Z))) :
    Realizes (δ + n * ε) (engine (L := L) B n a0 Ω D R) (((τ.left _ _).right _ _).comp (sim B.cor n a0 D A C)) ((Ad.vbox B).on Z) := by
  exact Realizes.trans (mix_realizes hδ Ω fun a => mix_realizes hδ D fun β =>
    ((h _ β).parL (tags B.cor (Req Pt L X O))).under (parties B n _ β)) (over_sums a0 B hL hN hG hε hD n Z)
end

noncomputable def alLaw (all : List Pt) (uK : List K) (lam : Nat) : Dist (Al Pt K) :=
  (prodF (fun _ => iid (unif uK) lam) (fun _ => []) all).map fun e j t => (e j).getD t 0
omit [Mod K X] in
theorem sound_unif (hF : Free K O) {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) {uK : List K} (hn : uK.Nodup) :
    Sound' O (alLaw all uK lam) lam (((uK.length : Rat)⁻¹) ^ lam) := fun j d μ hd => by
  let a : Nat → K := fun t => if x : ∃ k, ∃ y : t < lam, Mod.smul k d = μ ⟨t, y⟩ then choose x else 0
  simp only [alLaw, Pr, E_map]
  rw [prodF_extract _ _ ha (hm j) []]
  refine Rat.le_trans (E_mono _ fun x => E_le_const _ (ind_nonneg _) fun e _ => ?_) (iid_guess hn lam a)
  simp only [setAt_self]
  refine ind_imp fun h t ht => ?_
  have x' : ∃ k, ∃ y : t < lam, Mod.smul k d = μ ⟨t, y⟩ := ⟨_, ht, h ⟨t, ht⟩⟩
  simp only [a, dif_pos x']
  obtain ⟨_, e⟩ := choose_spec x'
  rcases hF (x.getD t 0 + -choose x') d (by
    rw [Mod.add_smul, h ⟨t, ht⟩, ← e, ← Mod.add_smul, show choose x' + -choose x' = 0 by grind, Mod.zero_smul]) with z | z
  · grind
  · exact absurd z hd
noncomputable def beLaw (u : List (Fin N → Pt → Fin lam → X)) : Dist (Be Pt X lam) :=
  (unif u).map fun b g => if h : g < N then b ⟨g, h⟩ else fun _ _ => (0 : X)
omit [Mod K O] in
theorem flat_be {u : List (Fin N → Pt → Fin lam → X)} (hn : u.Nodup) (hm : ∀ x, x ∈ u) : Flat' K (beLaw (K := K) u) N := fun a ha G => by
  have p : (u.map fun b (g : Fin N) j t => b g j t + a g j t).Perm u := by
    refine (List.perm_ext_iff_of_nodup (List.pairwise_map.2 (hn.imp fun h e => h (funext fun g => funext fun j => funext fun t =>
      add_cancel (K := K) (congrFun (congrFun (congrFun e g) j) t)))) hn).2 fun y => ⟨fun _ => hm y, fun _ => ?_⟩
    refine List.mem_map.2 ⟨fun g j t => y g j t + Mod.smul (-1 : K) (a g j t), hm _, funext fun g => funext fun j => funext fun t => ?_⟩
    rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) _ (a g j t), add_neg, madd_zero]
  simp only [beLaw, E_map]
  rw [E_unif, E_unif, ← Unif.lsum_perm' p fun b => G fun g => if h : g < N then b ⟨g, h⟩ else fun _ _ => (0 : X), Skel.lsum_map]
  refine congrArg _ (Skel.lsum_congr fun b _ => congrArg G (funext fun g => funext fun j => funext fun t => ?_))
  by_cases h : g < N
  · simp only [h, dite_true]
  · simp only [h, dite_false, ha g (Nat.le_of_not_lt h), madd_zero]

open Frm.Sig in
theorem late_vsum {Y In HX HY : Type} [Mod K Y] (G : Sigma K X Y In HX HY) (P : Pol Pt) (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor)
    (hB : B.Reads) (h0 : B.x0 = 0) (m : Nat) {uY : List HY} (hY : uY ≠ []) {δ : Rat} {R : Res _ _ A C} {σ}
    (h : Realizes δ R σ ((Ad.vbox B).on (Std.stdSrc G.gen (G.alg (Pt := Pt)).pub (fun _ => unif G.uX) mkSlot m))) (T) :
    forge P true G.vf (Ad.W.scheme (late G) P uY R) T ≤ cma G.alg G.vf uY (Ev.toCma (((((σ.left HX HY).right _ _).comp
      (Ad.W.simRun (late G) P B _ _)).comp (Std.simStd (late G) P mkSlot some m (simLate (K := K)))).absorb T)) + (δ + 0) :=
  Ev.realizes_cma P true G.vf G.alg uY ((Ad.W.noEcho_engine (late G) P B hc hB uY h).trans (h0 ▸ late_realizes G P m hY)) T
/-- The instance of F_open that opens linear maps on the records below N among the sets Q. -/
def capBox (K : Type) [CommRing K] [Mod K X] [Mod K O] (cor : Pt → Bool) (Q : List Pt → Prop) (N : Nat) : BoxPar Pt X O :=
  ⟨cor, Q, fun G φ => Lin K G φ ∧ ∀ g ∈ G, g < N, 0⟩

end Frm.Mac.Vs
