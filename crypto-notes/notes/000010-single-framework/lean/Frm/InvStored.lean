import Frm.InvSigns
import Frm.AbbBad
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical
variable {Pt K G G₂ Gt In HX HY : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt] (E : Pairing K G G₂ Gt) (u : List K) (g₂ : G₂)
  (pt : In → HX) (B : In → HY → G)

/-- BBS on the slot (θ, 0, (x + θ)⁻¹, 0) with x + θ ≠ 0. -/
noncomputable def bbsInvCls : Cls K G₂ Unit In (V K) (W K G) HX HY :=
  { bbsOne u g₂ pt B 0 with slot := fun x => (unif (having u fun e => x + e ≠ 0)).map fun e => ((), (e, 0, (x + e)⁻¹, 0)) }
/-- The signer that draws θ again at x + θ = 0. -/
noncomputable def bbsInv : Plain (bbsInvCls u g₂ pt B) (G × K) where
  ev x m h := bbsSign (having u fun e => x + e ≠ 0) x (B m h)
  fake _ _ _ o := .pure [(o.2, 0, o.1)]
/-- Uniform θ and γ. The product t = (x + θ) γ opens, the test is t ≠ 0, and the outputs are θ and γ / t. -/
noncomputable def bbsInvRound : Round (bbsInvCls u g₂ pt B) (K × K) K where
  draw := (unif u).bind fun e => (unif u).map fun γ => (e, γ)
  w0 := (0, 0)
  z0 := 0
  sh x w := (x + w.1) * w.2
  test t := t ≠ 0
  out w t := (w.1, 0, w.2 * t⁻¹, 0)
  sim := (unif u).bind fun k => (unif u).map fun t => if k = 0 then 0 else t

theorem bbsInv_hides : (bbsInv u g₂ pt B).Hides 0 := fun x _ m h => Close.of_eqv fun F => by
  simp only [bbsInv, bbsInvCls, bbsOne, bbsSign, E_map, E_bind, E_pure]
  refine E_congr _ fun e => congrArg F ?_
  simp only [Cls.go, oneMap, smul_zero', Lss.madd_zero (K := K)]
variable {u} (hu : All u)
include hu
theorem unif_shift (x : K) (F : K → Rat) : (unif (having u fun e => x + e ≠ 0)).E F = (unif (nz u)).E fun k => F (k - x) := by
  have p : (having u fun e => x + e ≠ 0).Perm ((nz u).map (· - x)) :=
    (List.perm_ext_iff_of_nodup (hu.nodup.filter _) (List.pairwise_map.2 ((hu.nodup.filter _).imp fun ne e => ne (by grind)))).2 fun e => by
      simp only [having, nz, List.mem_filter, List.mem_map, hu.mem, true_and, decide_eq_true_eq]
      exact ⟨fun h => ⟨x + e, h, by grind⟩, fun ⟨k, h, c⟩ => by grind⟩
  rw [E_unif, E_unif, Unif.lsum_perm' p, p.length_eq, List.length_map, lsum_map]
theorem bbsInv_couples : (bbsInvRound u g₂ pt B).Couples := fun x f f' _ hf => by
  simp only [bbsInvRound, bbsInvCls, E_bind, E_map, unif_shift hu]
  let sl : K → Unit × V K := fun k => ((), (k - x, 0, (x + (k - x))⁻¹, 0))
  let S : K → Rat := fun t => (unif (nz u)).E fun k => f' t (sl k)
  let Bf : K → K → Rat := fun k t => if t = 0 then S t else f' t (sl k)
  have ne : u ≠ [] := List.ne_nil_of_mem (hu.mem 0)
  have one : ∀ k γ, f (k - x, γ) ≤ Bf k (k * γ) := fun k γ => by
    have z : k * γ = (x + (k - x)) * γ := by grind
    show _ ≤ if k * γ = 0 then _ else _
    split
    · next c =>
      rw [← E_one (nz_ne hu) (f _)]
      exact E_mono _ fun k' => hf _ _ _ ⟨z, fun t => absurd c t⟩
    · next c =>
      have k0 : k ≠ 0 := fun z => c (by rw [z]; grind)
      have g0 : γ ≠ 0 := fun z => c (by rw [z]; grind)
      exact hf _ _ _ ⟨z, fun _ => v_ext ⟨rfl, rfl, by show (x + (k - x))⁻¹ = γ * (k * γ)⁻¹; grind, rfl⟩⟩
  rw [← unif_bij hu.nodup (· - x) (· + x) (fun _ _ => ⟨hu.mem _, by grind⟩) (fun _ _ => ⟨hu.mem _, by grind⟩)
    fun e => (unif u).E fun γ => f (e, γ)]
  refine Rat.le_trans (E_mono _ (g := fun k => if k = 0 then S 0 else (unif u).E (Bf k)) fun k => ?_) ?_
  · refine Rat.le_trans (E_mono _ (one k)) (le_of_eq' ?_)
    split
    · next c =>
      subst c
      refine (E_congr _ fun γ => ?_).trans (E_one ne _)
      rw [show (0 : K) * γ = 0 by grind]; exact if_pos rfl
    · next c => exact unif_mul hu c (Bf k)
  · rw [redraw]
    refine E_mono _ fun k => le_of_eq' ?_
    split
    · exact (E_one ne _).symm
    · rw [E_comm]; refine E_congr _ fun t => ?_
      show (unif (nz u)).E (fun k => if t = 0 then S t else f' t (sl k)) = S t
      split
      · exact E_one (nz_ne hu) _
      · rfl
/-- **The stored inverse from the arithmetic black box**: masked inversion gives slots with x + θ ≠ 0, and on them one opening gives
the signer that draws θ again, with error 0 in both steps. On a source of such slots the opened value always passes the verifier. -/
theorem bbsInv_secure {g₂ : G₂} (hg : g₂ ≠ 0) (n : Nat) :
    Realizes 0 ((bbsInvRound u g₂ pt B).box (Pt := Pt) n) ((bbsInvRound u g₂ pt B).simu n) ((bbsInvCls u g₂ pt B).src n) ∧
      (bbsInv u g₂ pt B).Secure (bbsVf E g₂ pt B) 0 ∧ (bbsInvCls u g₂ pt B).Signs (·.1) (bbsVf E g₂ pt B) bbsOut 1 :=
  ⟨box_realizes _ n (bbsInv_couples g₂ pt B hu), Plain.secure _ Rat.le_refl (bbsInv_hides u g₂ pt B) _,
   have ne := fun x => again_ne u hu (p := fun e => x + e ≠ 0) (a := -x) fun e => by grind
   Passes.signs (t := fun y m h o => E.e o.1 (y + o.2 •• g₂) = E.e (B m h) g₂) ⟨Nat.one_pos, rfl,
    fun _ _ _ _ vs _ a e => by match vs, e with | [], e => cases e; exact oneMap_lin _ _ a, mass_all hu,
    fun x _ => (Unif.map_mass _ _).trans (mass_unif (ne x)), fun x _ m h => by
    simp only [bbsInvCls, bbsOne, E_map]
    refine le_of_eq' ((E_congr_supp fun e he => ind_of ?_).trans (E_one (ne x) 1)).symm
    simp only [Cls.go, oneMap, bbsOut, smul_zero', Lss.madd_zero (K := K)]
    rw [← Mod.add_smul]; exact (pair_own E g₂ hg _ _).2 (.inl (supp_having u (p := fun e => x + e ≠ 0) he))⟩
    (fun _ => rfl) fun _ _ _ _ => rfl⟩
/-- **The runs on the box hand out such a slot** with probability at least (1 − 1 / p)², if the adversary returns the true values. -/
theorem bbsInv_hand {n : Nat} (hn : 0 < n) (i : Pt) : (1 - (u.length : Rat)⁻¹) * (1 - (u.length : Rat)⁻¹) ≤
    ((probe i (fetch i 0 id) fun _ x v => decide ((x.1 + v.1) * v.2.2.1 = 1)).out ((bbsInvRound u g₂ pt B).box n).sys).Pr id := by
  have a := mass_all hu
  have d : (bbsInvRound u g₂ pt B).draw.mass = 1 := mass_bind_supp a fun _ _ => (Unif.map_mass _ _).trans a
  refine Rat.le_trans ?_ (le_of_eq' (box_hands hn (bbsInvRound u g₂ pt B) d i _).symm)
  refine Rat.le_trans (le_of_eq' (E_one (List.ne_nil_of_mem (hu.mem 0)) _).symm) (E_mono _ fun x => ?_)
  simp only [bbsInvRound, E_bind, E_map]
  refine ge_two hu (a := -x) (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun e c => ?_
  rw [← Rat.mul_one (1 - _)]
  refine ge_two hu (a := 0) (fun _ => ind_nonneg _) fun γ g => ?_
  have z : (x + e) * γ ≠ 0 := by grind
  have t : (x + e) * (γ * ((x + e) * γ)⁻¹) = 1 := by grind
  simp only [bbsInvCls, bbsOne, ne_eq, z, not_false_eq_true, t, decide_true, Bool.and_self, ind_true]
  exact Rat.le_refl
end Frm.Inv
