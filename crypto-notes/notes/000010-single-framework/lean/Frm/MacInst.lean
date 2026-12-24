import Frm.MacMain
import Frm.LssInst
namespace Frm.Mac
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type}

theorem free_field [Field K] [Mod K O] : Free K O := fun a d h => by
  by_cases ha : a = 0
  · exact .inl ha
  · have := congrArg (Mod.smul a⁻¹) h
    rw [← Mod.mul_smul, show a⁻¹ * a = 1 by have := Field.mul_inv_cancel ha; grind, Mod.one_smul, smul_zero] at this
    exact .inr this

variable [CommRing K]
/-- One uniform key with lam coordinates for each ordered pair of the parties in the list all. -/
noncomputable def keyLaw (all : List Pt) (uK : List K) (lam : Nat) : Dist (Keys Pt K) :=
  (prodF (fun _ => prodF (fun _ => iid (unif uK) lam) (fun _ => []) all) (fun _ _ => []) all).map fun e j i t => (e j i).getD t 0
theorem point_le {γ : Type} {u : List γ} (hn : u.Nodup) (a : γ) : Skel.lsum u (fun x => ind (decide (x = a))) ≤ 1 := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have hx := List.nodup_cons.1 hn
    rw [Skel.lsum_cons]
    by_cases e : x = a
    · rw [Skel.lsum_congr (g := fun _ => 0) fun y hy => by rw [decide_eq_false fun e' : y = a => hx.1 (e ▸ e' ▸ hy), ind_false],
        Skel.lsum_zero, decide_eq_true e]; simp
    · have := ih hx.2; rw [decide_eq_false e, ind_false]; grind
theorem iid_guess {uK : List K} (hn : uK.Nodup) (lam : Nat) (a : Nat → K) :
    (iid (unif uK) lam).E (fun l => ind (decide (∀ t, t < lam → l.getD t 0 = a t))) ≤ ((uK.length : Rat)⁻¹) ^ lam := by
  induction lam generalizing a with
  | zero => simp [iid]
  | succ n ih =>
    have hp : (0 : Rat) ≤ ((uK.length : Rat)⁻¹) ^ n := Rat.pow_nonneg (natInv_nonneg _)
    simp only [iid, E_bind, E_map]
    refine Rat.le_trans (E_mono _ (g := fun s => ind (decide (s = a 0)) * ((uK.length : Rat)⁻¹) ^ n) fun s => ?_) ?_
    · by_cases e : s = a 0
      · rw [decide_eq_true e, ind_true, Rat.one_mul]
        exact Rat.le_trans (E_mono _ fun l => ind_imp fun h t ht => h (t + 1) (by omega)) (ih fun t => a (t + 1))
      · rw [decide_eq_false e, ind_false, Rat.zero_mul]
        exact E_le_const _ Rat.le_refl fun l _ => by rw [decide_eq_false fun h => e (h 0 (by omega)), ind_false]; exact Rat.le_refl
    · rw [E_mul_right, E_unif, Rat.pow_succ, Rat.mul_comm]
      refine Rat.mul_le_mul_of_nonneg_left ?_ hp
      have := Rat.mul_le_mul_of_nonneg_left (point_le hn (a 0)) (natInv_nonneg uK.length)
      rwa [Rat.mul_one] at this
theorem guess_unif {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) {uK : List K} (hn : uK.Nodup) (lam : Nat) :
    Guess (keyLaw all uK lam) lam (((uK.length : Rat)⁻¹) ^ lam) := fun j i a => by
  have hp : (0 : Rat) ≤ ((uK.length : Rat)⁻¹) ^ lam := Rat.pow_nonneg (natInv_nonneg _)
  simp only [keyLaw, Pr, E_map]
  rw [prodF_extract _ _ ha (hm j) fun _ => [], prodF_extract _ _ ha (hm i) []]
  refine Rat.le_trans (E_mono _ fun x => E_le_const _ (ind_nonneg _) fun e _ => E_le_const _ (ind_nonneg _) fun e' _ => ?_)
    (iid_guess hn lam a)
  simp only [setAt_self]; exact Rat.le_refl

variable [Mod K X] [Mod K O]
/-- **MAC openings over a field**, with keys uniform over the list uK. -/
theorem mac_field {F : Type} [Field F] [Mod F X] [Mod F O] (S : Par Pt R F) (B : BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : Sets S B.Q)
    (hL : Linear F B) {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) {uK : List F} (hn : uK.Nodup) (lam n : Nat)
    (v0 : Fix Pt R F X) (Z : Src Pt Pb X A C) :
    Realizes (n * ((uK.length : Rat)⁻¹) ^ lam) (engine (L := L) S B lam n (dealM S B.cor B.x0 (keyLaw all uK lam) v0 Z))
      (sim S B.cor lam n v0 A C) ((box B).on Z) :=
  mac_realizes S B hS hQ hL free_field (guess_unif ha hm hn lam) (Rat.pow_nonneg (natInv_nonneg _)) n v0 Z
theorem shamir_sets {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K} {bad : Nat → List Pt}
    (hu : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {Q : List Pt → Prop}
    (h : ∀ W, Q W → W.Nodup ∧ ∃ c, (∀ j ∈ W, com j = c) ∧ deg c + 1 ≤ W.length) : Sets (shamir com deg pt inv bad) Q :=
  shamir_quorum hu fun W hW => let ⟨a, c, b, d⟩ := h W hW; ⟨a, c, b, by rw [(List.filter_eq_self (p := fun _ => !false)).2 fun _ _ => rfl]; exact d⟩

theorem _root_.Frm.Lss.code_true (S : Par Pt R K) {r : Req Pt L X O} (hr : Lin K r.G r.fn) {c : Nat} {W : List Pt}
    (hc : ∀ j ∈ W, S.com j = c) (ρ : Nat → Nat → X) (x : Nat → X) :
    S.Code c W (fun j => S.ent j r fun g => S.share (ρ g) (x g) j) (r.fn x) :=
  ⟨fun j => r.fn fun g => ρ g j + Mod.smul (S.κ c j) (x g), fun j hj k hk => by
    simp only [Par.ent, Par.share, hk, if_true, hc j hj, row_ell]; exact lin_row hr c x _ k⟩

end Frm.Mac
