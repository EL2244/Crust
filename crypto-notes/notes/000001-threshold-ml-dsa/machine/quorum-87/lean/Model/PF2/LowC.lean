import Model.PF2.LowB
import Model.LF.LinkB
import Model.PK.Main
import Model.Lighter.LowD
/-! The check of the analysis against the check of the problem, and the chain for one key. -/
namespace E2E.PF2.Lw
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
open Sig.Assemble (ofInts toq coef)
attribute [local irreducible] unifT draws tab iid

theorem ok_of (A : Mat) (t δ : List Fq) (c : Sig.NP Int) (x : Lighter.Sol) (hx : x.sh = vq (δ.getD · 0))
    (h : Lighter.level87.Solves 769537 (cutA A) (fun i => vq (t.getD · 0) i + x.sh i) c x) : (toSol x).Ok A (addL t δ) c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i j => ?_, fun n hn => h2 n hn, fun n hn => (h1 n hn).2, fun i hi => ?_⟩
  · show 0 ≤ (if j < 256 ∧ i < 8 then ((x.w1 (256 * i + j) : Nat) : Int) else 0) ∧ (if j < 256 ∧ i < 8 then ((x.w1 (256 * i + j) : Nat) : Int) else 0) < 16
    split
    · have := (h1 (256 * i + j) (show 256 * i + j < 2048 by omega)).1
      rw [LF.m65] at this; omega
    · omega
  · have e := h3 i hi
    dsimp only at e
    rw [LF.mul_cut A _ hi, hx, LF.vq_add, LF.vq_congr (v' := ((addL t δ).getD · 0)) fun m hm => (LF.tab_getD _ _ hm).symm] at e
    have e2 : vq ((addL t δ).getD · 0) i = polyQ ((addL t δ).getD · 0) 0 i := if_pos hi
    rw [e2] at e
    refine e.trans (PK.coef_ext fun j hj => ?_)
    rw [Sig.Assemble.coef_ofInts _ hj, Sig.Assemble.coef_ofInts _ hj]
    show _ = 523776 * (if j < 256 ∧ i < 8 then ((x.w1 (256 * i + j) : Nat) : Int) else 0) % 8380417
    rw [if_pos ⟨hj, hi⟩]; rfl
theorem check_le (E : Env) (A : Mat) (t δ : List Fq) (x : Lighter.Sol) (hx : x.sh = vq (δ.getD · 0)) (τ : Table Bytes Y) :
    ((KL.check 769537 E.sib (cutA A) (fun i => vq (t.getD · 0) i + x.sh i) x).run (lazy (univ Y)) τ).E (fun u => ind u.1) ≤
      ((solCheck E.sb A (addL t δ) (toSol x)).run (lazy (univ Y)) τ).E fun u => ind u.1 := by
  unfold Lighter.Level.check solCheck
  rw [E_run_map, E_run_map]
  by_cases hw : ∀ n, n < 2048 → x.w1 n < 16
  · have e : KL.enc x.w1 = Sig.Encode.w1Encode (toSol x).w1 := LF.enc_eq x.w1 hw _ fun n hn => by
      show (if n % 256 < 256 ∧ n / 256 < 8 then ((x.w1 (256 * (n / 256) + n % 256) : Nat) : Int) else 0).toNat = _
      rw [if_pos ⟨by omega, by omega⟩, Nat.div_add_mod]; rfl
    rw [e]
    refine E_mono _ fun r => ?_
    by_cases s : Lighter.level87.Solves 769537 (cutA A) (fun i => vq (t.getD · 0) i + x.sh i) (KL.chal E.sib r.1) x
    · have o : (toSol x).Ok A (addL t δ) (Env.chal ⟨fun _ => A, E.sb⟩ r.1) := ok_of A t δ _ x hx s
      rw [decide_eq_true o]; exact ind_le_one _
    · refine Rat.le_trans (le_of_eq' ?_) (ind_nonneg _)
      exact (congrArg ind (decide_eq_false s)).trans ind_false
  · refine Rat.le_trans (E_le_const _ Rat.le_refl fun r _ => le_of_eq' ?_) (E_nonneg _ fun _ => ind_nonneg _)
    have s : ¬ Lighter.level87.Solves 769537 (cutA A) (fun i => vq (t.getD · 0) i + x.sh i) (KL.chal E.sib r.1) x := fun s =>
      hw fun n hn => by have := (s.1 n hn).1; rwa [LF.m65] at this
    exact (congrArg ind (decide_eq_false s)).trans ind_false

/-- The success of the forger for fixed sb, matrix, key, table and sd. -/
noncomputable def good (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (n : Nat) (t : List Fq) (A : Adv2) : Rat :=
  H.ana.simW.E fun m => (unifT Y).E fun y =>
    (((body H E ρ sd m y n A).via (feed fun _ => t) none).run (lazy (univ Y)) []).E fun r =>
      ((solCheck E.sb (E.xa ρ) (addL t (r.1.2.getD [])) r.1.1).run (lazy (univ Y)) r.2).E fun u => ind u.1
theorem good_nonneg (H E ρ sd n t A) : 0 ≤ good H E ρ sd n t A :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
theorem sim_le (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (n : Nat) (s : Nat → Int) (A : Adv2) :
    KL.winSim E.sib (cutA (E.xa ρ)) H.ana.toSims 769537 (KL.abar (cutA (E.xa ρ)) s) sd
      (KL.lowP E.sib (cutA (E.xa ρ)) (advW E ρ (tOf (E.xa ρ) s) n A)) ≤ good H E ρ sd n (tOf (E.xa ρ) s) A := by
  have e : KL.abar (cutA (E.xa ρ)) s = vq ((tOf (E.xa ρ) s).getD · 0) := (LF.vq_tOf _ s).symm
  have u : unif (univ Y) = unifT Y := by unfold unifT; rfl
  rw [e, Lighter.Layer.winSim_eq, u]
  refine E_mono _ fun m => E_mono _ fun y => ?_
  exact to_body H E ρ sd m y n _ A
    (fun x τ => ((KL.check 769537 E.sib (cutA (E.xa ρ)) (fun i => vq ((tOf (E.xa ρ) s).getD · 0) i + x.sh i) x).run (lazy (univ Y)) τ).E fun u => ind u.1)
    (fun o x τ => ((solCheck E.sb (E.xa ρ) (addL (tOf (E.xa ρ) s) (o.getD [])) x).run (lazy (univ Y)) τ).E fun u => ind u.1)
    (fun _ _ _ => E_nonneg _ fun _ => ind_nonneg _) fun e x τ hx => check_le E _ _ _ x hx τ
end E2E.PF2.Lw
