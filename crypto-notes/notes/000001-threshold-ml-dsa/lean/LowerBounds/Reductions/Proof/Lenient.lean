import Common.Ladder.Proof.Stock
import LowerBounds.Reductions.Proof.Stock
import LowerBounds.Reductions.Statement.Lenient
/-! # The strong game with any limit on hints -/
noncomputable section
namespace LowerBounds.Reductions
open Common Common.Ladder Common.Ladder.Sim Classical
open scoped ENNReal

theorem lenientFromLattices : LenientFromLattices := fun Z V ν L ω qh qs B hB => by
  intro W F
  let μ := unif (Rho × Mat)
  have game : (looseHints W L ω).suf W.env B = (mean μ fun a => mean Stock.key fun s =>
      run ν ((B (a, image a.2 s)).serve (((World.romWith ν).mldsa true Stock.key L 55).oracle (a, s)) []) empty fun r G =>
        run ν (accepts (World.romWith ν).hash ω (.of a (image a.2 s)) r.1.1 r.1.2) G
          fun v _ => ind (v ∧ (r.1.1, some r.1.2) ∉ r.2)).toReal := by
    have h1 : @Eq (Host ν) (looseHints W L ω).oracle (signer ν L) := by funext k x l; cases x <;> rfl
    have h2 : @Eq (Host ν) ((World.romWith ν).mldsa true Stock.key L 55).oracle (signer ν L) := by
      funext k x l; cases x <;> rfl
    refine (congrArg (fun o : Host ν => (World.romWith ν).env.Pr (sample μ >>= fun a => sample Stock.key >>= fun s =>
      (B (a, image a.2 s)).serve (o (a, s)) [] >>= fun r =>
        accepts (World.romWith ν).hash ω (.of a (image a.2 s)) r.1.1 r.1.2 >>= fun v =>
          pure (v ∧ (r.1.1, some r.1.2) ∉ r.2))) (h1.trans h2.symm)).trans ((pr_eq_run _).trans ?_)
    simp only [run_bind, run_sample, run_pure]
    rfl
  have nma : W.nma true Stock.key ω F = (mean μ fun a => mean Stock.key fun s =>
      run ν ((B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) empty fun r G =>
        run ν (accepts (World.romWith ν).hash ω (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind v).toReal := by
    refine (pr_eq_run (ν := ν) (sample μ >>= fun a => sample Stock.key >>= fun s =>
      (Prod.fst <$> (B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) >>= fun f =>
        accepts (World.romWith ν).hash ω (.of a (image a.2 s)) f.1 f.2)).trans ?_
    simp only [run_bind, run_sample, run_map]
  let S (a : Rho × Mat) (s : Sig) (T : Written) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Prop :=
    let x := s.z - ((T.lookup (mu ++ w1Encode w1)).elim s.z fun e => e.2.z)
    (x, -a.2.app x) ≠ 0 ∧ a.2.app x + -a.2.app x = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred (-a.2.app x)) ≤ 1047554
  have msis : W.msis65 (toMsisStrong ν Stock.key L B) = (mean μ fun a => mean Stock.key fun s =>
      run ν ((B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) empty fun r G =>
        run ν (recompute (overlay ν r.2) (.of a (image a.2 s)) r.1.1 r.1.2) G
          fun y _ => ind (S a r.1.2 r.2 y.1 y.2.1)).toReal := by
    refine (pr_eq_run (ν := ν) (sample μ >>= fun a => toMsisStrong ν Stock.key L B a >>= fun x => pure ((x.1, x.2) ≠ 0 ∧
      a.2.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048182 ∧ size (centred x.2) ≤ 1047554))).trans ?_
    simp only [toMsisStrong, run_bind, run_sample, run_pure, S]
  have one {α β : Type} (p : (World.romWith ν).Prog α) (f : α → (World.romWith ν).Prog β) (P : α → β → Prop) :
      run ν p empty (fun r G => run ν (f r) G fun v _ => ind (P r v)) ≤ 1 :=
    run_le _ fun _ _ => run_le _ fun _ _ => ind_le_one _
  have h : (looseHints W L ω).suf W.env B ≤ W.nma true Stock.key ω F + W.msis65 (toMsisStrong ν Stock.key L B) +
      (stockLoss L qh qs - 1 / 2 ^ 395) + (mean μ fun a => ind (1 < Regularity.fine a.2)).toReal := by
    rw [game, nma, msis]
    refine over_keys μ Stock.key (loss_nonneg L qh qs) (fun _ _ => one _ _ _) (fun _ _ => one _ _ _) (fun _ _ => one _ _ _)
      fun a ha s hs => ?_
    have := one_key (ν := ν) (ω := ω) Stock.key ha (key_short s hs) rfl (hB (a, image a.2 s)).1 (hB _).2 (L := L)
      (fun f l => (f.1, some f.2) ∉ l) (S a) fun f l T mu o' e look c ct hz hz' w fr => by
        simp only [S, look, Option.elim_some]
        exact msis_of_two (k := .of a (image a.2 s)) hz hz' (fun q => fr (q ▸ c)) ct w
    rwa [loss_eq] at this
  have k := (keyOnlyForgery (.romWith ν) true Stock.key ω F).1 (worlds.2.1 Z V ν).1
  have i := irregular_le
  linarith

set_option maxRecDepth 100000 in
theorem lenientIsSuf : LenientIsSuf := fun H expandA L ω B => by
  refine congrArg ENNReal.toReal (Eq.trans ?_ (mean_ind_true _))
  refine Eq.trans ?_ (congrArg (mean · ind) ((Env.law_fixed _ _).trans (fixed_seq _ _ _))).symm
  simp only [Signer.strong, Signer.run, chance_eq, mean_bind, mean_map]
  refine (congrArg (mean · _) (Env.law_fixed _ _)).trans (mean_congr _ fun k _ => ?_)
  refine Eq.trans ?_ (congrArg (mean · ind) (fixed_seq _ _ _)).symm
  rw [mean_bind]
  refine Eq.trans (mean_congr _ fun r _ => ?_) (congrArg (mean · _)
    (fixed_oracle (looseHints (World.plain H expandA) L ω) k.2 (B k.1) []).symm)
  exact (ind_congr (and_congr_left' (valid_iff _ _ _))).trans (mean_pure _ ind).symm

end LowerBounds.Reductions
