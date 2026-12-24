import Glaze.Game.Proof.RimeKeys.SinglePlan
import Glaze.Game.Proof.Generated.ShiftArguesTop
/-! # The argument realizes the board -/
noncomputable section
namespace Glaze.Game.Generated.Arguing.On
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Common.Hop Argument Generated.On
open Argument.Host hiding Input Ready
variable {Γ : Setting} (δ : PMF (Deal Γ.ρ)) (g : Host.Fixed Γ) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (pass : Deal Γ.ρ → Prop)

/-- **The environment.** -/
def aroundOn (A : Shifter (scheme₃ Γ) (Forgery (types Γ))) : User Γ Prop := do
  let x ← sample (drawing δ)
  (fun r => ∃ w ∈ r.2, Won g (model₃ Γ Qa Qs Qr) r.1 w.log ∧ pass x.2.1) <$> (A (early C x)).serve (hostingLate g C Qa Qs Qr x) none
section Counts
open Hybrid Hybrid.Count
variable (hN : Γ.ρ.N ≤ 20) (hK : Γ.ρ.K ≤ 375)
include hN hK
theorem aroundOn_calls {q m : ℕ} {A} (cnt : Moving q m A) :
    Law.Calls Sum.isLeft (aroundOn δ g C Qa Qs Qr pass A) q ∧ Law.Calls Sum.isRight (aroundOn δ g C Qa Qs Qr pass A) (2 ^ 5 * m) := by
  have h (a b : ℕ) : Paid (userCost a b) (aroundOn δ g C Qa Qs Qr pass A) (a * q + 2 ^ 5 * b * m) :=
    free (draw _) fun _ => Count.map (serve (hostingLate_paid g C _ _ _ hN hK _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := userCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp)),
    calls (c := userCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp))⟩
end Counts
variable (A : Shifter (scheme₃ Γ) (Forgery (types Γ)))
/-- The law of the verdict of the environment under a host of uses. -/
theorem law_on {σ : Type} (H : (x : Ora₃ Γ ⊕ Use Γ) → σ → PMF (Uses Γ x × σ)) (s : σ) :
    (lawWith H (aroundOn δ g C Qa Qs Qr pass A) s).map Prod.fst = (drawing δ).bind fun x =>
      (lawWith (under H (hostingLate g C Qa Qs Qr x)) (A (early C x)) (none, s)).map fun r =>
        ∃ w ∈ r.2.1, Won g (model₃ Γ Qa Qs Qr) r.1 w.log ∧ pass x.2.1 := by
  simp only [aroundOn, lawWith_sample_seq, PMF.map_bind, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
theorem real_on (tame : g.Tame) : let M := model₃ Γ Qa Qs Qr
    Tied (· → ·) ((lawWith (hash₃ g) (lateOn δ M C begun₃ (M.unapproved 0) pass A) fun _ => none).map Prod.fst)
      ((lawWith (realHost C (Γ.ρ.N * Qa)) (aroundOn δ g C Qa Qs Qr pass A) (({}, fun _ => none), fun _ => none)).map Prod.fst) := by
  intro M
  have win (f c T) : lawWith (hash₃ g) (M.unapproved 0 f c) T = .pure (Won g M f c.log, T) := by
    show lawWith _ ((accepts (fun x => call (R := Hashes₃ Γ) (.inl x)) 55 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) T = _
    simp only [accepts, verify, recompute, digest, lawWith_seq, lawWith_call, hash₃, PMF.pure_bind, lawWith_pure]
    rfl
  have last (f) (c : Option (Config (scheme₃ Γ))) (T) (P : Prop) :
      (lawWith (hash₃ g) (c.elim (pure False) fun c => do pure ((← M.unapproved 0 f c) ∧ P)) T).map Prod.fst =
        .pure (∃ c' ∈ c, Won g M f c'.log ∧ P) := by
    cases c <;> simp only [Option.elim_none, Option.elim_some, lawWith_seq, win, PMF.pure_bind, lawWith_pure, PMF.pure_map] <;> simp
  have : (lawWith (hash₃ g) (lateOn δ M C begun₃ (M.unapproved 0) pass A) fun _ => none).map Prod.fst = (drawing δ).bind fun x =>
      (lawWith (under (hash₃ g) (shifting M C (begun₃ x))) (A (early C x)) (none, fun _ => none)).map fun r =>
        ∃ c ∈ r.2.1, Won g M r.1 c.log ∧ pass x.2.1 := by
    rw [lateOn, lawWith_sample_seq, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [lawWith_seq, PMF.map_bind, lawWith_serve, PMF.bind_map]
    exact congrArg _ (funext fun r => last ..)
  rw [this, law_on]
  refine Tied.both _ fun x _ => Coupled.map (Tied.imp (Tied.run (real_late g C Qa Qs Qr tame x) _ (.inl ⟨rfl, rfl, rfl, rfl⟩)) fun r r' e => ?_)
  rintro ⟨c, hc, won⟩
  obtain ⟨e₁, ⟨h, -⟩ | ⟨c', w, k, h, h', rel⟩⟩ := e
  · rw [h] at hc; cases hc
  · obtain rfl : c' = c := Option.some_inj.1 (h.symm.trans hc)
    exact ⟨w, h', by rw [← e₁, ← show c'.log = w.log from rel.2.1]; exact won⟩
theorem board_on (n : Numbers) (tame : g.Tame) (hK : 0 < Γ.ρ.K) : let M := model₂ Γ n.Qa n.Qs Qr
    Tied (· → ·) ((lawWith (boardHost C (Γ.ρ.N * n.Qa)) (aroundOn δ g C n.Qa n.Qs Qr pass A) ({}, {}, {})).map Prod.fst)
      (fixed g (lateOn δ M C begun₂ (M.unapproved 0) pass (extracting' C n Qr A))) := by
  intro M
  have win (f c) : fixed g (M.unapproved 0 f c) = .pure (Won g M f c.log) := by
    show fixed g ((accepts (fun x => call (R := Hashes₂ Γ) (.inl x)) 55 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) = _
    simp only [accepts, verify, recompute, digest, fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
    rfl
  have last (f) (c : Option (Config (scheme₂ Γ))) (P : Prop) :
      fixed g (c.elim (pure False) fun c => do pure ((← M.unapproved 0 f c) ∧ P)) = .pure (∃ c' ∈ c, Won g M f c'.log ∧ P) := by
    cases c <;> simp only [Option.elim_none, Option.elim_some, fixed_bind, win, PMF.pure_bind, fixed_pure] <;> simp
  have : fixed g (lateOn δ M C begun₂ (M.unapproved 0) pass (extracting' C n Qr A)) = (drawing δ).bind fun x =>
      (lawWith (under (gameLate g C n.Qa n.Qs Qr x) (carried C n.Qa n.Qs Qr)) (A (early C x))
        ((none, fresh (0, fun _ => none) {}), none)).map fun r => ∃ c ∈ r.2.2, Won g M r.1 c.log ∧ pass x.2.1 := by
    rw [lateOn, fixed_bind, fixed_sample]
    refine congrArg _ (funext fun x => ?_)
    rw [fixed_bind, Host.fixed_serve, extracting', lawWith_map, lawWith_serve, PMF.bind_map, PMF.bind_map]
    exact congrArg _ (funext fun r => last ..)
  rw [this, law_on]
  refine Tied.both _ fun x _ => Coupled.map (Tied.imp (Tied.run (board_late g C n.Qa n.Qs Qr tame hK x) _
    (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) fun r r' e => ?_)
  rintro ⟨w, hw, won, ok⟩
  obtain ⟨e₁, ⟨h, -⟩ | ⟨w', y, c, h, -, h', rel⟩⟩ := e
  · rw [h] at hw; cases hw
  · obtain rfl : w' = w := Option.some_inj.1 (h.symm.trans hw)
    exact ⟨c, h', e₁ ▸ rel.2.2.2.2.1.won rel.1.corrupt won, ok⟩

theorem argues (hP : LemmaP) (n : Numbers) (row : Γ.ρ ∈ rows) (tame : Γ.R.Tame) (cnt : Moving n.q n.qM A) :
    on₃ δ pass C n Qr A ≤ on₂ δ pass C n Qr (extracting' C n Qr A) + proofLoss n Γ.ρ.N := by
  obtain ⟨hN, hK⟩ := Hybrid.Count.rows_le row
  have e : on₃ δ pass C n Qr A = (Env.random laws₂).Pr _ :=
    (congrArg (Env.Pr · _) env₃).trans (congrArg (fun p : PMF Prop => (p True).toReal) (law_apart _))
  rw [e, show on₂ δ pass C n Qr _ = (Env.random laws₂).Pr _ from congrArg (Env.Pr · _) env₂]
  refine random_le _ _ _ (by unfold proofLoss argumentLoss; positivity) fun g hg => ?_
  have tm : Host.Fixed.Tame g := fun seed l m => tame _ (hg (.inr (.inr (.tossOut seed l m))))
  obtain ⟨c₁, c₂⟩ := aroundOn_calls δ g C n.Qa n.Qs Qr pass hN hK cnt
  have a := (real_on δ g C n.Qa n.Qs Qr pass A tm).le
  have b := (board_on δ g C Qr pass A n tm (rows_pos row)).le
  have c := hP Γ C (Γ.ρ.N * n.Qa) _ _ _ row c₁ c₂
  rw [Env.Pr, Env.Pr, closed_law, shut_map, shut, Host.fixed_serve, Env.law_serve, Env.law] at c
  refine (congrArg (fun p : PMF Prop => (p True).toReal)
    ((fixed_map ..).trans (congrArg (PMF.map Prod.fst) (fixed_apart g _ _)))).le.trans ?_
  refine a.trans (le_trans (le_of_eq ?_) (c.trans (add_le_add_left b _)))
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Eq.symm ?_)
  exact (PMF.bind_map ..).trans (PMF.pure_bind ..)

end Glaze.Game.Generated.Arguing.On
