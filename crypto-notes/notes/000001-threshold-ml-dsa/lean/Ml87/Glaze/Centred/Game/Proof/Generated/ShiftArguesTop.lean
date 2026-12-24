import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftArguesMoves
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftArguesTop` at the constants of ML-DSA-87.
/-! # Lemma P gives the reduction to the board under a shifted key -/
noncomputable section
namespace Glaze.Game.Generated.Arguing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop Argument
open Finset hiding image
open Argument.Host hiding Input Ready
variable {Γ : Setting} (g : Host.Fixed Γ) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (pass : Deal Γ.ρ → Prop) (V : Finset (Party Γ.ρ))
  (A : Shifter (scheme₃ Γ) (Forgery (types Γ)))

/-- The law of the verdict of the environment under a host of uses. -/
theorem law_around {σ : Type} (H : (x : Ora₃ Γ ⊕ Use Γ) → σ → PMF (Uses Γ x × σ)) (s : σ) :
    (lawWith H (aroundLate g C Qa Qs Qr pass V A) s).map Prod.fst = (drawing (deal Γ.ρ)).bind fun x =>
      (lawWith (under H (hostingLate g C Qa Qs Qr x)) (A (early V C x)) (none, s)).map fun r =>
        ∃ w ∈ r.2.1, Won g (model₃ Γ Qa Qs Qr) r.1 w.log ∧ pass x.2.1 := by
  simp only [aroundLate, lawWith_sample_seq, PMF.map_bind, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
theorem real_le (hK : ∀ r, 5 ≤ (Γ.row r).K) (tame : g.Tame) : let M := model₃ Γ Qa Qs Qr
    Tied (· → ·) ((lawWith (hash₃ g) (lateGame M C begun₃ (M.unapproved 0) pass V A) fun _ => none).map Prod.fst)
      ((lawWith (realHost C (Γ.ρ.N * Qa)) (aroundLate g C Qa Qs Qr pass V A) (({}, fun _ => none), fun _ => none)).map Prod.fst) := by
  intro M
  have win (f c T) : lawWith (hash₃ g) (M.unapproved 0 f c) T = .pure (Won g M f c.log, T) := by
    show lawWith _ ((accepts (fun x => call (R := Hashes₃ Γ) (.inl x)) 75 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) T = _
    simp only [accepts, verify, recompute, digest, lawWith_seq, lawWith_call, hash₃, PMF.pure_bind, lawWith_pure]
    rfl
  have last (f) (c : Option (Config (scheme₃ Γ))) (T) (P : Prop) :
      (lawWith (hash₃ g) (c.elim (pure False) fun c => do pure ((← M.unapproved 0 f c) ∧ P)) T).map Prod.fst =
        .pure (∃ c' ∈ c, Won g M f c'.log ∧ P) := by
    cases c <;> simp only [Option.elim_none, Option.elim_some, lawWith_seq, win, PMF.pure_bind, lawWith_pure, PMF.pure_map] <;> simp
  have : (lawWith (hash₃ g) (lateGame M C begun₃ (M.unapproved 0) pass V A) fun _ => none).map Prod.fst = (drawing (deal Γ.ρ)).bind fun x =>
      (lawWith (under (hash₃ g) (shifting M C (begun₃ x))) (A (early V C x)) (none, fun _ => none)).map fun r =>
        ∃ c ∈ r.2.1, Won g M r.1 c.log ∧ pass x.2.1 := by
    rw [lateGame, lawWith_sample_seq, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [lawWith_seq, PMF.map_bind, lawWith_serve, PMF.bind_map]
    exact congrArg _ (funext fun r => last ..)
  rw [this, law_around]
  refine Tied.both _ fun x _ => Coupled.map (Tied.imp (Tied.run (real_late g C Qa Qs Qr hK tame x) _ (.inl ⟨rfl, rfl, rfl, rfl⟩)) fun r r' e => ?_)
  rintro ⟨c, hc, won⟩
  obtain ⟨e₁, ⟨h, -⟩ | ⟨c', w, k, h, h', rel⟩⟩ := e
  · rw [h] at hc; cases hc
  · obtain rfl : c' = c := Option.some_inj.1 (h.symm.trans hc)
    exact ⟨w, h', by rw [← e₁, ← show c'.log = w.log from rel.2.1]; exact won⟩
theorem board_le (n : Numbers) (tame : g.Tame) (hK : ∀ r, 5 ≤ (Γ.row r).K) : let M := model₂ Γ n.Qa n.Qs Qr
    Tied (· → ·) ((lawWith (boardHost C (Γ.ρ.N * n.Qa)) (aroundLate g C n.Qa n.Qs Qr pass V A) ({}, {}, {})).map Prod.fst)
      (fixed g (lateGame M C begun₂ (M.unapproved 0) pass V (extracting' C n Qr A))) := by
  intro M
  have win (f c) : fixed g (M.unapproved 0 f c) = .pure (Won g M f c.log) := by
    show fixed g ((accepts (fun x => call (R := Hashes₂ Γ) (.inl x)) 75 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) = _
    simp only [accepts, verify, recompute, digest, fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
    rfl
  have last (f) (c : Option (Config (scheme₂ Γ))) (P : Prop) :
      fixed g (c.elim (pure False) fun c => do pure ((← M.unapproved 0 f c) ∧ P)) = .pure (∃ c' ∈ c, Won g M f c'.log ∧ P) := by
    cases c <;> simp only [Option.elim_none, Option.elim_some, fixed_bind, win, PMF.pure_bind, fixed_pure] <;> simp
  have : fixed g (lateGame M C begun₂ (M.unapproved 0) pass V (extracting' C n Qr A)) = (drawing (deal Γ.ρ)).bind fun x =>
      (lawWith (under (gameLate g C n.Qa n.Qs Qr x) (carried C n.Qa n.Qs Qr)) (A (early V C x))
        ((none, fresh (0, fun _ => none) {}), none)).map fun r => ∃ c ∈ r.2.2, Won g M r.1 c.log ∧ pass x.2.1 := by
    rw [lateGame, fixed_bind, fixed_sample]
    refine congrArg _ (funext fun x => ?_)
    rw [fixed_bind, Host.fixed_serve, extracting', lawWith_map, lawWith_serve, PMF.bind_map, PMF.bind_map]
    exact congrArg _ (funext fun r => last ..)
  rw [this, law_around]
  refine Tied.both _ fun x _ => Coupled.map (Tied.imp (Tied.run (board_late g C n.Qa n.Qs Qr tame hK x) _
    (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) fun r r' e => ?_)
  rintro ⟨w, hw, won, ok⟩
  obtain ⟨e₁, ⟨h, -⟩ | ⟨w', y, c, h, -, h', rel⟩⟩ := e
  · rw [h] at hw; cases hw
  · obtain rfl : w' = w := Option.some_inj.1 (h.symm.trans hw)
    exact ⟨c, h', e₁ ▸ rel.2.2.2.2.1.won rel.1.corrupt won, ok⟩

/-- **Lemma P gives the reduction to the board under a shifted key.** -/
theorem argues_of (hP : LemmaP) : ArguesLate := by
  intro Γ pass C n Qr V A row sized tame cnt
  obtain ⟨hN, hK⟩ := Hybrid.Count.sized_le row sized
  refine ⟨?_, extracting'_counts C Qr hN hK cnt⟩
  have e : late₃ pass C n Qr V A = (Env.random laws₂).Pr _ :=
    (congrArg (Env.Pr · _) env₃).trans (congrArg (fun p : PMF Prop => (p True).toReal) (law_apart _))
  rw [e, show late₂ pass C n Qr V _ = (Env.random laws₂).Pr _ from congrArg (Env.Pr · _) env₂]
  refine random_le _ _ _ (by unfold proofLoss argumentLoss; positivity) fun g hg => ?_
  have tm : Host.Fixed.Tame g := fun seed l m => tame _ (hg (.inr (.inr (.tossOut seed l m))))
  obtain ⟨c₁, c₂⟩ := aroundLate_calls g C n.Qa n.Qs Qr pass V hN hK cnt
  have a := (real_le g C n.Qa n.Qs Qr pass V A (fun r => five_le _ (sized r)) tm).le
  have b := (board_le g C Qr pass V A n tm fun r => five_le _ (sized r)).le
  have c := hP Γ C (Γ.ρ.N * n.Qa) _ _ _ row sized c₁ c₂
  rw [Env.Pr, Env.Pr, closed_law, shut_map, shut, Host.fixed_serve, Env.law_serve, Env.law] at c
  refine (congrArg (fun p : PMF Prop => (p True).toReal)
    ((fixed_map ..).trans (congrArg (PMF.map Prod.fst) (fixed_apart g _ _)))).le.trans ?_
  refine a.trans (le_trans (le_of_eq ?_) (c.trans (add_le_add_left b _)))
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Eq.symm ?_)
  exact (PMF.bind_map ..).trans (PMF.pure_bind ..)

end Glaze.Game.Generated.Arguing
