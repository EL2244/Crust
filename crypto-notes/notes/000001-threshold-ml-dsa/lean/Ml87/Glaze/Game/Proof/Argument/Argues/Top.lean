import Ml87.Glaze.Game.Proof.Argument.Argues.Ideal
import Ml87.Glaze.Game.Proof.Argument.Argues.Counts
-- A copy of `Glaze.Game.Proof.Argument.Argues.Top` at the constants of ML-DSA-87.
/-! # Lemma P gives the reduction to the board -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) {α : Type}

/-! ## The oracles of the argument, kept apart -/
def apart : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Table₃ Γ → Prog (Hash Γ) (Hashes₂ Γ) (Hashes₃ Γ y × Table₃ Γ)
  | .inl x, T => (·, T) <$> call (R := Hashes₂ Γ) (.inl x)
  | .inr (.inl z), T => (·, T) <$> call (R := Hashes₂ Γ) (.inr z)
  | .inr (.inr z), T => sample (drawn z T)
def glue (u : Table₃ Γ × Tab (Hashes₂ Γ)) : Tab (Hashes₃ Γ) | .inl x => u.2 (.inl x) | .inr (.inl z) => u.2 (.inr z) | .inr (.inr z) => u.1 z
section Glue
variable {_ : DecidableEq (Hash Γ)} {_ : DecidableEq (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ)} {_ : DecidableEq (Ora₃ Γ)} (T U)
theorem glue_hash (x v) : glue (Γ := Γ) (T, update U (.inl x) v) = update (glue (T, U)) (.inl x) v :=
  (eq_update_iff.2 ⟨update_self .., fun y h => by
    rcases y with y | y | y; exacts [update_of_ne (fun e => h (by cases e; rfl)) .., update_of_ne Sum.inr_ne_inl .., rfl]⟩)
theorem glue_typed (z v) : glue (Γ := Γ) (T, update U (.inr z) v) = update (glue (T, U)) (.inr (.inl z)) v :=
  (eq_update_iff.2 ⟨update_self .., fun y h => by
    rcases y with y | y | y; exacts [update_of_ne Sum.inl_ne_inr .., update_of_ne (fun e => h (by cases e; rfl)) .., rfl]⟩)
theorem glue_own (z v) : glue (Γ := Γ) (update T z v, U) = update (glue (T, U)) (.inr (.inr z)) v :=
  (eq_update_iff.2 ⟨update_self .., fun y h => by
    rcases y with y | y | y; exacts [rfl, rfl, update_of_ne (fun e => h (by cases e; rfl)) ..]⟩)
end Glue
def laws₂ : (y : Hash Γ) → PMF (Hashes₂ Γ y) | .inl _ => Common.unif Out | .inr (.inl z) => z.law | .inr (.inr z) => z.law
def laws₃ : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → PMF (Hashes₃ Γ y)
  | .inl x => laws₂ (Γ := Γ) (.inl x) | .inr (.inl z) => laws₂ (.inr z) | .inr (.inr z) => z.law
theorem env₂ : (world₂ Γ).env = Env.random laws₂ := congrArg Env.random (funext fun y => by rcases y with y | y | y <;> rfl)
theorem env₃ : (world₃ Γ).env = Env.random laws₃ := congrArg Env.random (funext fun y => by rcases y with y | (y | y) | y <;> rfl)
theorem law_apart (p : Prog _ (Hashes₃ Γ) α) : (Env.random laws₃).law p = (Env.random laws₂).law (Prod.fst <$> p.serve apart fun _ => none) := by
  have e := lawWith_abs (h := under (τ := Tab (Hashes₂ Γ)) (Env.random laws₂).answer apart) (h' := (Env.random laws₃).answer) glue (fun y ⟨T, U⟩ => by
    rcases y with y | y | y <;> simp only [under, apart, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp, Env.random, drawn, glue]
    · cases U (.inl y) <;> simp only [PMF.map_comp, PMF.pure_map, Function.comp_def, laws₃]
      exact congrArg (PMF.map · _) (funext fun v => congrArg (v, ·) (glue_hash ..))
    · cases U (.inr y) <;> simp only [PMF.map_comp, PMF.pure_map, Function.comp_def, laws₃]
      exact congrArg (PMF.map · _) (funext fun v => congrArg (v, ·) (glue_typed ..))
    · cases T y <;> simp only [PMF.map_comp, PMF.pure_map, Function.comp_def, laws₃]
      exact congrArg (PMF.map · _) (funext fun v => congrArg (v, ·) (glue_own ..))) p (fun _ => none, fun _ => none)
  rw [Env.law_serve, Env.law, Env.law]
  refine (PMF.pure_bind ..).trans (Eq.trans ?_ ((PMF.bind_map ..).trans (PMF.pure_bind ..)).symm)
  rw [show glue (Γ := Γ) (fun _ => none, fun _ => none) = fun _ => none from funext fun y => by rcases y with y | y | y <;> rfl] at e
  exact (congrArg (PMF.map Prod.fst) e).symm.trans (PMF.map_comp ..)
theorem fixed_apart (p : Prog _ (Hashes₃ Γ) α) (T) : fixed g (p.serve apart T) = lawWith (hash₃ g) p T := by
  rw [Host.fixed_serve]; congr 1; funext y T
  rcases y with y | y | y
  exacts [rfl, rfl, fixed_sample ..]

/-! ## The two ends -/
variable (A : Adversary (scheme₃ Γ) (Forgery (types Γ)))
/-- The law of the verdict of the environment under a host of uses. -/
theorem law_around {σ : Type} (H : (x : Ora₃ Γ ⊕ Use Γ) → σ → PMF (Uses Γ x × σ)) (s : σ) :
    (lawWith H (around g C Qa Qs Qr A) s).map Prod.fst = (first Γ).bind fun u =>
      (lawWith (under H (hosting g C Qa Qs Qr)) (A (handed C u)) (.start C u, s)).map fun r => Won g (model₃ Γ Qa Qs Qr) r.1 r.2.1.log := by
  simp only [around, lawWith_sample_seq, PMF.map_bind, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
theorem real_le (tame : g.Tame) : let M := model₃ Γ Qa Qs Qr
    Tied (· → ·) ((lawWith (hash₃ g) (M.game C (M.unapproved 0) A) fun _ => none).map Prod.fst)
      ((lawWith (realHost C (Γ.ρ.N * Qa)) (around g C Qa Qs Qr A) (({}, fun _ => none), fun _ => none)).map Prod.fst) := by
  intro M
  have win (f c T) : lawWith (hash₃ g) (M.unapproved 0 f c) T = .pure (Won g M f c.log, T) := by
    show lawWith _ ((accepts (fun x => call (R := Hashes₃ Γ) (.inl x)) 75 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) T = _
    simp only [accepts, verify, recompute, digest, lawWith_seq, lawWith_call, hash₃, PMF.pure_bind, lawWith_pure]
    rfl
  have : (lawWith (hash₃ g) (M.game C (M.unapproved 0) A) fun _ => none).map Prod.fst = (first Γ).bind fun u =>
      (lawWith (under (hash₃ g) M.answer) (A (handed C u)) (⟨⟨u.1, C.toList.map .corrupt⟩, fun i => (u.2 i, 0, fun _ => none), {}⟩,
        fun _ => none)).map fun r => Won g M r.1 r.2.1.log := by
    simp only [Model.game, Model.play, LawfulMonad.bind_assoc, pure_bind, lawWith_sample_seq, first, PMF.map_bind]
    simp only [lawWith_seq, win, lawWith_serve, PMF.bind_map, PMF.pure_map, PMF.map_bind]
    simp only [bind, pure, PMF.bind_bind, PMF.pure_bind, Function.comp, PMF.pure_map]; rfl
  rw [this, law_around]
  refine Tied.both _ fun u hu => Coupled.map (Tied.imp (Tied.run (real_move g C Qa Qs Qr u.1.1 tame) _
    ⟨Good.start hu, rfl, rfl, rfl, fun l _ => ⟨rfl, fun _ => rfl, fun _ ⟨_, e, _⟩ => nomatch e⟩⟩) fun r r' e => ?_)
  rw [e.1, e.2.2.1]; exact id
theorem board_le (tame : g.Tame) (hK : 0 < Γ.ρ.K) : let M := model₂ Γ Qa Qs Qr
    Tied (· → ·) ((lawWith (boardHost C (Γ.ρ.N * Qa)) (around g C Qa Qs Qr A) ({}, {}, {})).map Prod.fst)
      (fixed g (M.game C (M.unapproved 0) (extracting C Qa Qs Qr A))) := by
  intro M
  have win (f c) : fixed g (M.unapproved 0 f c) = .pure (Won g M f c.log) := by
    show fixed g ((accepts (fun x => call (R := Hashes₂ Γ) (.inl x)) 75 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) = _
    simp only [accepts, verify, recompute, digest, fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
    rfl
  have hand (u : (types Γ).Pub × (Party Γ.ρ → State₂ Γ)) : handed C u =
      (u.1, fun i => (if i ∈ C then some (u.2 i) else none).map (·, 0, fun _ => none)) := by
    unfold handed; congr 1; funext i; split <;> rfl
  have : fixed g (M.game C (M.unapproved 0) (extracting C Qa Qs Qr A)) = (first Γ).bind fun u =>
      (lawWith (under (game₂ g Qa Qs Qr) (extractor C Qa Qs Qr u.1.1)) (A (handed C u))
        ((⟨u.1, []⟩, fun _ => ((u.1.1, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {}), ⟨⟨u.1, C.toList.map .corrupt⟩, u.2, {}⟩)).map
        fun r => Won g M r.1 r.2.2.log := by
    simp only [Model.game, Model.play, LawfulMonad.bind_assoc, pure_bind, fixed_bind, fixed_sample, first, win, Host.fixed_serve, extracting,
      lawWith_map, lawWith_serve, PMF.bind_map, hand]
    simp only [bind, pure, PMF.bind_bind, PMF.pure_bind]; rfl
  rw [this, law_around]
  refine Tied.both _ fun u hu => Coupled.map (Tied.imp (Tied.run (board_move g C u.1.1 Qa Qs Qr tame hK) _
    ⟨Good.start hu, rfl, rfl, rfl, ?_, fun l hl => ⟨?_, nofun⟩⟩) fun r r' e => e.1 ▸ e.2.2.2.2.2.1.won e.2.1.corrupt)
  · have j : joins₂ (plainLog (Run.start C u).log) = [] ∧ answers₂ (plainLog (Run.start C u).log) = [] ∧
        joins₂ (Γ := Γ) ⟨u.1, C.toList.map .corrupt⟩ = [] ∧ answers₂ (Γ := Γ) ⟨u.1, C.toList.map .corrupt⟩ = [] := by
      simp [joins₂, answers₂, plainLog, Run.start]
    exact ⟨rfl, by funext l; simp [Log.Corrupt], by simp [Log.Started, Run.start], by simp [Log.Noted, Run.start],
      ⟨by rw [j.1]; rfl, by rw [j.1]; exact fun _ _ => .rfl, j.2.1⟩, ⟨by rw [j.1, j.2.2.1], by rw [j.1, j.2.2.1]; exact fun _ _ => .rfl,
        by rw [j.2.1, j.2.2.2]⟩⟩
  · obtain ⟨a, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨d, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨K, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
    exact ⟨rfl, rfl, fun _ => rfl, nofun⟩

theorem rows_pos {ρ : Row} (h : ρ ∈ rows) : 0 < ρ.K := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem closed_law (p : Closed α) : (Env.random (R := Nothing) fun e => e.elim).law p = shut p := by
  rw [Env.law_random]
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [lazy, ih]; rfl
  | ask x k ih => exact x.elim
/-- **Lemma P gives the reduction to the board.** -/
theorem argues_of (hP : LemmaP) : Argues := by
  intro Γ C n Qr A row sized tame cnt
  obtain ⟨hN, hK⟩ := Hybrid.Count.rows_le row
  refine ⟨?_, extracting_counts C hN hK cnt _ _ _⟩
  have e : advantage₃ C n Qr A = (Env.random laws₂).Pr _ :=
    (congrArg (Env.Pr · _) env₃).trans (congrArg (fun p : PMF Prop => (p True).toReal) (law_apart _))
  rw [e, show advantage₂ C n Qr _ = (Env.random laws₂).Pr _ from congrArg (Env.Pr · _) env₂]
  refine random_le _ _ _ (by unfold proofLoss argumentLoss; positivity) fun g hg => ?_
  have tm : Fixed.Tame g := fun seed l m => tame _ (hg (.inr (.inr (.tossOut seed l m))))
  obtain ⟨c₁, c₂⟩ := around_calls g C hN hK cnt n.Qa n.Qs Qr
  have a := (real_le g C n.Qa n.Qs Qr A tm).le
  have b := (board_le g C n.Qa n.Qs Qr A tm (rows_pos row)).le
  have c := hP Γ C (Γ.ρ.N * n.Qa) _ _ _ row sized c₁ c₂
  rw [Env.Pr, Env.Pr, closed_law, shut_map, shut, Host.fixed_serve, Env.law_serve, Env.law] at c
  rw [fixed_map, fixed_apart]
  refine a.trans (le_trans (le_of_eq ?_) (c.trans (add_le_add_left b _)))
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Eq.symm ?_)
  exact (PMF.bind_map ..).trans (PMF.pure_bind ..)

end Glaze.Game.Argument.Host
