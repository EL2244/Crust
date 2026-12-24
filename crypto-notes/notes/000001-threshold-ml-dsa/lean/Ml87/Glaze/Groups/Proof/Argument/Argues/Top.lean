import Ml87.Glaze.Groups.Proof.Argument.Argues.Hosts
import Ml87.Glaze.Groups.Proof.Argument.Argues.Counts
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Argues.Top` for keys on small groups.
/-! # Lemma A3 gives the reduction to the board -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) {α : Type}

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
  rw [Argument.Host.fixed_serve]; congr 1; funext y T
  rcases y with y | y | y
  exacts [rfl, rfl, fixed_sample ..]

/-! ## The two ends -/
/-- Two hosts that are tied until a flag of the first is up. -/
theorem run_or {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Up : σ → Prop}
    (stays : ∀ x s, Up s → ∀ r ∈ (h x s).support, Up r.2) (step : ∀ x s t, Inv s t → Tied (fun r r' => Up r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t))
    (p : Prog Q R α) {s t} (hs : Inv s t) : Tied (fun r r' => Up r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih => exact Tied.both l fun b _ => ih b hs
  | ask x k ih =>
    refine Tied.seq (step x s t hs) fun r r' c => c.elim (fun up F F' _ le => ?_) fun c => ?_
    · simpa using mean_le _ fun a ha => le_mean _ fun b _ => le a b (.inl (lawWith_inv stays _ up a ha))
    · have := ih r.1 c.2
      rwa [c.1] at this ⊢
theorem dead_stays {σ : Type} (H : (x : Ora₃ Γ ⊕ Use Γ) → σ → PMF (Uses Γ x × σ)) (x : Move (scheme₃ Γ S)) (v : Play S × σ) (h : v.1.dead) :
    ∀ r ∈ (under H (hosting g C Qa Qs) x v).support, r.2.1.dead := fun r hr => by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine lawWith_leaves (P := fun y : x.Reply × Play S => y.2.dead) ?_ _ z hz
  clear hr hz z
  cases x with
  | oracle y => rcases y with y | y | y; exacts [h, h, fun _ => h]
  | corrupt i => exact h
  | ideal c x => rw [hosting]; split; exacts [fun _ => h, h]
  | step i run x => rw [hosting]; split; exacts [leaves_seq fun _ => .inl h, h]
variable (A : Adversary (scheme₃ Γ S) (Forgery (types Γ))) {f : S.State → Sid → Option (Order Γ)} {R : ℝ}
/-- The law of the verdict of the environment under a host of uses. -/
theorem law_around {σ : Type} (H : (x : Ora₃ Γ ⊕ Use Γ) → σ → PMF (Uses Γ x × σ)) (s : σ) :
    (lawWith H (around g C Qa Qs A) s).map Prod.fst = (first S).bind fun u =>
      (lawWith (under H (hosting g C Qa Qs)) (A (handed C u)) (.start C u, s)).map fun r => Won g (model₃ Γ S Qa Qs) r.1 r.2.1.log ∧ ¬ r.2.1.dead := by
  simp only [around, lawWith_sample_seq, PMF.map_bind, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
theorem real_le (base : Base g C f) (sound : Γ.Sound R) : let M := model₃ Γ S Qa Qs
    Tied (· → ·) ((lawWith (hash₃ g) (M.game C (M.unapproved 0) A) fun _ => none).map Prod.fst)
      ((lawWith (realHost C (Γ.ρ.N * Qa)) (around g C Qa Qs A) (({}, fun _ => none), fun _ => none)).map Prod.fst) := by
  intro M
  have win (f c T) : lawWith (hash₃ g) (M.unapproved 0 f c) T = .pure (Won g M f c.log, T) := by
    show lawWith _ ((accepts (fun x => call (R := Hashes₃ Γ) (.inl x)) 75 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) T = _
    simp only [accepts, verify, recompute, digest, lawWith_seq, lawWith_call, hash₃, PMF.pure_bind, lawWith_pure]
    rfl
  have : (lawWith (hash₃ g) (M.game C (M.unapproved 0) A) fun _ => none).map Prod.fst = (first S).bind fun u =>
      (lawWith (under (hash₃ g) M.answer) (A (handed C u)) (⟨⟨u.1.1, C.toList.map .corrupt⟩, fun i => ((u.1.2 i, fun _ => none), 0, fun _ => none), u.2⟩,
        fun _ => none)).map fun r => Won g M r.1 r.2.1.log := by
    simp only [Model.game, Model.play, dealing, LawfulMonad.bind_assoc, pure_bind, lawWith_sample_seq, first, PMF.map_bind]
    simp only [lawWith_seq, win, lawWith_serve, PMF.bind_map, PMF.pure_map, PMF.map_bind]
    simp only [bind, pure, PMF.bind_bind, PMF.pure_bind, Function.comp, PMF.pure_map]; rfl
  rw [this, law_around]
  refine Tied.both _ fun u hu => Coupled.map (Tied.imp (Tied.run (real_move g C Qa Qs u.1.1.1 f base) _
    ⟨Good.start sound hu, id, rfl, rfl, rfl, fun l _ => ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩⟩) fun r r' e => ?_)
  rw [e.1, e.2.2.2.1]; exact fun w => ⟨w, e.2.2.1⟩
theorem board_le (moves : ∀ k, BoardMoves g S C Qa Qs k f) (sound : Γ.Sound R) : let M := model₂ Γ realTest S Qa Qs
    Tied (· → ·) ((lawWith (boardHost C (Γ.ρ.N * Qa)) (around g C Qa Qs A) ({}, {}, {})).map Prod.fst)
      (fixed g (M.game C (M.unapproved 0) (extracting C Qa Qs A))) := by
  intro M
  have win (f c) : fixed g (M.unapproved 0 f c) = .pure (Won g M f c.log) := by
    show fixed g ((accepts (fun x => call (R := Hashes₂ Γ) (.inl x)) 75 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) = _
    simp only [accepts, verify, recompute, digest, KeyOnly.fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
    rfl
  have hand (u : Start S) : handed C u = (u.1.1, fun i => (if i ∈ C then some (u.1.2 i, fun _ => none) else none).map (·, 0, fun _ => none)) := by
    unfold handed; congr 1; funext i; split <;> rfl
  have : fixed g (M.game C (M.unapproved 0) (extracting C Qa Qs A)) = (first S).bind fun u =>
      (lawWith (under (game₂ g Qa Qs) (extractor C Qa Qs u.1.1.1)) (A (handed C u))
        ((⟨u.1.1, []⟩, fun _ => ((u.1.1.1, {}, { key := ⟨0, 0, 0⟩, pair := 0 }), fun _ => none), {}),
          ⟨⟨u.1.1, C.toList.map .corrupt⟩, fun i => (u.1.2 i, fun _ => none), u.2, {}⟩)).map fun r => Won g M r.1 r.2.2.log := by
    simp only [Model.game, Model.play, dealing, LawfulMonad.bind_assoc, pure_bind, KeyOnly.fixed_bind, fixed_sample, first, win, Argument.Host.fixed_serve, extracting,
      lawWith_map, lawWith_serve, PMF.bind_map, hand]
    simp only [bind, pure, PMF.bind_bind, PMF.pure_bind]; rfl
  rw [this, law_around]
  refine Tied.both _ fun u hu => Coupled.map (Tied.imp (run_or (Up := fun v : Play S × _ => v.1.dead) (dead_stays g C Qa Qs _) (moves u.1.1.1) _
    ⟨Good.start sound hu, rfl, rfl, rfl, ?_, fun l hl => ⟨?_, nofun⟩⟩) fun r r' e w => e.elim (absurd · w.2) fun e => e.1 ▸ e.2.2.2.2.2.1.won e.2.1.corrupt w.1)
  · have j : joins₂ (plainLog (Play.start C u).log) = [] ∧ answers₂ (plainLog (Play.start C u).log) = [] ∧
        joins₂ (τ := realTest) (S := S) ⟨u.1.1, C.toList.map .corrupt⟩ = [] ∧ answers₂ (τ := realTest) (S := S) ⟨u.1.1, C.toList.map .corrupt⟩ = [] := by
      simp [joins₂, answers₂, plainLog, Play.start]
    exact ⟨rfl, by funext l; simp [Log.Corrupt], by simp [Log.Started, Play.start], by simp [Log.Noted, Play.start], ⟨j.1, j.2.1⟩, j.1.trans j.2.2.1.symm,
      j.2.1.trans j.2.2.2.symm⟩
  · obtain ⟨a, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨d, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨K, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨z, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
    exact ⟨rfl, rfl, fun _ => rfl⟩

theorem two_le : ∀ L ∈ lines, 2 ≤ L.K := by decide +kernel
theorem closed_law (p : Closed α) : (Env.random (R := Nothing) fun e => e.elim).law p = shut p := by
  rw [Env.law_random]
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [lazy, ih]; rfl
  | ask x k ih => exact x.elim
/-- **Lemma A3 gives the reduction to the board**, once each move keeps the relation. -/
theorem argues_of_moves (moves : ∀ (Γ : Setting) (S : Session Γ) g C Qa Qs k f, Base g C f → S.late = false → BoardMoves g S C Qa Qs k f) (hA : LemmaA3) : Argues := by
  intro Γ S C n A row sound tame late ⟨f, net, own, take⟩ cnt
  refine ⟨?_, extracting_counts C row cnt _ _⟩
  have e : advantage₃ n C A = (Env.random laws₂).Pr _ := (congrArg (Env.Pr · _) env₃).trans (congrArg (fun p : PMF Prop => (p True).toReal) (law_apart _))
  rw [e, show advantage₂ n C _ = (Env.random laws₂).Pr _ from congrArg (Env.Pr · _) env₂]
  refine random_le _ _ _ (by unfold proofLoss argumentLoss; positivity) fun g hg => ?_
  have base : Base g C f := ⟨fun seed l b => tame _ (hg (.inr (.inr (.turn seed l b)))), fun B => two_le _ (row.2 _), fun B => Hybrid.K_le row _, Hybrid.N_le row,
    net _, own _, fun i id T B z h => take _ i id T B z h⟩
  obtain ⟨c₁, c₂⟩ := around_calls g C row cnt n.Qa n.Qs
  have a := (real_le g C n.Qa n.Qs A base sound).le
  have b := (board_le g C n.Qa n.Qs A (fun k => moves Γ S g C _ _ k f base late) sound).le
  have c := hA Γ C (Γ.ρ.N * n.Qa) _ _ _ row c₁ c₂
  rw [Env.Pr, Env.Pr, closed_law, shut_map, shut, Argument.Host.fixed_serve, Env.law_serve, Env.law] at c
  rw [KeyOnly.fixed_map, fixed_apart]
  refine a.trans (le_trans (le_of_eq ?_) (c.trans (add_le_add_left b _)))
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Eq.symm ?_)
  exact (PMF.bind_map ..).trans (PMF.pure_bind ..)

end Glaze.Game.Joined.Arguing
