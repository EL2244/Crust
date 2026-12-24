import Glaze.Centred.Streams.Proof.Names.Logs
/-! # Counts of calls, and the price of collisions -/
noncomputable section
namespace Glaze.Game.Streams.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host Named Named.Early
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
variable {n : Numbers} {Qr a b : ℕ}
theorem clerk_calls {c : Move (scheme N) → Bool} (h : ∀ x, (c x).toNat ≤ if x.isOracle then a else b) (k x u) :
    (clerk₈ C n Qr k x u).Calls c (if x.isOracle then a else 2 ^ 20 * a + 2 * b) := by
  obtain ⟨w, g⟩ := u
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨l, x⟩
  · exact .map ((Prog.Calls.call _).mono (h _))
  · exact .map (elim_calls (.map (.sample _ _)) fun _ => trivial)
  · refine .ite (.bind_le (a := b) (b := 2 ^ 19 * a + b) ?_ (fun _ => .bind (b := 0) (serve_one (o := Sum.elim c fun _ => false) ?_
      (wrapped_calls (fun r f _ => ?_) (fun x y => ?_) (fun y => ?_) _) _) fun _ => trivial) (by simp [Move.isOracle]; omega)) trivial
    · unfold passing₈
      split
      · exact elim_calls trivial fun _ => .ite (.map ((Prog.Calls.call _).mono (h _))) trivial
      · trivial
    · rintro (y | z) T
      exacts [.map (.call _), elim_calls (.map (.sample _ _)) fun _ => trivial]
    · refine via_one (o := Sum.elim (fun y => c (.oracle (.inl (.inl y)))) fun _ => false) ?_
        ((install_calls (k := a) (j := 0) (fun y => h _) (fun _ => Nat.zero_le _) ..).mono (Nat.add_le_add_left (Nat.zero_le _) _))
      rintro (y | z) <;> exact .call _
    · refine via_one (o := Sum.elim (fun y => c (.oracle (.inl (.inl y)))) fun _ => false) ?_ (outward_calls (fun _ _ => rfl) ..)
      rintro (y | z) <;> exact .call _
    · exact .map ((Prog.Calls.call _).mono ((h _).trans (Nat.le_add_left ..)))
  · trivial
  · exact .ite (.map (.sample _ _)) trivial
theorem unnamed_counted {A : Adversary (scheme₈ N) α} (h : Counted₈ n A) (Qr : ℕ) (x) :
    Law.Calls Move.isOracle (unnamed₈ C n Qr A x) n.unnamed.q ∧ Law.Calls (!·.isOracle) (unnamed₈ C n Qr A x) n.unnamed.qM :=
  ⟨Law.calls_map.2 (Law.calls_mono (served_two (clerk_calls (a := 1) (b := 0) (fun x => by cases x <;> rfl) _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed])),
    Law.calls_map.2 (Law.calls_mono (served_two (clerk_calls (a := 0) (b := 1) (fun x => by cases x <;> rfl) _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed]))⟩

theorem answer_marked (M : Model (scheme₈ N)) (x g) : (M.answer x g).Calls marked (if x.isOracle then 1 else 2) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨l, x⟩
  · exact .map (.call_one _)
  · refine .ite (.sample_bind fun _ => .bind (b := 0) (serve_one (o := Sum.elim marked fun _ => false) ?_
      (.map (wrapped_calls (fun r f _ => ?_) (fun x y => ?_) (fun y => .map (via_free ?_ ..)) _)) _) fun _ => trivial) trivial
    · rintro (y | z) T
      exacts [.map (.call _), .sample _ _]
    · refine via_one (o := marked) ?_ (install_calls (k := 0) (j := 1) (fun y => le_rfl) (fun _ => by simp) ..)
      rintro (y | z); exact .call _; cases z <;> exact .call _
    · refine via_one (o := marked) ?_ (outward_calls (fun _ _ => rfl) ..)
      rintro (y | z); exact .call _; cases z <;> exact .call _
    · rintro (y | ⟨y, e⟩)
      · exact .call _
      · cases y <;> first | exact .call _ | cases e
  · trivial
  · rw [Model.answer]; split; exacts [.map (.sample _ _), trivial]
theorem goal_marked (M : Model (scheme₈ N)) (f g) : (M.unapproved 0 f g).Calls marked 0 :=
  .bind (b := 0) (.bind (b := 0) (via_free (fun _ => .call _) _ 0) fun _ => trivial) fun _ => trivial
theorem game_marked {A : Adversary (scheme₈ N) _} (h : Counted₈ n A) (M : Model (scheme₈ N)) :
    Law.Calls marked (M.game C (M.unapproved 0) A) (n.q + 2 * n.qM) :=
  Hop.calls_le (Hop.calls_add (via_free (fun _ => .call _) _ 0).law fun _ => served_two (answer_marked M) (h _).1 (h _).2 _)
    (fun _ => (goal_marked ..).law) (by omega)
/-- A game with names wins as the game below does, or it finds a collision. -/
theorem pr_le (n : Numbers) {p : Prog (Hash₈ Γ) (Hashes₈ N) Prop} {p' : Prog _ (Hashes₅ N) Prop} (hp : Law.Calls marked p (n.q + 2 * n.qM))
    (tie : Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1) (lawWith (Named.beside (ro (oracles N))) p (fun _ => none, fun _ => none))
      (lawWith (ro (oracles N)) p' fun _ => none)) :
    (Env.random (laws₈ N)).Pr p ≤ (Env.random (oracles N)).Pr p' + nameLoss n := by
  have host : under (ro (oracles N)) (keeps Ora₇.law) = Named.beside (ro (oracles N)) := by
    funext x u
    rcases x with x | x
    · simp only [under, keeps, Named.beside, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · simp only [under, keeps, Named.beside]
      cases e : u.1 x
      · simp only [ro_none _ e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · simp only [ro_some _ e, lawWith_pure, PMF.pure_map]
  have e : (Env.random (laws₈ N)).law p True = mean (lawWith (Named.beside (ro (oracles N))) p (fun _ => none, fun _ => none)) fun r => ind r.1 := by
    have : (Env.random (laws₈ N)).law p = (Env.random (oracles N)).law (aside Ora₇.law p) := by
      refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (oracles N) Ora₇.law p)).symm)
      exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => rfl | .inr _ => rfl)
    rw [this, Env.law_true, ← host]
    exact (mean_pure ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
  have loss : ((n.q + 2 * n.qM : ℕ) : ℝ≥0∞) * ((n.q + 2 * n.qM : ℕ) * (2 ^ 512)⁻¹) = .ofReal (nameLoss n) := by
    rw [← ENNReal.ofReal_toReal (a := _ * _) (by finiteness), nameLoss]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    push_cast; rw [sq, div_eq_mul_inv, mul_assoc]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold nameLoss; positivity) ?_
  rw [e, ← loss, Env.law_true]
  refine (mean_le_add_bad _ (g' := fun r : Prop × Table₇ × _ => ind (r.1 ∧ ¬ Collides r.2.1)) (B := fun r => Collides r.2.1) (fun _ => ind_le_one _)
    fun r _ b => ind_mono fun h => ⟨h, b⟩).trans (add_le_add ?_ (collides_le _ hp _))
  refine (tie _ (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' i => ind_mono fun h => (i h.1).resolve_left h.2).trans (le_of_eq ?_)
  rw [one_mul, add_zero]; exact (mean_pure (fun _ => none) fun s => mean (lawWith (ro (oracles N)) p' s) fun r => ind r.1).symm

end Glaze.Game.Streams.Naming
