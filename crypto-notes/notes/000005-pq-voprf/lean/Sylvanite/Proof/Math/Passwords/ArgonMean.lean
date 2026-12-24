import Sylvanite.Spec.Passwords.ArgonFixed
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Passwords.Refine
/-! The game with a lazily sampled Argon2id is the mean of the games with a fixed function. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Sylvanite.Comp
variable {Leak G α K St SK ω ω' τ Q' : Type} {R' : Q' → Type} {RG : G → Type} {M : Model Bytes H}

section
variable (g : Game G RG α) (W : ∀ q : Call K St SK, ω → PMF (q.Ans × ω))
  (U : ∀ q : M.E ⊕ Bytes, ω → PMF (SumR M.RE H q × ω)) (lk : ω → List Leak)

noncomputable def genStep : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit), g.σ K St SK × ω →
    PMF (SumR (SumR M.RE H) (SumR RG fun _ => List Leak) q × g.σ K St SK × ω)
  | .inl q, s => (U q s.2).map fun o => (o.1, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, o.2)
  | .inr (.inl q), s => ((g.step q s.1).run W s.2).map fun o => (o.1.1, o.1.2, o.2)
  | .inr (.inr _), s => PMF.pure (lk s.2, s)

/-- The game in a world with state `ω`. -/
noncomputable def gen (A : Adv M Leak G RG α) (w : ω) : PMF Bool :=
  (g.init.run W w).bind fun o => (A.run (genStep g W U lk) o).map fun r => g.judge r.1 r.2.1
end

theorem gen_congr (g : Game G RG α) {W W' U U'} {lk : ω → List Leak} {lk' : ω' → List Leak} (Φ : ω → ω' → Prop)
    (hW : ∀ (q : Call K St SK) w w', Φ w w' → Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 (W q w) (W' q w'))
    (hU : ∀ q w w', Φ w w' → Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 (U q w) (U' q w'))
    (hl : ∀ w w', Φ w w' → lk w = lk' w') (A : Adv M Leak G RG α) {w w'} (h : Φ w w') :
    gen g W U lk A w = gen g W' U' lk' A w' := by
  suffices l : Lift Eq 0 (gen g W U lk A w) (gen g W' U' lk' A w') by
    simpa [PMF.map_id] using Final.Lift.eq_of l (u := id) (v := id) fun _ _ e => e
  refine Final.Lift.bind0 (run_lift_zero Φ hW g.init h) ?_
  rintro ⟨s, w⟩ - ⟨_, w'⟩ ⟨rfl, h⟩
  refine Lift.map_iff ((run_lift_zero (fun x y => x.1 = y.1 ∧ Φ x.2 y.2) ?_ A ⟨rfl, h⟩).mono ?_ le_rfl)
  · rintro (q | q | q) ⟨s, w⟩ ⟨_, w'⟩ ⟨rfl, h⟩
    · exact Lift.map_iff ((hU q w w' h).mono (fun _ _ e => ⟨e.1, rfl, e.2⟩) le_rfl)
    · exact Lift.map_iff ((run_lift_zero Φ hW _ h).mono (fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩) le_rfl)
    · exact Lift.pure ⟨hl _ _ h, rfl, h⟩
  · rintro ⟨a, s, w⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -⟩; rfl

/-- Passes a query on and keeps the first part of the state. -/
noncomputable def beside {Q : Type} {R : Q → Type} (U : ∀ q, ω → PMF (R q × ω)) (q : Q) (x : τ × ω) : PMF (R q × τ × ω) :=
  (U q x.2).map fun o => (o.1, x.1, o.2)

theorem play_gen (g : Game G RG α) (S : Scheme Bytes H Leak) (hard) (A : Adv M Leak G RG α) :
    g.play S hard A = M.init.bind fun m =>
      gen g (compose (world S hard) fun q => M.step (.inr q)) (beside M.step) Prod.fst A ([], m) := by
  refine congrArg _ (funext fun m => ?_)
  simp only [gen, run_bind, run_hon, run_sim, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun ⟨s, l, m⟩ => ?_)
  refine Final.Lift.eq_of (run_lift_zero (fun x y => x.1.1 = y.1 ∧ (x.1.2, x.2) = y.2) ?_ A ⟨rfl, rfl⟩) ?_
  · rintro (q | q | q) ⟨⟨s, l⟩, m⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ <;>
      simp only [compose, genStep, beside, run_map, run_ask, run_hon, run_sim, PMF.map_comp]
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact Lift.map_left (Lift.pure ⟨rfl, rfl, rfl⟩)
  · rintro ⟨a, ⟨s, l⟩, m⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -⟩; rfl

theorem gen_stretched (g : Game G RG α) (W : ∀ q : Call K St SK, ω → PMF (q.Ans × ω)) (U) (lk : ω → List Leak)
    (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) (w) :
    gen g.stretched W U lk A w = gen g.exposed (compose withArgon W) (beside U) (fun x => lk x.2) A ([], w) := by
  simp only [gen, Game.stretched, Game.exposed, run_sim, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ⟨s, t, w⟩ => ?_)
  refine Final.Lift.eq_of (run_lift_zero (fun x y => x.1.1 = y.1 ∧ (x.1.2, x.2) = y.2) ?_ A ⟨rfl, rfl⟩) ?_
  · rintro (q | (q | q) | q) ⟨⟨s, l⟩, m⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ <;>
      simp only [compose, genStep, beside, run_map, run_ask, run_sim, PMF.map_comp, withArgon]
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact Lift.pure ⟨rfl, rfl, rfl⟩
  · rintro ⟨a, ⟨s, l⟩, m⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -⟩; rfl

section
variable (g : Game G RG α) (W : ∀ q : Call K St SK, ω → Comp Q' R' (q.Ans × ω))
  (U : ∀ q : M.E ⊕ Bytes, ω → Comp Q' R' (SumR M.RE H q × ω)) (lk : ω → List Leak)

/-- `gen` as a program over another oracle. -/
noncomputable def genC (A : Adv M Leak G RG α) (w : ω) : Comp Q' R' Bool := do
  let o ← g.init.sim W w
  (fun r => g.judge r.1 r.2.1) <$> A.sim (R := SumR (SumR M.RE H) (SumR RG fun _ => List Leak)) (fun
    | .inl q, s => (fun o => (o.1, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, o.2)) <$> U q s.2
    | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim W s.2
    | .inr (.inr _), s => .pure (lk s.2, s)) o

theorem run_genC (k : ∀ q, τ → PMF (R' q × τ)) (A : Adv M Leak G RG α) (w t) :
    ((genC g W U lk A w).run k t).map Prod.fst = gen g (compose W k) (compose U k) (fun x => lk x.1) A (w, t) := by
  simp only [gen, genC, run_bind, run_sim, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun ⟨s, w, t⟩ => ?_)
  refine Final.Lift.eq_of (run_lift_zero (fun x y => x.1.1 = y.1 ∧ (x.1.2, x.2) = y.2) ?_ A ⟨rfl, rfl⟩) ?_
  · rintro (q | q | q) ⟨⟨s, l⟩, m⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ <;>
      simp only [compose, genStep, run_map, run_sim, PMF.map_comp]
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact Lift.map_left (Lift.pure ⟨rfl, rfl, rfl⟩)
  · rintro ⟨a, ⟨s, l⟩, m⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -⟩; rfl
end

variable (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

/-- The world in which only Argon2id is left to answer. -/
noncomputable def asking : ∀ q : Call S.CK S.St S.SK, List Leak × M.σ → Comp Arg HardOut (q.Ans × List Leak × M.σ)
  | .hard c salt y, x => (fun v => (v.toList, x)) <$> Comp.ask (R := HardOut) (c, salt, y)
  | q, x => coin (compose (world S hard) (fun q => M.step (.inr q)) q x)

def listed (L : Log Arg HardOut) : ArgTable := L.map fun e => ⟨e.1, e.2.toList⟩

theorem get_listed (L : Log Arg HardOut) (a) : (listed L).get a = (L.get a).map List.Vector.toList := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨b, v⟩ := e
    by_cases h : b = a
    · subst h; simp [listed]
    · rw [listed, List.map_cons, Log.get_cons_ne (Ne.symm h), Log.get_cons_ne (Ne.symm h)]; exact ih

theorem Game.mean_exposed (g : Game G RG α) (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) (b : Bool) :
    mean (R := HardOut) (fun F => g.exposed.play S (hardOf F) A b) = g.stretched.play S hard A b := by
  let P : Comp Arg HardOut Bool := coin M.init >>= fun m =>
    genC g.exposed (asking S hard) (fun q x => coin (beside M.step q x)) Prod.fst A ([], m)
  have e₁ (F) : P.eval F = g.exposed.play S (hardOf F) A := by
    rw [← PMF.map_id (P.eval F), show id = Prod.fst ∘ fun a : Bool => (a, ()) from rfl, ← PMF.map_comp, ← eval_eq_run,
      play_gen, run_bind, run_coin, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun m => (run_genC ..).trans (gen_congr _ (fun x y => x.1 = y) ?_ ?_ ?_ A rfl))
    · rintro q ⟨x, _⟩ _ rfl
      rcases q with _ | _ | _ | _ <;> simp only [asking, compose, world, run_map, run_ask, run_coin, PMF.map_comp]
      case hard => exact Lift.map_iff (Lift.pure ⟨rfl, rfl⟩)
      all_goals exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl⟩
    · rintro q ⟨x, _⟩ _ rfl
      simp only [compose, run_coin, PMF.map_comp]
      exact Lift.map_left (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)
    · rintro _ _ rfl; rfl
  have e₂ : out (unif HardOut) P [] = g.stretched.play S hard A := by
    rw [out, play_gen, run_bind, run_coin, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun m => (run_genC ..).trans (.trans
      (gen_congr _ (fun x y => (listed x.2, x.1) = y) ?_ ?_ ?_ A rfl) (gen_stretched ..).symm))
    · rintro q ⟨x, L⟩ _ rfl
      rcases q with _ | _ | ⟨c, s, y⟩ | _ <;>
        simp only [asking, compose, withArgon, argon, run_map, run_ask, run_coin, PMF.map_comp]
      case hard =>
        simp only [ro, get_listed]
        rcases L.get (c, s, y) with _ | v
        · simp only [Option.map_none, bytes, PMF.map_comp]
          exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl⟩
        · exact Lift.map_iff (Lift.pure ⟨rfl, rfl⟩)
      all_goals exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl⟩
    · rintro q ⟨x, L⟩ _ rfl
      simp only [compose, beside, run_coin, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl⟩
    · rintro _ _ rfl; rfl
  have := mean_eval P (· = b)
  simpa only [e₁, e₂, Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] using this

end Sylvanite.Pw
