import Quantum.Lift.Proof.Ladder
/-! # Planting a key against a forger that keeps its state across the message -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Function
variable {W : World} {α β : Type}

theorem reply_later (f g : Vec 6 Fq → Vec 6 Fq) (p : Prog (W.Q ⊕ Vec 6 Fq) (Two W.R fun _ => Vec 6 Fq) α) (u : Vec 6 Fq)
    (K K' : α × Option (Vec 6 Fq) → W.Prog β) (e : ∀ a, K (a, some u) = K' (a, some u)) :
    p.serve (reply f) (some u) >>= K = p.serve (reply g) (some u) >>= K' := by
  induction p with
  | ret a => exact e a
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with y | v
    · exact congrArg (Prog.ask y) (funext ih)
    · exact ih 0
/-- A uniform image drawn ahead is a uniform sum. -/
theorem plant_same (p : Prog (W.Q ⊕ Vec 6 Fq) (Two W.R fun _ => Vec 6 Fq) α) (K : Vec 6 Fq → α → W.Prog β) :
    Ladder.Same (sample (unif _) >>= fun x => p.serve (reply fun _ => x) none >>= fun r => K (x + r.2.getD 0) r.1)
      (sample (unif _) >>= fun t => p.serve (reply (t - ·)) none >>= fun r => K t r.1) := by
  induction p with
  | ret a => exact .right _ fun x => .of_eq (congrArg (K · a) (add_zero x))
  | draw q k ih =>
    exact (Ladder.Same.sample_comm _ (sample q) _).trans (.trans (.right _ ih) (Ladder.Same.sample_comm _ (sample q) _).symm)
  | ask x k ih =>
    rcases x with y | u
    · exact (Ladder.Same.sample_comm _ (call y) _).trans (.trans (.right _ ih) (Ladder.Same.sample_comm _ (call y) _).symm)
    · have := Ladder.Same.sample_map (unif (Vec 6 Fq)) (· - u) fun x =>
        (k x).serve (reply fun _ => x) (some u) >>= fun r => K (x + r.2.getD 0) r.1
      rw [unif_shift] at this
      exact this.trans (.right _ fun t => .of_eq (reply_later _ _ _ u _ _ fun a => congrArg (K · a) (sub_add_cancel t u)))
theorem own_reply {I : Type} {o : W.Q → Bool} (f : I → Vec 6 Fq → Vec 6 Fq)
    (p : Prog (W.Q ⊕ Vec 6 Fq) (Two W.R fun _ => Vec 6 Fq) α) (s : I × Option (Vec 6 Fq)) : Law.Own (Sum.elim o fun _ => false) o
      (fun x (u : I × _) => (fun r : _ × _ => (r.1, u.1, r.2)) <$> reply (f u.1) x u.2) p s 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b s
  | ask x k ih =>
    unfold Law.Own
    split
    · exact fun r => ih r s
    · rename_i hx
      rcases x with y | v
      · exact ⟨by simpa using hx, fun r => (ih r s).mono (Nat.zero_le _)⟩
      · obtain ⟨i, _ | u⟩ := s <;> exact ih _ _
theorem plantingQuantum : PlantingQuantum := by
  refine fun W ω => ⟨fun B χ => ?_, fun A o enc q d h k hk c => ?_⟩
  · have e : W.env.Pr (do let a ← W.matrix; B.run ω a (← sample (unif _))) =
        W.env.Pr (do let a ← W.matrix; toMlwe W true ω B.plant a (← sample (unif _))) :=
      Ladder.Same.pr (.right _ fun a => (plant_same (B a) fun t r => accepts W.hash ω (.of a t) r.1 r.2).trans
        (.right _ fun t => .of_eq (Law.map_bind Prod.fst ((B a).serve (reply (t - ·)) none)
          fun r => accepts W.hash ω (.of a t) r.1 r.2).symm)) _
    refine ⟨fun hW => ?_, ?_⟩
    · have := uniform_le hW true ω B.plant
      simp only [onReal, World.Pr, World.mlwe, lwe]; linarith
    · rw [nma_eq]; simp only [onReal, World.Pr, World.mlwe65, World.mlwe, lwe]; linarith
  · intro ok
    have all {β : Type} (f : (Rho × Mat) × Vec 6 Fq → Vec 6 Fq → Vec 6 Fq)
        (last : Bytes × Sig → ((Rho × Mat) × Vec 6 Fq) × Option (Vec 6 Fq) → W.Prog β) (n) (hl : ∀ r s, Law.Calls o (last r s) n)
        {F : Planted W → _ → W.Prog β} (e : ∀ p j, F p j = (p j.1).serve (reply (f j)) none >>= fun r => last r.1 (j, r.2)) :
        Lifts F A o ok q d (h + n) := by
      have := lifts_served (code := fun y => enc (.inl y)) ⟨c.1, fun i => (c.2 i).mono (fun _ => .inl) le_rfl le_rfl le_rfl⟩
        pure Prod.fst (fun j => reply (f j)) none last (fun _ => trivial) (by
          rintro k (y | v) s hx
          · exact .inr ⟨y, id, hx, rfl, fun _ => rfl⟩
          · simp at hx) (fun j => own_reply f _ _) hl e
      rwa [zero_add] at this
    exact ⟨all (fun j _ => j.2) (fun r s => accepts W.hash ω (.of s.1.1 (s.1.2 + s.2.getD 0)) r.1 r.2) _
      (fun _ _ => law_calls (calls_accepts _ _ _ hk _)) fun _ _ => rfl,
      all (fun j => (j.2 - ·)) (fun r _ => pure r) 0 (fun _ _ => trivial) fun _ _ => rfl⟩
end Quantum.Lifting
