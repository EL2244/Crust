import MoulinCores.Witness.Wire.Signs
import MoulinCores.Witness.JoinedPlay
import MoulinCores.Witness.Joined
import MoulinCores.Witness.Rate
import MoulinCores.Proof.Follow.Whole
import MoulinCores.Proof.Sampled.Game

/-! # An honest run signs on messages, with noise from the chains -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Common.KeyOnly Finset Function Classical Joined
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type}

/-- The honest run on messages from key generation on, as in `Wire.gameShown` with no corrupt party, gives a signature. -/
def signsSampled (ν : Vec 5 Short → PMF Pair) (C' : Finset p.Party) (N : Counts) (v : Choices p) (named : ℕ → R.Holds) (marks : R.Marks)
    (msg : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law ((onMessages v named marks (msg key.pub)).serve (Second.hostOf (moveWith ν ∅ C' N key)) ({}, {}, 0))
  pure (r.1 ≠ none)

namespace Moved
open Run
theorem hashes (μ) {A : Adversary p α} (h : Hashes A) : MoulinCores.moving μ A = A := by
  rw [Sampled.moving_eq]
  induction A with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun r => ih r (h r))
    · exact h.elim
theorem fine_moving (μ) {c a₀} {Good : α → Prop} {A : Adversary p α} (h : Fine c a₀ Good A) : Fine c a₀ Good (MoulinCores.moving μ A) := by
  rw [Sampled.moving_eq]
  induction A with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    by_cases e : Sampled.Enters x
    · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact e.elim
      cases x with
      | enter i j E δ =>
        rcases h with h | h
        · exact fun u => .inl ⟨trivial, fun r => ⟨rfl, ih r (h.2 r).2⟩⟩
        · exact h.1.elim
      | _ => exact e.elim
    · have : (Prog.ask (.inr x) k : Adversary p α).via (Sampled.relay μ) = .ask (.inr x) fun r => (k r).via (Sampled.relay μ) := by
        show Sampled.relay μ (.inr x) >>= _ = _
        rw [Sampled.relay_eq μ e]; rfl
      rw [this]
      rcases h with h | h
      · exact .inl ⟨h.1, fun r => ⟨congrArg _ (h.2 r).1, ih r (h.2 r).2⟩⟩
      · have same (r) : (k r).via (Sampled.relay μ) = k r := (Sampled.moving_eq μ _).symm.trans (hashes μ (h.2.1 r))
        rw [funext same]; exact .inr h

/-- The moves pass through the clerk. -/
theorem clerk_moving (μ) (c named marks) (A : Adversary p α) (T : Tally R) :
    Wire.moving μ (Prod.fst <$> A.serve (clerk c named marks) T) = Prod.fst <$> (MoulinCores.moving μ A).serve (clerk c named marks) T := by
  rw [Second.moving_eq, Sampled.moving_eq, via_map, via_serve, serve_via]
  refine congrArg (fun g => Prod.fst <$> Prog.serve g A T) (funext₂ fun x T => ?_)
  rcases x with z | x
  · simp only [clerk, play, via_map, via_call, Second.relay, Sampled.relay, serve_call]
  by_cases e : Sampled.Enters x
  · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact e.elim
    cases x with
    | enter i j E δ =>
      simp only [clerk, play, via_map, via_call, Second.relay, Sampled.relay, serve_seq, serve_sample, serve_call, bind_map_left, _root_.map_bind]
      rfl
    | _ => exact e.elim
  · rw [Sampled.relay_eq μ e, serve_call]
    rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try (simp only [clerk, play, via_map, via_call]; rfl)
    cases x with
    | enter i j E δ => exact (e trivial).elim
    | ask i => simp only [clerk, takeOff, play, via_map, via_bind, via_each, via_call, via_pure]; rfl
    | _ => simp only [clerk, play, via_map, via_call]; rfl

variable (C' : Finset p.Party) (N : Counts) {ε : ℝ}
/-- Beside random oracles, a program that the clerk can serve has a result on messages at least as often as on the ideal steps. -/
theorem random (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f) (hN : 1 ≤ N.tests) (c named marks) (A : Key → Adversary p (Option α))
    (hA : ∀ key, Fine c (2, 0) (· ≠ none) (A key)) :
    Pr (sample (ideal Stock.key) >>= fun key => (around ∅ N (A key)).serve (keeper key) {} >>= fun r => pure (r.1.1 ≠ none)) ≤
    Pr (sample (ideal Stock.key) >>= fun key => aside Table.law (played C' N key (Prod.fst <$> (A key).serve (clerk (R := R) c named marks) {})) >>=
      fun r => pure (r.1 ≠ none)) := by
  have no {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : lazy ν (pure False) (fun _ => none) True = 0 :=
    PMF.pure_apply_of_ne _ _ (by simp)
  have no' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : fixed g (pure False) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  let run (key : Key) := (around ∅ N (A key)).serve (keeper key) {}
  let c (key : Key) := played C' N key (Prod.fst <$> (A key).serve (clerk (R := R) c named marks) {})
  have joint (H g key) : Joint (fun r r' => r.1.1 ≠ none → r'.1 = r.1.1) (fixed H (run key)) (fixed (oracles H g) (c key)) := by
    rw [show run key = _ from rfl, fixed_keeper, show around ∅ N (A key) = (A key).serve (signersHost N) {} by unfold around; congr 1,
      lawWith_serve, show c key = _ from rfl, played_eq]
    exact .map _ _ ((joint_runs (hA key) ok hR hC hN).mono fun _ _ h => h.1)
  have h := Whole.lift (fun _ : Bytes => unif Out) (sample (ideal Stock.key) >>= fun key => run key >>= fun r => pure (r.1.1 ≠ none))
    (sample (ideal Stock.key) >>= fun key => aside Table.law (c key) >>= fun r => pure (r.1 ≠ none)) (pure False) (pure False) 1 0 fun H => by
    simp only [no', add_zero, one_mul, Threshold.Witness.fixed_bind, ← mean_ind_true, mean_bind]
    refine mean_mono _ fun key _ => ?_
    have := Whole.lift Table.law (sample ((fixed H (run key)).map (·.1.1 ≠ none))) ((·.1 ≠ none) <$> Run.onTables H (c key))
      (pure False) (pure False) 1 0 fun g => by
      simp only [no', add_zero, one_mul, Threshold.Witness.fixed_map, Run.fixed_onTables]
      rw [show fixed g (sample _) = _ from PMF.bind_pure _, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map, mean_ind, mean_ind]
      exact (joint H g key).event fun _ _ a e => (a e).symm ▸ e
    simp only [no, add_zero, one_mul] at this
    rw [show lazy Table.law (sample _) _ = _ from PMF.bind_pure _, show (·.1 ≠ none) <$> Run.onTables H (c key) = Run.onTables H ((·.1 ≠ none) <$> c key) from
      (via_map ..).symm, ← Run.fixed_keeps, serve_map, Functor.map_map, Threshold.Witness.fixed_map, ← mean_ind_true, ← mean_ind_true, mean_map,
      mean_map] at this
    simp only [aside, Threshold.Witness.fixed_map, mean_map]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)) (this.trans (le_of_eq (mean_congr _ fun _ _ => (mean_pure ..).symm)))
  simp only [no, add_zero, one_mul] at h
  simp only [← Common.law_eq_lazy] at h
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h

theorem quiet (ν) (key : Key) {β : Type} (c : Code p β) (h : Sampled.Asks (¬ Sampled.IsEntry ·) c) (V : Vault p) :
    c.serve (sampling call ν key) V = c.serve (keeper key) V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b) V)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun r => ih r (h r) V)
    · show (sample (Vault.sampled ν key x V) >>= fun r => (k r.1).serve _ r.2) = sample (Vault.answer key x V) >>= fun r => (k r.1).serve _ r.2
      rw [Sampled.sampled_eq ν key h.1]
      exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)

/-- On the ideal steps, the sampler against a drawn move and the exact draw. -/
theorem below_steps {ν : Vec 5 Short → PMF Pair} {μ : PMF (Vec 5 ℝ)} {F : ℝ≥0∞} (key : Key) (ok : p.Ok)
    (h : ∀ a, RatioLe F (ν a) (μ.bind (p.noise a))) (A : Adversary p α) : Below (F ^ (N.tries * p.T))
    ((around ∅ N A).serve (sampling call ν key) {}) ((around ∅ N (MoulinCores.moving μ A)).serve (keeper key) {}) := by
  rw [Sampled.around_eq, Sampled.around_eq, Sampled.moving_eq, serve_via, serve_serve_pair, serve_serve_pair, ← left_first]
  refine Below.map (below_serve (h 0).one_le (fun s : Book p × Vault p => Tidy s.1) (fun s => left N s.1) (fun x s t => ?_) A ({}, {}) Tidy.first) _
  obtain ⟨B, V⟩ := s
  rcases x with z | x
  · exact .inl ⟨rfl, fun _ => ⟨t, le_rfl⟩⟩
  by_cases e : Sampled.Enters x
  · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact e.elim
    cases x with
    | enter i j E δ =>
      have r : ((Sampled.relay μ (.inr (.act n (.enter i j E δ)))).serve (Sampled.signing ∅ N) B).serve (keeper key) V =
          sample μ >>= fun u => (Book.step ∅ N (.act n (.enter i j E u)) B).serve (keeper key) V := by
        simp only [Sampled.relay, serve_seq, serve_sample, serve_call, bind_map_left, Sampled.signing]
      rw [r]
      rcases entry_cases (C := ∅) (N := N) (hash := call) (g := keeper key) h n i j E δ t V (fun _ => rfl) with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inr (.inl ⟨a.map _, .map b⟩)
      · exact .inr (.inr ⟨a.map _, .map b⟩)
    | _ => exact e.elim
  · rw [Sampled.relay_eq μ e, serve_call]
    exact .inl ⟨congrArg _ (quiet ν key _ ((Sampled.asks_step ∅ N ok x B).mono fun y h (en : Sampled.IsEntry y) => e (h.2 en)) V),
      .map ((leaves_step ok t x).serve _ _)⟩

theorem pr_not {β : Type} (c : P β) (E : β → Prop) : Pr (c >>= fun r => pure (¬ E r)) = 1 - Pr (c >>= fun r => pure (E r)) := by
  have e (E : β → Prop) : Pr (c >>= fun r => pure (E r)) = (mean (law c fun _ => none) fun r => ind (E r)).toReal := by
    rw [Pr, ← mean_ind_true]
    simp only [law_eq_lazy, lazy_eq_lawWith, mean_map]
    exact congrArg _ ((mean_lawWith_seq ..).trans (mean_congr _ fun _ _ => mean_pure _ _))
  have s : mean (law c fun _ => none) (fun r => ind (¬ E r)) + mean (law c fun _ => none) (fun r => ind (E r)) = 1 := by
    rw [← mean_add, mean_congr (g' := fun _ => 1) _ fun r _ => by by_cases h : E r <;> simp [ind, h], mean_const]
  have f (E : β → Prop) : mean (law c fun _ => none) (fun r => ind (E r)) ≠ ⊤ := mean_ne_top _ fun _ => ind_le_one _
  have := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add (f _) (f _), ENNReal.toReal_one] at this
  rw [e, e]; linarith
end Moved

/-- **The rate on messages, with noise from the chains.** For 17 signers beside 8 and up to `2^67` attempts in the counts, the bound of `Rate` holds for the
honest run in the joined game, less `2^-17`. -/
theorem rateSampled (p : Profile) (R : Rings p) (ε : ℝ) (C' : Finset p.Party) (N : Counts) (d : Chains) (v : Choices p) (named : ℕ → R.Holds) (marks)
    (msg : Public → Bytes) (s : d.Serve p N) (hR : R.Ok ε) (hC : #C' = p.f) (pr : p.Priced) (t : 1 ≤ N.tries) (t' : 1 ≤ N.tests)
    (u : ∑ j ∈ p.signers v.crew, v.points.unit j = 1) (b : ∑ j ∈ p.signers v.crew, v.points.base j = 0) (row : p.T = 17 ∧ p.f = 8 ∧ p.k = 480) :
    0.16 * keyShare * challengeShare - bits 20 - bits 17 ≤ Pr (signsSampled d.draw C' N v named marks msg) := by
  obtain ⟨ok, fit, dev, hQ, -⟩ := s
  have h := noise p d ok fit dev
  set F := Real.exp (bits 89) ^ (N.tries * p.T) with hF
  have F0 : 0 ≤ F := by positivity
  have e : ENNReal.ofReal (Real.exp (bits 89)) ^ (N.tries * p.T) = .ofReal F := (ENNReal.ofReal_pow (Real.exp_pos _).le _).symm
  have F1 : F ≤ 1 + bits 17 := by
    refine (chains_le hQ).trans ?_
    rw [row.1, Join.bits_ofNat 22, Join.bits_ofNat 17]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have a := (rateBeside p ∅ N v msg d.draw ok pr (by simp) t t' (by simp) u b (.inr ⟨d, fit, dev, rfl⟩)).1 row
  let A (key : Key) := MoulinCores.moving roundings (coordinate v (msg key.pub))
  have b₁ : Pr (signsWith d.draw ∅ N v msg) ≤ F * Pr (sample (ideal Stock.key) >>= fun key =>
      (around ∅ N (A key)).serve (keeper key) {} >>= fun r => pure (r.1.1 ≠ none)) := by
    refine Below.pr F0 (.right _ fun key _ => ?_)
    have := (Moved.below_steps N key ok h (coordinate v (msg key.pub))).left fun r => pure (r.1.1 ≠ none)
    rw [e] at this
    rw [MoulinCores.Witness.follow_empty]
    refine cast (congrArg (fun c => Below _ (c >>= _) _) (congrArg (Prog.serve · _ _) (funext₂ ?_))) this
    rintro (x | x) s <;> rfl
  have b₂ := Moved.random C' N ok hR hC t' v.crew named marks A fun key => Moved.fine_moving _ (Run.fine v _)
  let run (key : Key) := aside Table.law ((onMessages v named marks (msg key.pub)).serve (Second.hostOf (moveWith d.draw ∅ C' N key)) ({}, {}, 0))
  let run' (key : Key) := aside Table.law (played C' N key (Prod.fst <$> (A key).serve (clerk (R := R) v.crew named marks) {}))
  have b₃ : Pr ((sample (ideal Stock.key) >>= run) >>= fun r => pure (¬ r.1 ≠ none)) ≤
      F * Pr ((sample (ideal Stock.key) >>= run') >>= fun r => pure (¬ r.1 ≠ none)) := by
    refine Below.pr F0 (.left (.right _ fun key _ => ?_) _)
    have := ((Second.below ∅ C' N key ok h (onMessages v named marks (msg key.pub))).serve (keeps Table.law) fun _ => none).map Prod.fst
    rw [e, onMessages, Moved.clerk_moving] at this
    refine cast (congrArg (fun c => Below _ _ (aside Table.law c)) (congrArg (Prog.serve · _ _) (funext₂ ?_))) this
    rintro (x | x) s <;> rfl
  rw [Moved.pr_not (sample (ideal Stock.key) >>= run) (·.1 ≠ none), Moved.pr_not (sample (ideal Stock.key) >>= run') (·.1 ≠ none), LawfulMonad.bind_assoc, LawfulMonad.bind_assoc] at b₃
  have := mul_le_mul_of_nonneg_left b₂ F0
  show _ ≤ Pr (sample (ideal Stock.key) >>= fun key => run key >>= fun r => pure (r.1 ≠ none))
  nlinarith

/-- **On the row 17 of 25 beside 8, at the widths of its chains,** some rings in bounds, set of eight holders and points let the honest run in the joined
game sign with chance at least 0.083. -/
theorem inRuns_sampled : let d : Chains := ⟨(10, 131015505), (2, 30)⟩; let p : Profile := { MoulinCores.Witness.inRuns with dev := d.dev }
    ∃ R : Rings p, R.Ok (bits 252) ∧ ∃ (C' : Finset p.Party) (v : Choices p), #C' = p.f ∧ ∀ (named : ℕ → R.Holds) marks msg,
      0.083 ≤ Pr (signsSampled d.draw C' ⟨2 ^ 67, 2 ^ 65⟩ v named marks msg) := by
  intro d p
  obtain ⟨⟨s, R, hR⟩, -⟩ := MoulinCores.Witness.joined_met
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
  obtain ⟨C', -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by simp)
  obtain ⟨j, hj⟩ : S.Nonempty := card_pos.1 (by omega)
  refine ⟨R, hR, C', ⟨⟨S, hS⟩, 0, 0, ⟨Pi.single j 1, 0⟩, ()⟩, hC, fun named marks msg => le_trans ?_ (rateSampled p R _ C' _ d _ named marks msg s hR hC
    (MoulinCores.Witness.chains_priced (MoulinCores.Witness.inRuns, d) (by simp [d])) (by norm_num) (by norm_num)
    ((sum_pi_single' ..).trans (if_pos hj)) (by simp) ⟨rfl, rfl, rfl⟩)⟩
  have sh := MoulinCores.Witness.shares
  have prod : 0.6 * 0.87 ≤ keyShare * challengeShare := mul_le_mul sh.1 sh.2 (by norm_num) (by linarith [sh.1])
  rw [Join.bits_ofNat 20, Join.bits_ofNat 17]
  nlinarith

end MoulinCores.Wire.Witness
