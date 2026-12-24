import Seed.Proof.EpochRealFreshLate
import Seed.Proof.EpochRealFreshCount
/-! # Fresh seeds and tails -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go
open Seed.Epoch (avg_congr avg_const avg_prod avg_put avg_comm val chance_val val_unif)
open Session.Real (XCall xAnswer xPlay)
open scoped ENNReal
variable {w : World} {c : Phase.Real.Code w.keys.keys w.Dg} {N B B' L : ℕ} {ε η η' γ : ℝ}

section Tools
variable {Q Q' T T' α σ : Type} {A : Q → Type} {A' : Q' → Type}
theorem quiet_eq {o : Q → Bool} {k k' : (u : Q) → σ → Prog Q' A' (A u × σ)} (h : ∀ u s, o u = false → k u s = k' u s)
    {p : Prog Q A α} (hp : p.Calls o 0) (s) : p.serve k s = p.serve k' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b) s)
  | ask u f ih =>
    rw [Prog.serve, Prog.serve, h u s (by simpa using hp.1)]
    exact congrArg _ (funext fun r => ih _ (by simpa using hp.2 r.1) _)
variable [Fintype T] [Nonempty T] [Fintype T'] [Nonempty T']
theorem unif_bind (φ : T → PMF α) (a : α) : (unif T).bind φ a = Epoch.avg T fun t => φ t a := by
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Epoch.avg, ← mul_sum, div_eq_mul_inv, mul_comm]
theorem same_put (get : T → T') (put : T → T' → T) (h1 : ∀ t c, get (put t c) = c)
    (h2 : ∀ t c, put (put t c) (get t) = t) (f : T → Prog Q A α) : (sample (unif T) >>= f).Same
      (sample (unif T) >>= fun t => sample (unif T') >>= fun c => f (put t c)) := fun τ h s => by
  simp only [lawWith_sample_seq]
  ext a
  simp only [unif_bind]
  exact (avg_put get put h1 h2 fun t => lawWith h (f t) s a).symm
theorem toReal_avg {f : T → ℝ≥0∞} (h : ∀ t, f t ≤ 1) :
    (Epoch.avg T f).toReal = (∑ t, (f t).toReal) / Fintype.card T := by
  rw [Epoch.avg, ENNReal.toReal_div, ENNReal.toReal_sum fun t _ => ne_top_of_le_ne_top ENNReal.one_ne_top (h t),
    ENNReal.toReal_natCast]
theorem avg_le {f : T → ℝ≥0∞} (h : ∀ t, f t ≤ 1) : Epoch.avg T f ≤ 1 :=
  (ENNReal.div_le_div_right (sum_le_sum fun t _ => h t) _).trans_eq (avg_const 1)
theorem ind_le (P : Prop) : Epoch.ind P ≤ 1 := by unfold Epoch.ind; split_ifs <;> simp
theorem val_le {St : Type} (h : (x : Q) → St → A x × St) (E : α → Prop) (q : Prog Q A α) (s) :
    val h (fun a => Epoch.ind (E a)) q s ≤ 1 := Epoch.law_val h E q s ▸ PMF.coe_le_one _ _
theorem mean_close {f g : T → ℝ} {a k δ : ℝ} (h : ∀ t, |f t - a - (g t - a) / k| ≤ δ) :
    |(∑ t, f t) / Fintype.card T - a - ((∑ t, g t) / Fintype.card T - a) / k| ≤ δ := by
  have n : (0 : ℝ) < Fintype.card T := Nat.cast_pos.2 Fintype.card_pos
  have : (∑ t, f t) / Fintype.card T - a - ((∑ t, g t) / Fintype.card T - a) / k =
      (∑ t, (f t - a - (g t - a) / k)) / Fintype.card T := by
    simp only [sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
    simp only [div_eq_mul_inv]
    linear_combination (a - a * k⁻¹) * mul_inv_cancel₀ n.ne'
  rw [this, abs_div, abs_of_pos n, div_le_iff₀ n]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => h t).trans_eq (by simp [mul_comm]))
end Tools

/-- The outer layer reads of a tested tail only whether it came. -/
theorem blind {Q' σ : Type} {A' : Q' → Type} {k k' : (u : w.Inner) → σ → Prog Q' A' (u.Reply × σ)}
    (h : ∀ u s, (∀ y, u = .seed y → isTest y = false) → k u s = k' u s)
    (ht : ∀ r v s, ∃ a a' s', k (.seed (onGame (.testTail r v))) s = pure (a, s') ∧
      k' (.seed (onGame (.testTail r v))) s = pure (a', s') ∧ (Option.join a = none ↔ Option.join a' = none))
    (𝒜 : w.Adversary) (s) : (inner 𝒜).serve k s = (inner 𝒜).serve k' s := by
  let o : w.Inner → Bool := fun | .seed y => isTest y | _ => false
  have q : ∀ {β : Type} {p : w.Back β}, p.Calls o 0 → ∀ s, p.serve k s = p.serve k' s := fun hp s =>
    quiet_eq (fun u s e => h u s fun y d => by subst d; exact e) hp s
  have l : ∀ {β : Type} {p : w.Back β}, p.Calls loud 0 → p.Calls o 0 := fun hp =>
    hp.of_le fun u e => by cases u <;> first | exact e | cases e
  have one : ∀ x m s, (front x m).serve k s = (front x m).serve k' s := fun x m s => by
    by_cases hx : ∀ r u, x ≠ .start r u
    · exact q (l (front_quiet x m (.inr hx))) s
    simp only [not_forall, not_not] at hx
    obtain ⟨r, u, rfl⟩ := hx
    rw [front]
    split_ifs
    · rfl
    rw [serve_seq, serve_seq, q (l (standing_zero mark_loud r))]
    refine congrArg _ (funext fun a => ?_)
    split_ifs
    · rfl
    obtain ⟨b, b', s', e, e', i⟩ := ht r (w.row u) a.2
    rw [serve_seq, serve_seq, ask, serve_call, serve_call, e, e', pure_bind, pure_bind]
    by_cases d : Option.join b = none
    · rw [if_pos d, if_pos (i.1 d)]; rfl
    · rw [if_neg d, if_neg (mt i.2 d)]
      exact q (bind_zero (forM_zero fun _ _ => (Prog.Calls.call_zero rfl 0).map) fun _ => bind_zero (.call_zero rfl 0)
        fun _ => bind_zero (l (follow_zero mark_loud r)) fun _ => .pure _ 0) _
  rw [inner, serve_map, serve_map, serve_serve_pair, serve_serve_pair]
  simp only [one]
theorem relay_none (y : w.SeedCall) (a) : relay none y a = a := by
  rcases y with ((y | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
  · cases y
    case testSeed => rcases a with _ | _ | _ <;> rfl
    all_goals rfl
  all_goals rfl
theorem relay_test (g r v a) : relay (w := w) g (onGame (.testTail r v)) a = a := rfl
theorem isTest_true {y : w.SeedCall} (h : ¬ isTest y = false) : ∃ r v, y = onGame (.testTail r v) := by
  unfold isTest at h
  split at h
  exacts [⟨_, _, rfl⟩, absurd rfl h]
theorem open_same (seeds : Bool) (𝒜 : w.Adversary) : (toOpen seeds 𝒜).Same (toOpenBy (!seeds) 𝒜) := by
  cases seeds
  · refine (same_put (fun y : w.Seeds => seedsOf y.2) (fun y g => (y.1, redo y.2 g (tailsOf y.2))) (fun _ _ => rfl)
      (fun _ _ => rfl) _).trans (.right _ fun y => .right _ fun g => .of_eq (congrArg _ (blind (fun u s h => ?_)
        (fun r v s => ⟨_, _, _, rfl, rfl, ?_⟩) 𝒜 _)))
    · cases u
      case seed z => exact congrArg (fun a => pure (a, z :: s)) (answer_redo _ _ _ _ true _ _ (h z rfl))
      case begin => dsimp only; rw [left_redo]
      all_goals rfl
    · rw [relay_test]
      rcases answer_test (phaseKeys y.1) (redo y.2 g (tailsOf y.2)) false s r v with ⟨a, _, b, -⟩ | ⟨a, b⟩ <;>
        rcases answer_test (phaseKeys y.1) y.2 true s r v with ⟨a', _, b', -⟩ | ⟨a', b'⟩ <;> rw [held_redo] at a
      · rw [b, b']; exact ⟨nofun, nofun⟩
      · exact absurd a a'
      · exact absurd a' a
      · rw [b, b']
  · refine .right _ fun y => (Prog.Same.sample_const _ _).symm.trans (.right _ fun g => .of_eq ?_)
    simp only [Bool.not_true, Bool.false_eq_true, if_false, relay_none]
    rfl
theorem relay_eq (pk) (d : w.SeedDraws) (g xs y) : relay (some g) y (xAnswer (signing pk) false w.kem d xs y) =
    xAnswer (signing pk) false w.kem (redo d g (tailsOf d)) xs y := by
  by_cases h : isTest y = false
  · exact (answer_redo _ _ _ _ _ _ _ h).symm
  obtain ⟨r, v, rfl⟩ := isTest_true h
  rw [relay_test]
  rcases answer_test pk (redo d g (tailsOf d)) false xs r v with ⟨a, _, b, e⟩ | ⟨a, b⟩ <;>
    rcases answer_test pk d false xs r v with ⟨a', _, b', e'⟩ | ⟨a', b'⟩ <;> rw [held_redo] at a
  · rw [b, b', e rfl, e' rfl]; rfl
  · exact absurd a a'
  · exact absurd a' a
  · rw [b, b']

variable (c) in
/-- The chance of D for fixed draws. -/
def cell (hide : Bool) (𝒜 : w.Adversary) (D : Bool × Bool → Bool → Prop) (y : w.Seeds) (x : w.Fixed)
    (z : (sim x).Draws w.Lb) : ℝ≥0∞ :=
  go (low (phaseKeys y.1) hide y.2 z) (fun a _ => Epoch.ind (D a z.2.1.2.1)) (both c x y.1 𝒜) ([], {})
theorem cell_le (hide 𝒜 D y x z) : cell c hide 𝒜 D y x z ≤ 1 := go_le_one (fun _ _ => ind_le _) _ _
theorem xMean_eq (own : Bool) (𝒜 : w.Adversary) (D) : xMean c false own 𝒜 D =
    (Epoch.avg w.Seeds fun y => Epoch.avg w.Fixed fun x => Epoch.avg _ fun z => cell c false 𝒜 D y x z).toReal := by
  rw [avg_prod, toReal_avg fun _ => avg_le fun _ => avg_le fun _ => avg_le fun _ => cell_le .., xMean]
  refine congrArg (· / _) (sum_congr rfl fun ψ _ => ?_)
  refine (chance_val _ _ _ fun (o : (Bool × Bool) × Bool) _ => D o.1 o.2).trans (congrArg _ ?_)
  have k : ∀ d x z g (p : Both x (Bool × Bool)) xs σ,
      val (fun y xs => (xAnswer (signing (phaseKeys ψ)) false w.kem d xs y, y :: xs))
      (fun o => Epoch.ind (D o.1 o.2)) ((fun o => (o.1, z.2.1.2.1)) <$> p.serve
        (fun u (σ : (sim x).State w.Lb) => match u with
          | .inl y => (fun a => (relay (if own then some g else none) y a, σ)) <$> call y
          | .inr y => pure (Frame.host false z y σ)) σ) xs =
      go (low (phaseKeys ψ) false (if own then redo d g (tailsOf d) else d) z)
        (fun a _ => Epoch.ind (D a z.2.1.2.1)) p (xs, σ) := fun d x z g p => by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q f ih => exact fun xs σ => congrArg tsum (funext fun b => congrArg _ (ih b xs σ))
    | ask u f ih =>
      intro xs σ
      cases u with
      | inl y =>
        refine (ih _ _ _).trans ?_
        cases own
        · simp only [Bool.false_eq_true, if_false, relay_none]; rfl
        · simp only [if_true, relay_eq]; rfl
      | inr y => exact ih _ _ _
  simp only [toSession, val_unif]
  refine (avg_congr fun d => avg_congr fun x => avg_congr fun z => avg_congr fun g => k d x z g _ _ _).trans ?_
  cases own
  · simp only [Bool.false_eq_true, if_false, avg_const]; rfl
  · simp only [if_true, avg_comm (T' := w.Run → w.U → w.Y)]
    rw [avg_comm]
    exact avg_put seedsOf (fun d g => redo d g (tailsOf d)) (fun _ _ => rfl) (fun _ _ => rfl)
      fun d => Epoch.avg w.Fixed fun x => Epoch.avg _ fun z => cell c false 𝒜 D (ψ, d) x z
theorem own_same (𝒜 : w.Adversary) (D) : xMean c false true 𝒜 D = xMean c false false 𝒜 D := by
  rw [xMean_eq, xMean_eq]
theorem cell_hide (hw : w.Ok N B B' L ε η η' γ) (𝒜 : w.Adversary) (D) (x) :
    (Epoch.avg w.Seeds fun y => Epoch.avg _ fun z => cell c false 𝒜 D y x z) =
      Epoch.avg w.Seeds fun y => Epoch.avg _ fun z => cell c true 𝒜 D y x z := by
  have k : ∀ h y z, cell c h 𝒜 D y x z = pay c x y.1 (phaseKeys y.1) h y.2 z (𝒜.serve front (none, false))
      (none, {.part none, .slice none}) ([], {}) fun a _ _ => Epoch.ind (D (a.1, a.2.2) z.2.1.2.1) := fun h y z => by
    simp only [cell, both, inner, serve_map, pay]
    simp only [Prog.map_eq, go_bind]
    rfl
  have put := fun F => (avg_put (fun d : w.SeedDraws => tailsOf d) (fun d ft => redo d (seedsOf d) ft) (fun _ _ => rfl)
    (fun _ _ => rfl) F).symm
  simp only [avg_prod (T := w.Pr → w.Ss)]
  refine avg_congr fun ψ => (put _).trans (Eq.trans (avg_congr fun d => ?_) (put _).symm)
  simp only [avg_prod (T := (sim x).keys.Draws), avg_prod (T := Sealed w.Lb w.C), k,
    avg_comm (T := w.FreshTails) (T' := (sim x).keys.Draws), avg_comm (T := w.FreshTails) (T' := Sealed w.Lb w.C)]
  refine avg_congr fun e => avg_congr fun s => ?_
  rw [avg_comm, ← avg_prod (i := inferInstance) fun y : w.FreshTails × (Fin 205 → Zp) => pay c x ψ (phaseKeys ψ) true
    (redo d (seedsOf d) y.1) (e, s, y.2) _ _ _ _]
  exact (avg_congr fun o => late c ψ (hw.keys.keys (∅, 0, ∅) ⟨0, by simp⟩).sizes.2.2.2.1 hw.row.2
    (fun a => Epoch.ind (D (a.1, a.2.2) s.2.1)) 𝒜 false _ rfl).trans (avg_const _)
theorem play_sim (𝒜 : w.Adversary) (y x) : Frame.play true (toSim c x y 𝒜) (· = ·) =
    (Epoch.avg _ fun z => cell c true 𝒜 (fun o β => o.1 = β) y x z).toReal := by
  unfold Frame.play
  refine (@chance_val _ _ _ _ _ Frame.instFintypeDraws _ _ _ _ fun b (z : (sim x).Draws w.Lb) => b = z.2.1.2.1).trans
    (congrArg _ ((Epoch.avg_inst _ _ _).trans (avg_congr fun z => ?_)))
  unfold toSim cell
  generalize both c x y.1 𝒜 = p
  generalize ([] : List w.SeedCall) = xs
  generalize ({} : (sim x).State w.Lb) = σ
  induction p generalizing xs σ with
  | ret a => rfl
  | draw q f ih => exact congrArg tsum (funext fun b => congrArg _ (ih b xs σ))
  | ask u f ih => cases u <;> exact ih _ _ _
theorem sim_ok (hw : w.Ok N B B' L ε η η' γ) (x : w.Fixed) : (sim x).Ok N B' η' :=
  ⟨fun θ h => have a := hw.keys.keys θ h
    ⟨a.sizes, a.check, a.streamed, a.layout, a.slots, a.sound, a.finds, a.solve, a.cover, a.tail⟩,
    have a := hw.keys.maps; ⟨a.square, a.digit, a.only⟩, hw.keys.limit⟩
theorem key_close (hw : w.Ok N B B' L ε η η' γ)
    (hK : ∀ x : w.Fixed, (sim x).Claim w.Lb) (𝒜 : w.Adversary) {l' a' : ℕ}
    (hl : 𝒜.Calls (· matches .look (.hashWeigh ..)) l') (ha : 𝒜.Calls (· matches .round ..) a') :
    |xMean c false false 𝒜 (fun o β => o.1 = β) - 1 / 2 - (Timelock.win w.keys.kem (toKey c 𝒜) - 1 / 2) /
      (1 - Frame.noKey)| ≤ Phase.Game.split N B' η' l' a' := by
  have e1 : xMean c false false 𝒜 (fun o β => o.1 = β) = (∑ t : w.Seeds × w.Fixed,
      Frame.play true (toSim c t.2 t.1 𝒜) (· = ·)) / Fintype.card (w.Seeds × w.Fixed) := by
    simp only [play_sim]
    rw [xMean_eq, ← toReal_avg fun _ => avg_le fun _ => cell_le .., avg_prod (T := w.Seeds) (T' := w.Fixed), avg_comm,
      avg_congr (cell_hide hw 𝒜 _), avg_comm]
  have e2 : Timelock.win w.keys.kem (toKey c 𝒜) = (∑ t : w.Seeds × w.Fixed,
      Timelock.win w.keys.kem (Frame.toKey (toSim c t.2 t.1 𝒜))) / Fintype.card (w.Seeds × w.Fixed) := by
    simp only [Timelock.win, chance_val (E := fun b (d : Timelock.Draws w.Lb w.C) => b = d.2.2.2.1)]
    rw [← toReal_avg fun _ => avg_le fun _ => val_le .., avg_comm (T := w.Seeds × w.Fixed)]
    simp only [toKey_eq, val_unif, avg_prod (T := w.Seeds) (T' := w.Fixed)]
  rw [e1, e2]
  refine mean_close fun t => (hK t.2 N B' η' (sim_ok hw _) _).1 l' a' ?_ ?_
  · refine (sim_calls c t.2 false true (fun _ => false) t.1 (hl.of_le fun u e => ?_)).of_le fun u e => ?_
    · rcases u with _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> first | rfl | cases e
    · rcases u with _ | ⟨_, u⟩ | _ <;> first | cases e | (cases u <;> first | rfl | cases e)
  · refine (sim_calls c t.2 true false (fun _ => false) t.1 (ha.of_le fun u e => ?_)).of_le fun u e => ?_
    · rcases u with _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> first | rfl | cases e
    · rcases u with _ | ⟨_, u⟩ | _ <;> first | cases e | (cases u <;> first | rfl | cases e)
theorem toKey_calls (hw : w.Ok N B B' L ε η η' γ) (hK : ∀ x : w.Fixed, (sim x).Claim w.Lb) (𝒜 : w.Adversary)
    (o : Timelock.Call w.Lb w.C → Bool) (h0 : o .start = false) {n : ℕ}
    (h : 𝒜.Calls (fun | .seal x => o x | _ => false) n) : (toKey c 𝒜).Calls o n := by
  refine .sample_bind fun y => .sample_bind fun x => (hK x N B' η' (sim_ok hw x) _).2 o n h0
    ((sim_calls c x false false o y (h.of_le fun u e => ?_)).of_le fun u e => ?_)
  · rcases u with _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> exact e
  · rcases u with _ | _ | _ <;> first | exact e | cases e
end Seed.EpochReal.World
