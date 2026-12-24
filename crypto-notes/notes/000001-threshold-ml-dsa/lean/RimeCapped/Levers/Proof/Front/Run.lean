import RimeCapped.Levers.Proof.Front.Rules
/-! # From single steps to a whole run -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {w : Win} {N Q : ℕ}

theorem count_le (m : Move ρ) (t : St ρ) (T : Table D) :
    ∀ r ∈ (answer D i a x m (t, T)).support, r.2.1.count ≤ t.count + (!m.isOracle).toNat := fun r hr => by
  by_cases h : m = .commit
  · subst h; exact commit_count r hr
  · exact (answer_count m h r hr).le.trans le_self_add
theorem run_le (hs : ∀ m, StepAt D i a x m) (he : EndAt D i a w) (p : Prog (Move ρ) (Move.Reply D) Forgery) {q n b : ℕ} {t : St ρ}
    {T' : Table D} (hq : Law.Calls Move.isOracle p q) (hn : Law.Calls (!·.isOracle) p n) (hQ : b + q + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)) * n + 7 ≤ Q)
    (hN : t.count + n ≤ N) :
    mean (hidden D a.2 t.count) (worst i a b t T' fun s T =>
      mean (run (p.serve (Levers.answer D i a x) s >>= fun r => judge D a w r.1 r.2) T) fun r => ind r.1) ≤
    mean (lawWith (answer D i a x) p (t, T')) (fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1) +
      ((q + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)) * n + 7 : ℕ) * (guess N + clash Q N) + n * stale Q) := by
  induction p generalizing q n b t T' with
  | ret o =>
    refine mean_le _ fun ω _ => iSup₂_le fun T c => (he o t ω T T' b Q N (by omega) (by omega) c).trans ?_
    rw [lawWith, mean_pure]
    gcongr
    refine le_trans ?_ le_self_add
    gcongr
    · exact_mod_cast (by omega : 7 ≤ q + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)) * n + 7)
    · exact le_add_self
  | draw l k ih =>
    rw [lawWith, mean_bind, ← mean_add_const]
    refine le_trans ?_ (mean_mono l fun v hv => ih v (hq v hv) (hn v hv) hQ hN)
    rw [mean_comm]
    refine mean_mono _ fun ω _ => iSup₂_le fun T c => (mean_bind l _ _).le.trans (mean_mono l fun v _ => ?_)
    exact le_iSup₂ (f := fun T (_ : Tabs i a b t ω T T') => mean (run ((k v).serve (Levers.answer D i a x) (t.real ω) >>=
      fun r => judge D a w r.1 r.2) T) fun r => ind r.1) T c
  | ask m k ih =>
    have h1 := hq.1; have h2 := hn.1
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + m.isOracle.toNat := ⟨q - _, (Nat.sub_add_cancel h1).symm⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + (!m.isOracle).toNat := ⟨n - _, (Nat.sub_add_cancel h2).symm⟩
    have hc : cost m = m.isOracle.toNat + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)) * (!m.isOracle).toNat := by unfold cost; cases m.isOracle <;> simp
    rw [Nat.mul_add] at hQ
    have := hs m t T' b Q N (by omega) (by omega) (fun r => mean (run ((k r.1.1).serve (Levers.answer D i a x) r.1.2 >>=
      fun r => judge D a w r.1 r.2) r.2) fun r => ind r.1) (fun _ => mean_ind_le_one _ _)
      ((Nice.const ind).run fun r : _ × State ρ => (k r.1).serve (Levers.answer D i a x) r.2 >>= fun r => judge D a w r.1 r.2)
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · simp only [Prog.ask_eq, serve_seq, serve_call, bind_assoc, run_bind, mean_bind]
    refine (add_le_add_left (mean_mono _ fun r hr => ih r.1 (q := q) (n := n) (by simpa using hq.2 r.1) (by simpa using hn.2 r.1) (by omega)
      (by have := count_le m t T' r hr; omega)) _).trans_eq ?_
    rw [mean_add_const, lawWith, mean_bind, hc]
    push_cast
    ring

theorem tabs_start (ω : Hidden ρ) : Tabs (D := D) i a 0 .start ω (fun _ => none) fun _ => none :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, nofun, by simp [Tab.size, Tab.dom], nofun, nofun, nofun, nofun, nofun, ⟨.nil, nofun, nofun⟩⟩
theorem errors_le (ρ : Row) (q n : ℕ) : ((q + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)) * n + 7 : ℕ) * (guess n + clash (hashes ρ q n) n) + n * stale (hashes ρ q n)) ≤
    .ofReal (onceTerm (hashes ρ q n) n + guessTerm ρ (hashes ρ q n) n) := by
  have h1 : q + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)) * n + 7 ≤ hashes ρ q n := by unfold hashes; nlinarith
  have h2 : 6 * n ≤ hashes ρ q n := by unfold hashes; nlinarith [Nat.zero_le ((ρ.T + (2 * ρ.G + 2) * ρ.K) * (n + 1))]
  generalize hashes ρ q n = Q at *
  generalize q + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)) * n + 7 = c at *
  have e : (c * (guess n + clash Q n) + n * stale Q : ℝ≥0∞) =
      .ofReal (c * (n / 2 ^ 384 + (Q + n) / 2 ^ 512) + n * (3 * Q / 2 ^ 384 + 2 * Q / 2 ^ 512)) := by
    simp (disch := positivity) only [guess, clash, stale, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have c1 : (c : ℝ) ≤ Q := by exact_mod_cast h1
  have c2 : 6 * (n : ℝ) ≤ Q := by exact_mod_cast h2
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have a1 : (c : ℝ) * (n / 2 ^ 384 + (Q + n) / 2 ^ 512) ≤ Q * (n / 2 ^ 384 + (Q + n) / 2 ^ 512) := by gcongr
  have a2 : (0 : ℝ) ≤ n ^ 2 / 2 ^ 385 + 2 * ρ.T * ρ.Qa * Q / 2 ^ 512 := by positivity
  have a3 : (6 * n * Q : ℝ) / 2 ^ 513 ≤ Q * Q / 2 ^ 513 := by gcongr
  have e1 : (2 : ℝ) ^ 384 = 4 * 2 ^ 382 := by rw [show 384 = 2 + 382 from rfl, pow_add]; norm_num
  have e2 : (2 : ℝ) ^ 513 = 2 * 2 ^ 512 := by rw [pow_succ']
  unfold onceTerm guessTerm
  rw [e1] at a1 ⊢; rw [e2] at a3 ⊢
  generalize (2 : ℝ) ^ 382 = u at *; generalize (2 : ℝ) ^ 512 = v at *; generalize (2 : ℝ) ^ 385 = s at *
  have : Q * (n / (4 * u) + (Q + n) / v) + n * (3 * Q / (4 * u) + 2 * Q / v) - 6 * n * Q / (2 * v) + Q * Q / (2 * v) =
      3 * Q ^ 2 / (2 * v) + n * Q / u := by ring
  linarith
theorem hide_of (hs : ∀ (ρ : Row) (D : Draws ρ) i a x m, StepAt D i a x m) (he : ∀ (ρ : Row) (D : Draws ρ) i a w, EndAt D i a w) : Hide := by
  intro ρ D i a x w p q n hq hn
  refine le_trans ?_ ((run_le (b := 0) (t := .start) (T' := fun _ => none) (Q := hashes ρ q n) (N := n) (hs ρ D i a x) (he ρ D i a w) p hq hn
    (by unfold hashes; nlinarith) (by simp [St.start])).trans (add_le_add_right (errors_le ρ q n) _))
  exact le_mean _ fun ω _ => le_iSup₂ (f := fun T (_ : Tabs i a 0 .start ω T fun _ => none) => mean (run (p.serve (Levers.answer D i a x)
    (St.start.real ω) >>= fun r => judge D a w r.1 r.2) T) fun r => ind r.1) _ (tabs_start ω)
end RimeCapped.Levers.Mid
