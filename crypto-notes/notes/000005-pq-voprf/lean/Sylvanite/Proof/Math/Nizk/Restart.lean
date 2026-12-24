import Sylvanite.Proof.Math.Nizk.RomZk
import Sylvanite.Spec.Lemmas.Math.Nizk.RomComplete
/-! How often the honest prover restarts in the random-oracle model. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Privacy
variable {St Wit Coins Msg Part Leaf X D : Type}

namespace Iop
variable (P : Iop St Wit Coins Msg Part Leaf X)

/-- Among `r` nonces from `s` on, none passes the grinding test, or the first that does gives
no positions. -/
def Lost (qs : ℕ → X) : ℕ → ℕ → Prop
  | 0, _ => True
  | r + 1, s => if P.grind (qs s) then P.pos (qs s) = none else Lost qs r (s + 1)

theorem lost_congr {qs qs' : ℕ → X} (r s : ℕ) (h : ∀ i, s ≤ i → qs i = qs' i) :
    P.Lost qs r s ↔ P.Lost qs' r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp only [Lost, h s le_rfl, ih (s + 1) fun i hi => h i (by omega)]

variable [Inhabited D] [Inhabited X]

theorem trace_rounds_none (t : P.Tape D) (st w c) (r : ℕ) (h : D) (xs : List X)
    (hr : xs.length + r = P.n) (hx : xs = (P.tapeXs t).take xs.length)
    (e : ((P.rounds romOracle st w c r h (P.transcript st w c xs) xs).trace (P.ans t)).1 = none) :
    ∃ i < P.n, P.ok st (P.transcript st w c ((P.tapeXs t).take (i + 1)))
      ((P.tapeXs t).take (i + 1)) = false := by
  induction r generalizing h xs with
  | zero => simp [rounds] at e
  | succ r ih =>
    have hl : xs.length < P.n := by omega
    have hx' : xs ++ [at' t.2.2.1 xs.length] = (P.tapeXs t).take (xs.length + 1) := by
      rw [List.take_add_one, ← hx]
      simp [tapeXs, at', hl]
    rw [trace_rounds_succ] at e
    dsimp only at e
    rw [← transcript_concat] at e
    split_ifs at e with hok
    · exact ih _ _ (by simp; omega) (by simpa using hx') e
    · exact ⟨xs.length, hl, by rw [← hx']; simpa using hok⟩

theorem trace_findNonce_lost (t : P.Tape D) (h : D) (r s : ℕ)
    (e : ∀ o, ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s).trace
      (P.ans t)).1 = some o → P.pos o.2 = none) : P.Lost (at' t.2.2.2) r s := by
  induction r generalizing s with
  | zero => trivial
  | succ r ih =>
    rw [trace_findNonce_succ] at e
    dsimp only at e
    unfold Lost
    split_ifs at e ⊢
    · exact e _ rfl
    · exact ih _ e

theorem trace_body_none (t : P.Tape D) (st w c) (h₀ : D)
    (e : ((P.body st w c h₀).trace (P.ans t)).1 = none) :
    (∃ i < P.n, P.ok st (P.transcript st w c ((P.tapeXs t).take (i + 1)))
      ((P.tapeXs t).take (i + 1)) = false) ∨ P.Lost (at' t.2.2.2) P.maxNonce 0 := by
  rw [body, Comp.trace_seq] at e
  dsimp only at e
  rw [trace_afterLeaves] at e
  dsimp only at e
  rcases hr : ((P.rounds romOracle st w c P.n (at' t.2.1 0) [] []).trace (P.ans t)).1 with
    _ | ⟨h, ms, xs⟩
  · exact .inl (P.trace_rounds_none t st w c P.n _ [] (by simp) (by simp) hr)
  · refine .inr (P.trace_findNonce_lost (St := St) (Msg := Msg) (Leaf := Leaf) t h _ _ ?_)
    rintro ⟨s, x⟩ ho
    rw [hr] at e
    simp only [lastSteps, Comp.trace_seq, ho] at e
    cases hp : P.pos x
    · rfl
    · rw [hp] at e; simp at e

variable [Fintype X]

theorem Pr_lost {φ : ℝ≥0∞} (hφ : Pr (U X) (fun x => P.grind x = true ∧ P.pos x = none)
    ≤ φ * Pr (U X) fun x => P.grind x = true) {M : ℕ} (r s : ℕ) (h : s + r ≤ M) :
    Pr (U (Fin M → X)) (fun g => P.Lost (at' g) r s)
      ≤ Pr (U X) (fun x => P.grind x = false) ^ r + φ := by
  classical
  induction r generalizing s with
  | zero => rw [pow_zero]; exact (Pr_le_one _ _).trans le_self_add
  | succ r ih =>
    have hs : s < M := by omega
    set a := Pr (U X) fun x => P.grind x = true
    set b := Pr (U X) fun x => P.grind x = false
    have hab : a + b = 1 := by
      rw [← Pr_add_not (U X) fun x => P.grind x = true]
      simp only [a, b, Bool.not_eq_true]
    have step (g : Fin M → X) : Pr (U X) (fun x => P.Lost (at' (Function.update g ⟨s, hs⟩ x)) (r + 1) s)
        ≤ φ * a + b * (if P.Lost (at' g) r (s + 1) then 1 else 0) := by
      have e (x : X) : P.Lost (at' (Function.update g ⟨s, hs⟩ x)) (r + 1) s ↔
          (P.grind x = true ∧ P.pos x = none) ∨ (P.grind x = false ∧ P.Lost (at' g) r (s + 1)) := by
        have e1 : at' (Function.update g ⟨s, hs⟩ x) s = x := by simp [at', hs]
        have e2 := P.lost_congr (qs := at' (Function.update g ⟨s, hs⟩ x)) (qs' := at' g) r (s + 1)
          fun i hi => by
            unfold at'
            split_ifs
            · exact Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) _ _
            · rfl
        simp only [Lost, e1, e2]
        cases P.grind x <;> simp
      rw [Pr_congr _ e]
      refine (Pr_or _ _ _).trans (add_le_add hφ ?_)
      split_ifs with hl
      · rw [mul_one]; exact Pr_mono' _ fun _ h => h.1
      · rw [Pr_eq_zero _ fun _ h => hl h.2]; exact zero_le
    rw [Pr_U_update ⟨s, hs⟩]
    calc _ ≤ ∑' g, U (Fin M → X) g * (φ * a + b * (if P.Lost (at' g) r (s + 1) then 1 else 0)) :=
          ENNReal.tsum_le_tsum fun g => mul_le_mul_right (step g) _
      _ = φ * a + b * Pr (U (Fin M → X)) (fun g => P.Lost (at' g) r (s + 1)) := by
          simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            Pr_eq_tsum, ← ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun g => ?_
          split_ifs <;> simp [mul_comm]
      _ ≤ φ * a + b * (b ^ r + φ) := by gcongr; exact ih _ (by omega)
      _ = b ^ (r + 1) + φ * (a + b) := by ring
      _ = _ := by rw [hab, mul_one]

theorem Pr_stop (st w c) {φ : ℕ → ℝ≥0∞}
    (hφ : ∀ xs : List X, xs.length < P.n → Pr (U X) (fun x =>
      P.ok st (P.transcript st w c (xs ++ [x])) (xs ++ [x]) = false) ≤ φ xs.length) :
    Pr (U (Fin P.n → X)) (fun g => ∃ i < P.n,
      P.ok st (P.transcript st w c ((List.ofFn g).take (i + 1))) ((List.ofFn g).take (i + 1)) = false)
      ≤ ∑ i ∈ Finset.range P.n, φ i := by
  refine (Pr_mono' _ fun g ⟨i, hi, h⟩ => ⟨i, Finset.mem_range.2 hi, h⟩).trans
    ((Pr_exists_mem_le _ _ _).trans (Finset.sum_le_sum fun i hi => ?_))
  have hi := Finset.mem_range.1 hi
  refine Pr_U_pi_le ⟨i, hi⟩ fun g => ?_
  have hl : ((List.ofFn g).take i).length = i := by simp [hi.le]
  have e (a : X) : (List.ofFn (Function.update g ⟨i, hi⟩ a)).take (i + 1)
      = (List.ofFn g).take i ++ [a] := by
    rw [List.take_add_one]
    congr 1
    · refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_take, List.getElem_ofFn]
      refine Function.update_of_ne (fun e => ?_) _ _
      have := congrArg Fin.val e
      rw [hl] at h2
      simp at this; omega
    · simp [hi]
  simp only [e]
  simpa only [hl] using hφ ((List.ofFn g).take i) (by rw [hl]; exact hi)

end Iop

variable [Inhabited D] [Inhabited X] [Inhabited Msg] [Inhabited Leaf] [Fintype D] [Fintype X]
  [Fintype Coins] [Nonempty Coins] [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {Z : Type}
  {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞}

/-- The honest prover restarts only if a round test fails (`φ i` in round `i`), no nonce passes
the grinding test, the position sampler fails (`φp`, given that grinding passed), or the table
already holds one of its queries. -/
theorem Hvzk.restart_le (hv : Hvzk P Rel leak l δ p p₀) (st w) {φ : ℕ → ℝ≥0∞} {φp : ℝ≥0∞}
    (hφ : ∀ c (xs : List X), xs.length < P.n → Pr (U X) (fun x =>
      P.ok st (P.transcript st w c (xs ++ [x])) (xs ++ [x]) = false) ≤ φ xs.length)
    (hp : Pr (U X) (fun x => P.grind x = true ∧ P.pos x = none)
      ≤ φp * Pr (U X) fun x => P.grind x = true)
    {T₀ : ℕ} (L₀ : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) (hL : L₀.length ≤ T₀) :
    Pr ((Comp.coin (U Coins) >>= P.prove romOracle st w).run (ro (unif (Ans St Msg Leaf D X))) L₀)
      (fun o => o.1 = none)
      ≤ ∑ i ∈ Finset.range P.n, φ i + (Pr (U X) (fun x => P.grind x = false) ^ P.maxNonce + φp)
        + (T₀ + 1 : ℕ) * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹) := by
  have e1 : (Comp.coin (U Coins) >>= P.prove romOracle st w).run
      (ro (unif (Ans St Msg Leaf D X))) L₀ =
      (ro (unif (Ans St Msg Leaf D X)) (.inl (.init st)) L₀).bind fun o => (U Coins).bind fun c =>
        ((P.body st w c o.1).run (ro (unif (Ans St Msg Leaf D X))) o.2).bind PMF.pure := by
    rw [PMF.bind_comm, Comp.coin_bind, Comp.run_sample]
    congr 1; funext c
    simp only [PMF.bind_pure]
    rfl
  rw [e1]
  refine Pr_bind_le _ _ _ fun o ho => ?_
  have hl : o.2.length ≤ T₀ + 1 := by
    rcases ro_log ho with h | h <;> rw [h]
    · omega
    · exact Nat.succ_le_succ hL
  refine ((hv.close_tape st w o.1 o.2 PMF.pure) _).1.trans (add_le_add ?_ (by gcongr))
  refine Pr_bind_le _ _ _ fun c _ => ?_
  refine le_trans (le_of_eq (Pr_map (U (P.Tape D)) _ _)) ?_
  refine (Pr_mono' _ fun t ht => P.trace_body_none t st w c o.1 ht).trans
    ((Pr_or _ _ _).trans (add_le_add ?_ ?_))
  · exact (P.Pr_tape_xs fun g => ∃ i < P.n, P.ok st (P.transcript st w c
      ((List.ofFn g).take (i + 1))) ((List.ofFn g).take (i + 1)) = false).trans_le
      (P.Pr_stop st w c (hφ c))
  · rw [Pr_U_snd (fun t : _ × _ × (Fin P.maxNonce → X) => P.Lost (at' t.2.2) P.maxNonce 0),
      Pr_U_snd (fun t : _ × (Fin P.maxNonce → X) => P.Lost (at' t.2) P.maxNonce 0),
      Pr_U_snd (fun g : Fin P.maxNonce → X => P.Lost (at' g) P.maxNonce 0)]
    exact P.Pr_lost hp _ _ (by simp)

end Sylvanite.Nizk
