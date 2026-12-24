import Meta.Num
import Sylvanite.Spec.Math.Tokens.MacQrom
import Sylvanite.Proof.Math.Tokens.MacRom
import Sylvanite.Proof.Math.Tokens.Trace
import Sylvanite.Proof.Math.Quantum.KdfCore
import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Protocol.Omu.Hybrid
/-! The MAC is unforgeable in the quantum random-oracle model. -/
open ENNReal PMF
namespace Sylvanite.Tok.MacRom
open Final Final.Model Privacy Sylvanite.Comp Quantum
variable {α : Type}

abbrev L2 := Log Q2 R2

def msg : MacQ → Bytes | .seal m => m | .check m _ => m

/-- The holder's answer when the hash value is `r`. -/
def given : ∀ q : MacQ, Block → Sealed → q.Ans × Sealed
  | .seal m, r, s => (macTag r, { s with msgs := m :: s.msgs })
  | .check m t, r, s => (decide (macTag r = t), { s with forged := s.forged || (macTag r = t && m ∉ s.msgs) })

/-- The holder with a private random function. -/
noncomputable def priv (q : MacQ) (s : Sealed × L2) : PMF (q.Ans × Sealed × L2) :=
  (ro D2 (.inr (msg q)) s.2).map fun o => ((given q o.1 s.1).1, (given q o.1 s.1).2, o.2)

/-- The calls `X` go to `st`, the others to `g`. -/
noncomputable def side {X σ τ : Type} {RX : X → Type} (st : ∀ x, τ → PMF (RX x × τ))
    (g : ∀ q : MacQ, σ → PMF (q.Ans × σ)) : ∀ q : X ⊕ MacQ, σ × τ → PMF (SumR RX MacQ.Ans q × σ × τ)
  | .inl x, s => (st x s.2).map fun o => (o.1, s.1, o.2)
  | .inr q, s => (g q s.1).map fun o => (o.1, o.2, s.2)

/-- A private function leaves only guessing, whatever else the adversary calls. -/
theorem priv_le {X τ : Type} {RX : X → Type} (st : ∀ x, τ → PMF (RX x × τ))
    {A : Comp (X ⊕ MacQ) (SumR RX MacQ.Ans) α} {n} (hV : A.Cost (Sum.elim (fun _ => 0) MacQ.wCheck) n) (t : τ) :
    Pr (A.run (side st priv) (({}, []), t)) (fun o => o.2.1.1.forged = true) ≤ n / 2 ^ num(digestBits) := by
  let k : ∀ q : X ⊕ MacQ, τ → Comp AQ AR (SumR RX MacQ.Ans q × τ) := fun
    | .inl q, t => coin (st q t)
    | .inr g, t => (·, t) <$> ask (R := AR) (.inr g)
  have hc : (A.sim k t).Cost (Sum.elim (fun _ => 0) MacQ.wCheck) n := by
    refine Cost.sim ?_ hV _
    rintro (q | g) t
    exacts [Cost.coin .., (Cost.ask _).map _]
  have h := guess_le macTag macTag_le hc [] [] [] fun _ _ => rfl
  simp only [guard, forged, Sylvanite.out, run_map, PMF.map_comp, Pr_map, pot, List.map_nil, List.sum_nil, zero_add,
    run_sim] at h
  refine le_trans ?_ (h.trans_eq (div_eq_mul_inv ..).symm)
  refine ((run_lift_zero (fun (a : (Sealed × L2) × τ) (b : τ × Sealed × L2) => a = (b.2, b.1)) ?_ A
    (t := (t, {}, [])) rfl).pr_le ?_).trans_eq (add_zero _)
  · rintro (q | m | m) _ ⟨t, s, L⟩ rfl
    all_goals
      simp only [side, compose, k, priv, ideal, holder, msg, given, PMF.map_comp, Function.comp_def, run_coin,
        run_map, run_ask]
      exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)
  · rintro a b ⟨-, e⟩ h
    simpa [e] using h

variable {M : Reg Bytes} {τ : Type}

abbrev QA (M : Reg Bytes) := Comp ((Op R1 M ⊕ Bytes) ⊕ MacQ) (SumR (SumR OpR R1) MacQ.Ans)

/-- The holder, asking once for each message. -/
def cached : ∀ q : (Op R1 M ⊕ Bytes) ⊕ MacQ, Sealed × L2 →
    Comp (KX Block M 1 Bytes) KR (SumR (SumR OpR R1) MacQ.Ans q × Sealed × L2)
  | .inl x, s => (·, s) <$> ask (R := KR) (.inl x)
  | .inr q, s => match s.2.get (.inr (msg q)) with
    | some r => .pure ((given q r s.1).1, (given q r s.1).2, s.2)
    | none => (fun r : Block => ((given q r s.1).1, (given q r s.1).2, ⟨.inr (msg q), r⟩ :: s.2)) <$>
        ask (Q := KX Block M 1 Bytes) (R := KR) (.inr (0, msg q))

def once (A : QA M α) : Comp (KX Block M 1 Bytes) KR Bool := (·.2.1.forged) <$> A.sim cached ({}, [])

variable (st : ∀ x : Op R1 M ⊕ Bytes, τ → PMF (SumR OpR R1 x × τ)) (A : QA M α) (t : τ)

theorem pr_once (dv) : Pr (((Prod.fst <$> (once A).sim (kdfP dv) []).run st t).map Prod.fst) (· = true) =
    Pr (A.run (compose cached (compose (kdfP dv) st)) (({}, []), [], t)) fun o => o.2.1.1.forged = true := by
  simp only [once, run_map, run_sim, Pr_map]

theorem ideal_once : Pr (((Prod.fst <$> (once A).sim (kdfP fun _ => coin (PMF.uniformOfFintype Block)) []).run
    st t).map Prod.fst) (· = true) ≤ Pr (A.run (side st priv) (({}, []), t)) fun o => o.2.1.1.forged = true := by
  rw [pr_once]
  refine ((run_lift_zero (fun (b : (Sealed × L2) × List (Fin 1 × Bytes) × τ) (a : (Sealed × L2) × τ) =>
    a = (b.1, b.2.2)) ?_ A rfl).pr_le ?_).trans_eq (add_zero _)
  · rintro (x | q) ⟨⟨s, L⟩, U, t⟩ _ rfl
    · simp only [side, compose, cached, kdfP, run_map, run_ask, PMF.map_comp, Function.comp_def]
      exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)
    · simp only [side, compose, cached, priv, PMF.map_comp]
      split
      · rename_i r hr
        simp only [run_pure, PMF.pure_map, ro_of_some D2 hr]
        exact Lift.pure ⟨rfl, rfl⟩ _
      · rename_i hr
        have e : ∀ p : PMF Block, (liftR (coin p) : Prog R1 M Bytes R1 Block) = coin p := fun _ => rfl
        simp only [run_map, run_ask, compose, kdfP, ite_self, ro_of_none D2 hr, e, run_coin, PMF.map_comp,
          Function.comp_def]
        exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)
  · rintro a b ⟨-, e⟩ h
    simpa [e] using h

theorem real_once (k : Key) {H : Bytes → Block} (hst : ∀ b t, st (.inr b) t = PMF.pure (H b, t)) :
    Pr (A.run (side st fun q s => PMF.pure (given q (H (pre k (msg q))) s)) ({}, t)) (·.2.1.forged = true) ≤
      Pr (((Prod.fst <$> (once A).sim (kdfP fun y => ask (pre k y.2)) []).run st t).map Prod.fst) (· = true) := by
  rw [pr_once]
  refine ((run_lift_zero (fun (a : Sealed × τ) (b : (Sealed × L2) × List (Fin 1 × Bytes) × τ) =>
    a = (b.1.1, b.2.2) ∧ (∀ m r, b.1.2.get (.inr m) = some r → r = H (pre k m)) ∧
      ∀ m, (0, m) ∈ b.2.1 → b.1.2.get (.inr m) ≠ none) ?_ A (t := (({}, []), [], t))
    ⟨rfl, by simp, by simp⟩).pr_le ?_).trans_eq (add_zero _)
  · rintro (x | q) _ ⟨⟨s, L⟩, U, t⟩ ⟨rfl, h1, h2⟩
    · simp only [side, compose, cached, kdfP, run_map, run_ask, PMF.map_comp, Function.comp_def]
      exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, rfl, h1, h2⟩)
    · simp only [side, compose, cached, PMF.pure_map]
      split
      · rename_i r hr
        obtain rfl := h1 _ _ hr
        simp only [run_pure, PMF.pure_map]
        exact Lift.pure ⟨rfl, rfl, h1, h2⟩ _
      · rename_i hr
        have hU : (0, msg q) ∉ U := fun h => h2 _ h hr
        have e : ∀ b, (liftR (ask b) : Prog R1 M Bytes R1 Block) = ask (R := SumR OpR R1) (.inr b) := fun _ => rfl
        simp only [run_map, run_ask, compose, kdfP, if_neg hU, e, hst, PMF.pure_map]
        refine Lift.pure ⟨rfl, rfl, fun m r h => ?_, fun m h => ?_⟩ _
        · by_cases hm : m = msg q
          · subst hm; simpa using h.symm
          · exact h1 m r ((Log.get_cons_ne (by simpa using hm) _ _).symm.trans h)
        · by_cases hm : m = msg q
          · subst hm; simp
          · rw [Log.get_cons_ne (by simpa using hm)]; exact h2 m (by simpa [hm] using h)
  · rintro a b ⟨-, e, -⟩ h
    simpa [e] using h

theorem holder_eval (k : Key) (H : Bytes → Block) (q s) :
    (holder roMac (List.ofFn k) q s).eval H = PMF.pure (given q (H (pre k (msg q))) s) := by
  cases q <;> simp [holder, roMac, given, msg, pre, PMF.pure_map]

def wZero (b : Bytes) : ℕ := if Hash.wordAt b 0 = 0 then 1 else 0

theorem wZero_le (b) : wZero b ≤ 1 := by unfold wZero; split <;> simp

theorem sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  lift a to NNReal using ha; lift b to NNReal using hb
  exact_mod_cast (by nlinarith [sq_nonneg ((a : ℝ) - b)] : ((a : ℝ) + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2)

theorem of_amplitude {p p' v : ℝ≥0∞} {T n : ℕ} (h : rt p ≤ rt p' + (2 * T * rt ((1 : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹) +
    2 * n * rt ((T + 1 : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹))) (h1 : p' ≤ n / 2 ^ num(digestBits)) (h2 : p' ≤ v) :
    p ≤ qErr T n + v := by
  rw [Nat.cast_one, Fintype.card_fun, card_byte, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
    show 8 * 32 = 256 from rfl] at h
  refine (rt_le_iff.1 h).trans ((sq_add_le ..).trans ?_)
  grw [sq_add_le]
  simp only [mul_pow, rt_sq]
  rw [two_mul p', qErr, div_eq_mul_inv (16 * _)]
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans (le_of_eq ?_)
  generalize (2 ^ 256 : ℝ≥0∞)⁻¹ = x
  generalize (n : ℝ≥0∞) / 2 ^ num(digestBits) = y
  push_cast; ring

omit st A t in
theorem checks_le {Q R} {N : Model Q R} {A : N.Adv MacQ MacQ.Ans α} {n} (h : Calls A (fun _ => 1) n) :
    Calls A MacQ.wCheck n := Cost.mono_weight (by rintro (q | _ | _) <;> simp [MacQ.wCheck]) h

omit st A t in
/-- The bound on forging a MAC with `qH` hash queries, `n` calls of the holder and `qV` checks. Classical queries
count only if they start with eight zero bytes. -/
theorem macAdv_qrom' (A : (qrom R1 M).Adv MacQ MacQ.Ans α) {qH n qV : ℕ}
    (hH : A.Cost (Sum.elim (Sum.elim (qrom R1 M).cost wZero) fun _ => 0) qH)
    (hn : Calls A (fun _ => 1) n) (hV : Calls A MacQ.wCheck qV) :
    macAdv roMac A ≤ qErr qH n + qV / 2 ^ num(digestBits) := by
  have hc := kdf_rt (pt := pre) (fun _ _ _ _ => pre_inj) (c := once A) (T := qH) (n := n)
    (Cost.map (Cost.sim ?_ hH _) _) (Cost.map (Cost.sim ?_ hn _) _) (· = true)
  rotate_left
  · rintro ((o | q) | q) s
    · exact ((Cost.ask _).map _).mono (by cases o <;> exact le_rfl)
    · exact ((Cost.ask _).map _).mono (by
        simp only [wOra]; split
        · rename_i h; obtain ⟨k, m, rfl⟩ := h; exact (if_pos (by simp [Hash.wordAt, pre]; rfl)).ge
        · exact Nat.zero_le _)
    · simp only [cached]; split
      exacts [.pure .., (Cost.ask _).map _]
  · rintro (x | q) s
    · exact (Cost.ask _).map _
    · simp only [cached]; split
      exacts [.pure .., (Cost.ask _).map _]
  simp only [← qrom_run_eq_law] at hc
  have ideal : ∀ {v : ℕ}, Calls A MacQ.wCheck v → Pr ((qrom R1 M).run (Prod.fst <$> (once A).sim
      (kdfP fun _ => coin (PMF.uniformOfFintype Block)) [])) (· = true) ≤ v / 2 ^ num(digestBits) := fun h =>
    Pr_bind_le _ _ _ fun t _ => (ideal_once _ A t).trans (priv_le _ h t)
  refine le_trans ?_ (of_amplitude hc.1 (ideal (checks_le hn)) (ideal hV))
  · rw [macAdv, withMac, pr_bind_ex, pr_bind_ex, ex_unif_equiv (Equiv.funUnique (Fin 1) Key).symm]
    refine ex_mono _ fun k _ => ?_
    have hp : (qrom R1 M).Pointwise fun _ => True := Pointwise.rom.extend ..
    refine (hp.pr_le (ε := 0) fun H _ τ e t => ?_).trans_eq (add_zero _)
    rw [at_run, add_zero]
    erw [at_run]
    refine le_trans (le_of_eq ?_) (real_once ((qrom R1 M).at H e t).step A t k fun _ _ => rfl)
    rw [serve_eq_drive, drive]
    erw [run_sim]
    simp only [Pr_map]
    congr 2; funext q s
    rcases q with x | q
    · simp only [compose, driveH, side, run_map, run_ask, PMF.map_comp]; rfl
    · refine (congrArg (PMF.map _) (at_hon H e t _ _)).trans ?_
      simp only [side, holder_eval, PMF.pure_map]

end Sylvanite.Tok.MacRom
