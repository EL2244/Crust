import Graupel.Flat.Proof.Peeks.Late
import Common.Hops.Proof.LawVal
/-! # Flat Graupel: the uses of the box multiply -/
noncomputable section
namespace Graupel.Flat.Peeking
open Classical Function Common Graupel.Flat.Signer
open Graupel.Proof.Sign (Caps)
open Graupel.Rejection (idealBlock)
open scoped ENNReal
variable {γ ρ : Type} (C : Caps)

/-- Two hosts differ only at steps that lower a count on the state. -/
theorem renyi_count {Q α σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {a : ℝ} (ha : 1 < a) {r : ℝ≥0∞}
    (r1 : 1 ≤ r) (left : σ → ℕ) (step : ∀ x s, (h x s = h' x s ∧ ∀ y ∈ (h x s).support, left y.2 ≤ left s) ∨
      (renyi a (h x s) (h' x s) ≤ r ∧ ∀ y ∈ (h x s).support, left y.2 < left s)) (p : Prog Q R α) :
    ∀ s, renyi a (lawWith h p s) (lawWith h' p s) ≤ r ^ left s := by
  induction p with
  | ret b => intro s; rw [lawWith_ret, lawWith_ret, renyi_self ha]; exact one_le_pow₀ r1
  | draw d k ih => intro s; rw [lawWith_draw, lawWith_draw]; exact renyi_bind_right ha d fun b _ => ih b s
  | ask x f ih =>
    intro s
    rw [lawWith_ask, lawWith_ask]
    rcases step x s with ⟨e, l⟩ | ⟨e, l⟩
    · rw [← e]
      exact renyi_bind_right ha _ fun y hy => (ih y.1 y.2).trans (pow_le_pow_right₀ r1 (l y hy))
    · obtain ⟨y, hy⟩ := (h x s).support_nonempty
      obtain ⟨m, hm⟩ : ∃ m, left s = m + 1 := ⟨left s - 1, by have := l y hy; omega⟩
      rw [hm, pow_succ']
      exact (renyi_bind_le_mul ha _ _ fun y hy => (ih y.1 y.2).trans
        (pow_le_pow_right₀ r1 (by have := l y hy; omega))).trans (mul_le_mul_left e _)

theorem use_cases (d : Option (PMF Coins)) (no k) (s : Kept γ) : (∀ g : Coins → PMF ρ, use C d no k g s = .pure (none, s)) ∨
    ∃ e, d = some e ∧ s.2.length < C.tries ∧
      ∀ g : Coins → PMF ρ, use C d no k g s = (e.bind g).map fun v => (some v, s.1, (no, k) :: s.2) := by
  by_cases h : (no, k) ∉ s.2 ∧ s.2.length < C.tries
  · rcases d with _ | e
    · exact .inl fun g => if_pos h
    · exact .inr ⟨e, rfl, h.2, fun g => if_pos h⟩
  · exact .inl fun g => if_neg h

theorem renyi_host (μ : PMF γ) (n : γ → Fin 7 → Pair) (D : γ → Fin 7 → PMF Coins) {a : ℝ} (ha : 1 < a) {r : ℝ≥0∞}
    (r1 : 1 ≤ r) (hr : ∀ c k x, renyi a ((D c k).map (opened x)) (unif _) ≤ r) (p : Prog Peek Peek.Reply Bool) :
    renyi a (lawWith (host C μ n D true) p ([], [])) (lawWith (host C μ n D false) p ([], [])) ≤ r ^ C.tries := by
  refine renyi_count ha r1 (fun s : Kept γ => C.tries - s.2.length) (fun x s => ?_) p ([], [])
  rcases x with nb | ⟨no, k⟩ | ⟨no, k, x⟩
  · refine .inl ⟨rfl, fun y hy => ?_⟩
    simp only [host] at hy
    split_ifs at hy
    · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; rfl
  · refine .inl ⟨rfl, fun y hy => ?_⟩
    rcases use_cases (ρ := Coins) C (s.1[no]?.map (D · k)) no k s with e | ⟨d, -, l, e⟩ <;> rw [host, e] at hy
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; rfl
    · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact Nat.sub_le_sub_left (Nat.le_succ _) _
  · rcases use_cases (ρ := Fin P4) C (s.1[no]?.map (D · k)) no k s with e | ⟨d, hd, l, e⟩ <;> simp only [host, e]
    · exact .inl ⟨trivial, fun y hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; rfl⟩
    · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      refine .inr ⟨(renyi_map ha ..).trans ?_, fun y hy => ?_⟩
      · rw [show shown false x = fun _ => unif _ from rfl, PMF.bind_const]
        exact hr c k x
      · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact Nat.sub_lt_sub_left l (Nat.lt_succ_self _)

theorem lazy_closed {α : Type} (ν : (e : Empty) → PMF (Nothing e)) (p : Prog Empty Nothing α) (T) :
    lazy ν p T = fixed (fun _ => ()) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask e => exact e.elim
theorem fixed_drawn {α β : Type} (p : PMF α) (f : α → β) :
    fixed (fun _ => ()) (f <$> sample p : Prog Empty Nothing β) = p.map f := rfl
theorem opened_coins (b k x) : opened x (coinsOf b k) = modP4 (exponentialNoise b k + mask (maskBits b k) + x) :=
  Proof.Plan.residue_eq.2 (by
    rw [coinsOf, Proof.Plan.residue_cast, add_assoc, Int.emod_add_emod, add_assoc])

theorem chance_peeks (real B) : (peeks C real).chance B =
    (worth C idealBlock nonce (fun b k => .pure (coinsOf b k)) real (B ()) ([], [])).toReal := by
  refine (Hop.chance_on ..).trans (congrArg _ ?_)
  rw [lazy_closed, Hop.play, Hop.fixed_bind, Hop.bind_true]
  refine (avg_pure _ _).trans ((Hop.fixed_run _ _ (fun b _ => pure b) _ _).trans ?_)
  show _ = Hop.val (host C idealBlock nonce (fun b k => .pure (coinsOf b k)) real) (fun b _ => Hop.indB b) (B ()) ([], [])
  refine congrArg₂ (Hop.val · · (B ()) ([], [])) ?_ ?_
  · funext x s
    rcases x with nb | ⟨no, k⟩ | ⟨no, k, x⟩
    · simp only [host]
      split_ifs <;> rfl
    · simp only [host, use]
      rcases s.1[no]? with _ | b
      · simp only [Option.map_none, Option.elim_none, ite_self]; rfl
      · simp only [Option.map_some, Option.elim_some, PMF.pure_bind, PMF.pure_map]
        split_ifs <;> rfl
    · simp only [host, use]
      rcases s.1[no]? with _ | b
      · simp only [Option.map_none, Option.elim_none, ite_self]; rfl
      · simp only [Option.map_some, Option.elim_some, PMF.pure_bind, shown, opened_coins]
        split_ifs <;> rfl
  · funext b s
    show PMF.pure b true = _
    cases b <;> simp [Hop.indB]

theorem factor {T : ℕ} (h : T ≤ 2 ^ 60) :
    (ENNReal.ofReal (1 + 4095 * 0.0384 / 2 ^ 60)) ^ T ≤ ENNReal.ofReal 1.04 ^ (4095 : ℝ) := by
  rw [← ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp 0.0384 ≤ 1.04 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have t : (T : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h
  calc _ ≤ Real.exp (4095 * 0.0384 / 2 ^ 60) ^ T :=
        pow_le_pow_left₀ (by norm_num) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _
    _ ≤ Real.exp 0.0384 ^ (4095 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_mul, Real.exp_le_exp]; linarith
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le e (by norm_num)

theorem peeks_of (split : Splits) (once : OneUse) : Peeks := fun C B sized => by
  obtain ⟨γ, μ, n, m, even, law⟩ := split
  have e (real) : worth C idealBlock nonce (fun b k => .pure (coinsOf b k)) real (B ()) ([], []) =
      worth C μ n (fun c k => paired (m c k)) real (B ()) ([], []) := by
    rw [agree C (n' := Prod.fst) (D' := sure) (fun b => (nonce b, coinsOf b)) (fun _ => rfl) (fun _ => rfl) _ _ ([], [])
      ⟨rfl, rfl, fun _ _ _ => rfl⟩, law, ← late C n _ μ]
    exact (mean_pure ([] : List Seen) fun l => worth C _ Prod.fst sure real (B ()) (l, [])).symm
  have R := (renyi_host C μ n (fun c k => paired (m c k)) (a := 4096) (by norm_num) (ENNReal.one_le_ofReal.2 (by norm_num))
    (fun c k x => once _ (even c k) x) (B ())).trans (factor sized.tries)
  have one (b : Bool) : Hop.indB b ≤ 1 := by cases b <;> simp [Hop.indB]
  have fin : ENNReal.ofReal 1.04 ^ (4095 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have H := (mean_le_renyi (by norm_num) (ne_top_of_le_ne_top fin R) (φ := fun r => Hop.indB r.1) fun r => one r.1).trans
    (mul_le_mul_left (ENNReal.rpow_le_rpow R (by norm_num)) _)
  rw [← ENNReal.rpow_mul, show (4095 : ℝ) * 4096⁻¹ = 4095 / 4096 by norm_num, show (1 : ℝ) - 4096⁻¹ = 4095 / 4096 by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at H
  rw [chance_peeks, chance_peeks, e, e]
  refine (ENNReal.toReal_mono ?_ H).trans_eq ?_
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ne_top _ fun r => one r.1))
  · rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]; rfl
end Graupel.Flat.Peeking
