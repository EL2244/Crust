import IncrementalProofs.CutProcess
import IncrementalProofs.TWiseIndependence
/-! The hypotheses h0, DecOk and pairwise independence hold in the model; the cap; the acceptance bound with 4.84δ. -/
open Classical
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048
namespace IncrementalProofs
open Law Real Rev
section
variable {D Ω α Z Co B : Type} [Fintype D] [Fintype Ω] [Nonempty Ω] [Fintype Z] [Fintype Co] [Fintype B]
noncomputable def Rev.start (D Ω : Type) [Nonempty Ω] : Rev (id : (D → Ω) → D → Ω) Unit :=
  ⟨fun _ => (), fun _ => ∅, fun _ => Classical.arbitrary _, by simp⟩
/-- statements and glue coins z, hidden maker coins, S proofs y, public runs T: Φ ≤ S(p+1) -/
theorem frame_Phi [Nonempty B] (ζ : Law Z) (κ : Law Co) (y : Z × Co × (D → Ω) → B) {S p : ℕ} (hS : 0 < S)
    (hB : Fintype.card B ≤ (2 ^ (p+1)) ^ S) (T : (Σ _ : Z, Unit) × B → Loc D Ω α) :
    (((mix fun _ : Z => (start D Ω).lift Co).reveal y).run T).Phi (ζ.prod (κ.prod (RO D Ω)))
      ≤ S * (p + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, (p+1) * S = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  have h := Phi_proof (ζ.prod (κ.prod (RO D Ω))) (mix fun _ : Z => (start D Ω).lift Co) y (p := n)
    (by rwa [← pow_mul, hn] at hB)
  rw [Phi_fresh, Phi_lift, show (start D Ω).Phi (RO D Ω) = 0 from Phi_start _ (Push.refl _)] at h
  have e : ((p:ℝ) + 1) * S = n + 1 := by exact_mod_cast hn
  rw [Phi_run]
  linarith [kl_nonneg (ζ.prod (κ.prod (RO D Ω))) ((mix fun _ : Z => (start D Ω).lift Co).reveal y) T]

/-- run a tree, reading answers off tab from a string of n symbols -/
noncomputable def fill : Alg D (fun _ => Ω) α → (n : ℕ) → Finset D → (D → Ω) → (Fin n → Ω) → D → Ω
  | .ret _, _, _, v, _ => v
  | .ask _ _, 0, _, v, _ => v
  | .ask y k, n+1, T, v, σ => if y ∈ T then fill (k (v y)) n T v (Fin.tail σ)
      else fill (k (σ 0)) n (insert y T) (Function.update v y (σ 0)) (Fin.tail σ)
theorem push_cons (n : ℕ) : Push ((unif Ω).prod (unif (Fin n → Ω))) (unif (Fin (n+1) → Ω))
    (fun z => Fin.cons z.1 z.2) :=
  Push.equiv (Fin.consEquiv fun _ => Ω) fun _ => by simp [unif, Law.prod, pow_succ]
theorem push_upd (y : D) : Push ((unif Ω).prod (RO D Ω)) (RO D Ω) (fun z => Function.update z.2 y z.1) := by
  let e : Ω × (D → Ω) ≃ Ω × (D → Ω) := Function.Involutive.toPerm
    (fun z => (z.2 y, Function.update z.2 y z.1)) (by intro z; simp)
  exact (Push.equiv e fun _ => rfl).trans (Push.snd (unif Ω) (RO D Ω))
theorem fill_law (p : (D → Ω) → Prop) : ∀ (A : Alg D (fun _ => Ω) α) (n : ℕ) (T : Finset D) (v : D → Ω),
    A.Depth n → (∀ o o', (∀ x ∈ T, o x = v x) → (∀ x ∈ T, o' x = v x) → (∀ x ∈ A.trace o, o x = o' x) →
      p o → p o') → (unif (Fin n → Ω)).pr (fun σ => p (fill A n T v σ)) = (RO D Ω).pr fun G => p (ovr T v G)
  | .ret _, n, T, v, _, h => by
      rw [(RO D Ω).pr_congr (q := fun _ => p v) fun G =>
        ⟨h _ _ (fun _ => ovr_in) (fun _ _ => rfl) (by simp [Alg.trace]),
          h _ _ (fun _ _ => rfl) (fun _ => ovr_in) (by simp [Alg.trace])⟩]
      by_cases q : p v <;> simp [fill, pr, q, Law.one]
  | .ask _ _, 0, _, _, d, _ => d.elim
  | .ask y k, n+1, T, v, d, h => by
      rw [← push_cons n, ← push_upd y, pr_prod, pr_prod]
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      simp only [fill, Fin.tail_cons, Fin.cons_zero]
      split_ifs with hy
      · rw [fill_law p _ n T v (d _) fun o o' a b c => h o o' a b fun x hx => ?_]
        · congr; funext G; congr 1; funext x; unfold ovr; split_ifs with q
          · rfl
          · rw [Function.update_of_ne fun e : x = y => q (e ▸ hy)]
        · rcases List.mem_cons.1 hx with rfl | hx
          · rw [a x hy, b x hy]
          · exact c x (a y hy ▸ hx)
      · have u : ∀ x ∈ T, Function.update v y ω x = v x := fun x hx =>
          Function.update_of_ne (fun e : x = y => hy (e ▸ hx)) _ _
        rw [fill_law p _ n _ _ (d _) fun o o' a b c => h o o'
          (fun x hx => (a x (by simp [hx])).trans (u x hx)) (fun x hx => (b x (by simp [hx])).trans (u x hx))
          fun x hx => ?_]
        · congr; funext G; congr 1; funext x; unfold ovr
          by_cases e : x = y
          · simp [e, hy]
          · simp [e]
        · rcases List.mem_cons.1 hx with rfl | hx
          · rw [a x (by simp), b x (by simp)]
          · have := a y (by simp)
            rw [Function.update_self] at this
            exact c x (this ▸ hx)
/-- DecOk with strings of n symbols, for computations that are trees of depth n -/
theorem dec_ok {β : Type} (L : Loc D Ω β) (A : Alg D (fun _ => Ω) α) {n : ℕ} (d : A.Depth n)
    (hA : ∀ o, ∀ x ∈ L.pts o, x ∈ A.trace o) (T : Finset D) (v : D → Ω) (τ) :
    (unif (Fin n → Ω)).pr (fun σ => L.view (fill A n T v σ) = τ)
      = (RO D Ω).pr fun G => L.view (ovr T v G) = τ :=
  fill_law (fun o => L.view o = τ) A n T v d fun o o' _ _ c e =>
    ((L.view_eq o o').2 fun x hx => (c x (hA o x hx)).symm).trans e
/-- σ_0 + i σ_1 is pairwise independent -/
theorem tw_line {K I Y : Type} [Field K] [Fintype K] [Fintype Y] (ι : I → K) (hι : Function.Injective ι)
    (e : K ≃ Y) : TW (unif (Fin 2 → K)) (fun σ i => e (σ 0 + ι i * σ 1)) 2 := by
  intro s hs f
  rw [← Fintype.card_congr e, ← tw_poly ι hι (AddMonoidHom.id K) Function.surjective_id 2 s hs
    fun x => e.symm (f x)]
  simp [Equiv.eq_symm_apply, ev]
end

variable {W0 Fr X Co Pi Vc Z Y H I D Ω : Type} {M : ℕ} [Fintype W0] [Fintype Fr] [Fintype X] [Fintype Co]
  [Fintype Pi] [Nonempty Pi] [Fintype Vc] [Fintype Y] [Nonempty Y] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero M] (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M)
namespace Cfg
/-- rows among the first i steps -/
noncomputable def rows : ∀ i, (P.proc i).W → ℕ
  | 0, _ => 0
  | i+1, z => rows i z.2.2.2.2 + cond z.1 1 0
theorem rows_mom : ∀ (i : ℕ) (c : ℝ),
    ∑ w, (P.proc i).μ.w w * (P.rows i w - i / M + c) ^ 2 ≤ i / M + c ^ 2
  | 0, c => by simp [rows, ← Finset.sum_mul, Law.one]
  | i+1, c => by
      have q := (Push.right (coinM M) fun _ => ((Push.snd (P.β.prod P.ld) (P.proc i).μ1).trans
        (Push.snd _ _)).trans (Push.snd P.κ (P.proc i).μ)).sum fun z =>
          (((P.rows i z.2 + cond z.1 1 0 : ℕ) : ℝ) - (i + 1 : ℕ) / M + c) ^ 2
      refine (le_of_eq q).trans ?_
      rw [sum_prod, Fintype.sum_bool]
      have a := mul_le_mul_of_nonneg_left (rows_mom i (c + 1 - 1 / M)) ((coinM M).nn true)
      have b := mul_le_mul_of_nonneg_left (rows_mom i (c - 1 / M)) ((coinM M).nn false)
      refine le_trans (le_of_eq ?_) ((add_le_add a b).trans ?_)
      · congr 2 <;> exact Finset.sum_congr rfl fun w _ => by simp only [cond]; push_cast; ring
      · simp only [coinM, cond]; push_cast; rw [add_div]
        generalize (1:ℝ) / M = u; nlinarith [sq_nonneg u]
theorem cap {S i : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 1 / δ ^ 2 ≤ M) (hS : M ≤ S) (hi : i ≤ S * M) :
    (P.proc i).μ.pr (fun w => 3 * S < P.rows i w) ≤ δ := by
  have M0 : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 : (M:ℝ) ≤ S := by exact_mod_cast hS
  have h3 : (i:ℝ) / M ≤ S := by rw [div_le_iff₀ M0]; exact_mod_cast hi
  have := (Law.markov _ _ (fun _ => sq_nonneg _) (c := (2 * S) ^ 2) (fun w => 3 * S < P.rows i w)
    fun w h => by
      have h : (3 * S : ℝ) < P.rows i w := by exact_mod_cast h
      gcongr; linarith).trans (P.rows_mom i 0)
  rw [div_le_iff₀ (by positivity)] at hM
  have h2 : 1 ≤ S * δ := by nlinarith [mul_pos hδ hδ, Nat.cast_nonneg (α := ℝ) S]
  have S0 : (0:ℝ) < S := by linarith
  by_contra hn
  nlinarith [mul_lt_mul_of_pos_right (not_le.1 hn) (mul_pos S0 S0)]
/-- E max_u acc at cut i and column a; a string with more than 3S rows rejects all -/
noncomputable def valc (S i : ℕ) (a : Fin M) : ℝ := let t := P.proc i
  ∑ z, t.μ1.w z * if 3 * S < P.rows i z.2.2 then 0 else ∑ η, P.ν.w η *
    Finset.univ.sup' Finset.univ_nonempty (P.acc (t.tb (t.s.r z.2.2)) (a, z.1.1, η) z.1.2)
theorem valc_ge (S i : ℕ) (a : Fin M) :
    (P.proc i).vala a - (P.proc i).μ.pr (fun w => 3 * S < P.rows i w) ≤ P.valc S i a := by
  rw [← (Push.snd (P.lc.prod P.ξ) _).trans (Push.snd P.κ (P.proc i).μ), St.vala, pr,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases q : 3 * S < P.rows i z.2.2
  · rw [if_pos q, if_pos q, mul_zero, sub_nonpos]
    refine mul_le_of_le_one_right (Law.nn _ _) (P.ν.one ▸ Finset.sum_le_sum fun η _ =>
      mul_le_of_le_one_right (P.ν.nn η) (Finset.sup'_le _ _ fun u _ => ?_))
    exact P.β.one ▸ Finset.sum_le_sum fun v _ => mul_le_of_le_one_right (P.β.nn v) (pr_le_one _ _)
  · rw [if_neg q, if_neg q, sub_zero]

attribute [local irreducible] Law.pr St.vala valc in
/-- the acceptance bound, with the cap -/
theorem proc_accept_cap {S p : ℕ} {δ g : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5)
    (hM : (p + 1) / δ ^ 2 ≤ M) (hS : M ≤ S) (hp : Fintype.card Pi ≤ 2 ^ (p+1))
    (h0 : P.s0.Phi P.μ0 ≤ S * (p + 1)) (hd : P.DecOk) (hw : TW P.ν P.h 2)
    (hI : 1 ≤ δ * (Fintype.card I * (2:ℝ) ^ (-(2 * (p + 1) / δ + 1) / δ)))
    (hg : 1 - g ≤ (∑ a, ((P.lc.prod P.ξ).prod (P.κ.prod P.μ0)).pr (P.good a)) / M) :
    1 - g - 4.84 * δ ≤ (∑ i ∈ Finset.range (S * M), (∑ a, P.valc S i a) / M) / (S * M) := by
  have m0 := Nat.pos_of_ne_zero (NeZero.ne M)
  have M0 : (0:ℝ) < M := by exact_mod_cast m0
  have S0 : (0:ℝ) < S := by exact_mod_cast m0.trans_le hS
  have a := (P.proc_bounds hδ h5 hM (m0.trans_le hS) hp h0 hd hw hI hg).1
  have b := Finset.sum_le_sum (s := Finset.range (S * M)) (f := fun i => (∑ a, (P.proc i).vala a) / M - δ)
    (g := fun i => (∑ a, P.valc S i a) / M) fun i hi => by
      have c := P.cap hδ (by linarith) (le_trans (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) p]) hM) hS
        (Finset.mem_range.1 hi).le
      have := Finset.sum_le_sum (s := Finset.univ) fun a _ => (sub_le_sub_left c _).trans (P.valc_ge S i a)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at this
      rw [le_div_iff₀ M0, sub_mul, div_mul_cancel₀ _ M0.ne']; linarith
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul] at b
  rw [le_div_iff₀ (by positivity)] at a ⊢
  linarith
end Cfg

#print axioms frame_Phi
#print axioms dec_ok
#print axioms tw_line
#print axioms Cfg.proc_accept_cap
end IncrementalProofs
