import LowerBounds.Votes.Proof.Cert.Adversary
/-! The adversary follows the process. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}
variable {W : World Ω Party S X Pub m} {s QV QE : ℕ} (Sc : Scheme W O Y s QV QE)
  {θ : ℝ} {capT g : ℕ} {ω₀ : Ω} {d : Pub} {π : Fin m → Y}

theorem advT_test {E : Finset Ω} {q : Fin m × X} (h : W.cand θ E = some q) {nt ns : ℕ} (hn : nt < capT) :
    advT Sc θ capT g ω₀ d π E nt ns = .call (.inl q) fun y =>
      if y = π q.1 then advT Sc θ capT g ω₀ d π (E.filter fun u => W.x q.1 u = q.2) (nt + 1) ns
      else advT Sc θ capT g ω₀ d π (E.filter fun u => ¬ W.x q.1 u = q.2) (nt + 1) ns := by
  rw [advT]; split <;> simp_all

theorem advT_giveT {E : Finset Ω} {q : Fin m × X} (h : W.cand θ E = some q) {nt ns : ℕ} (hn : ¬ nt < capT) :
    advT Sc θ capT g ω₀ d π E nt ns = .out fun _ => false := by
  rw [advT]; split <;> simp_all

theorem advT_read {E : Finset Ω} {a : Fin m} (h : W.cand θ E = none) (h' : W.firstU E = some a) {nt ns : ℕ}
    (hn : ns < g) : advT Sc θ capT g ω₀ d π E nt ns =
      .rd (W.own a) fun σ => advT Sc θ capT g ω₀ d π (E.filter fun u => W.st (W.own a) u = σ) nt (ns + 1) := by
  rw [advT]; split <;> simp_all <;> split <;> simp_all

theorem advT_giveS {E : Finset Ω} {a : Fin m} (h : W.cand θ E = none) (h' : W.firstU E = some a) {nt ns : ℕ}
    (hn : ¬ ns < g) : advT Sc θ capT g ω₀ d π E nt ns = .out fun _ => false := by
  rw [advT]; split <;> simp_all <;> split <;> simp_all

theorem advT_enc {E : Finset Ω} (h : W.cand θ E = none) (h' : W.firstU E = none) {nt ns : ℕ} :
    advT Sc θ capT g ω₀ d π E nt ns = Adv.ofAlg (Sc.enc d (xOf W ω₀ E)) := by
  rw [advT]; split <;> simp_all <;> split <;> simp_all

theorem ofAlg_bnd {P C : Type} : ∀ (A : Alg P Y C) (q : ℕ), A.Bound q →
    ∀ q' r, q ≤ q' → (Adv.ofAlg A : Adv Party S P Y C).Bnd q' r := by
  intro A
  induction A with
  | ret c => intros; simp [Adv.ofAlg, Adv.Bnd]
  | ask p k ih =>
    intro q hq q' r hqq
    obtain ⟨q0, rfl, hk⟩ := Alg.bound_ask.1 hq
    simp only [Adv.ofAlg, Adv.Bnd]
    exact ⟨by omega, fun y => ih y q0 (hk y) _ r (by omega)⟩

theorem ofAlg_run {P C : Type} (st : Party → S) (G : P → Y) : ∀ A : Alg P Y C,
    (Adv.ofAlg A : Adv Party S P Y C).run st G = A.run G := by
  intro A
  induction A with
  | ret c => rfl
  | ask p k ih => simp only [Adv.ofAlg, Adv.run, Alg.run_ask]; exact ih _

theorem advT_bnd : ∀ (n : ℕ) (E : Finset Ω), E.card = n → ∀ nt ns, nt ≤ capT → ns ≤ g →
    (advT Sc θ capT g ω₀ d π E nt ns).Bnd (capT - nt + QE) (g - ns) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE nt ns hnt hns
    cases hc : W.cand θ E with
    | some q =>
      by_cases hn : nt < capT
      · rw [advT_test Sc hc hn]
        simp only [Adv.Bnd]
        refine ⟨by omega, fun y => ?_⟩
        have e : capT - nt + QE - 1 = capT - (nt + 1) + QE := by omega
        rw [e]
        split_ifs
        · exact ih _ (hE ▸ W.filter_eq_lt hc) _ rfl _ _ (by omega) hns
        · exact ih _ (hE ▸ W.filter_ne_lt hc) _ rfl _ _ (by omega) hns
      · rw [advT_giveT Sc hc hn]; simp [Adv.Bnd]
    | none =>
      cases hf : W.firstU E with
      | some a =>
        by_cases hn : ns < g
        · rw [advT_read Sc hc hf hn]
          simp only [Adv.Bnd]
          refine ⟨by omega, fun σ => ?_⟩
          have e : g - ns - 1 = g - (ns + 1) := by omega
          rw [e]
          exact ih _ (hE ▸ W.filter_st_lt (W.firstU_some hf).1 σ) _ rfl _ _ hnt (by omega)
        · rw [advT_giveS Sc hc hf hn]; simp [Adv.Bnd]
      | none =>
        rw [advT_enc Sc hc hf]
        exact ofAlg_bnd _ QE (Sc.enc_bnd _ _) _ _ (by omega)

theorem advT_run (ω : Ω) (p : Fin m → Y) (F : Pt m X O → Y) : ∀ (n : ℕ) (E : Finset Ω), E.card = n →
    ∀ nt ns, ω ∈ E → ¬ W.fp θ ω p F E → (W.greedy θ E ω).1 + nt ≤ capT → (W.greedy θ E ω).2 + ns ≤ g →
    (advT Sc θ capT g ω₀ (W.pub ω) p E nt ns).run (fun i => W.st i ω) (gOf W ω p F) =
      (Sc.enc (W.pub ω) fun a => W.x a ω).run (gOf W ω p F) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE nt ns hω hfp hT hS
    cases hc : W.cand θ E with
    | some q =>
      have hg := W.greedy_some hc ω
      rw [hg] at hT hS
      simp only at hT hS
      rw [advT_test Sc hc (by omega)]
      simp only [Adv.run]
      have hfp' := (W.fp_some hc).not.1 hfp
      push Not at hfp'
      by_cases hx : W.x q.1 ω = q.2
      · have hy : gOf W ω p F (.inl q) = p q.1 := by
          obtain ⟨a, v⟩ := q; simp only at hx; simp [gOf, hx]
        rw [hy, if_pos rfl]
        have hE' : (E.filter fun u => W.x q.1 u = q.2) = W.cstep θ E ω := by
          unfold World.cstep; rw [hc]; ext u; simp [hx]
        rw [hE']
        exact ih _ (hE ▸ W.cstep_lt hc ω) _ rfl _ _ (W.mem_cstep hω) hfp'.2 (by omega) (by omega)
      · have hy : gOf W ω p F (.inl q) = F (.inl q) := by
          obtain ⟨a, v⟩ := q; simp only at hx; simp [gOf, hx]
        have hne : F (.inl q) ≠ p q.1 := hfp'.1 hx
        rw [hy, if_neg hne]
        have hE' : (E.filter fun u => ¬ W.x q.1 u = q.2) = W.cstep θ E ω := by
          unfold World.cstep; rw [hc]; ext u; simp [hx]
        rw [hE']
        exact ih _ (hE ▸ W.cstep_lt hc ω) _ rfl _ _ (W.mem_cstep hω) hfp'.2 (by omega) (by omega)
    | none =>
      cases hf : W.firstU E with
      | some a =>
        have hg := W.greedy_state hc hf ω
        rw [hg] at hT hS
        simp only at hT hS
        rw [advT_read Sc hc hf (by omega)]
        simp only [Adv.run]
        have hfp' := (W.fp_state hc hf).not.1 hfp
        have e : (E.filter fun u => W.st (W.own a) u = W.st (W.own a) ω) = W.addSt E (W.own a) ω := rfl
        rw [e]
        exact ih _ (hE ▸ W.addSt_lt (W.firstU_some hf).1 ω) _ rfl _ _ (by simp [World.addSt, hω]) hfp'
          (by omega) (by omega)
      | none =>
        rw [advT_enc Sc hc hf, ofAlg_run]
        have hall := W.firstU_none hf
        have hx : xOf W ω₀ E = fun a => W.x a ω := by
          funext a; unfold xOf; rw [dif_pos ⟨ω, hω⟩]
          exact hall a _ (⟨ω, hω⟩ : E.Nonempty).choose_spec ω hω
        rw [hx]

end
end LowerBounds.Votes.Cert
