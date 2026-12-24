import Model.Skel.Multi
namespace E2E.QK
open Skel Skel.Dist Skel.Prog
variable {Q A α σ ρ : Type}

theorem run_post {st st' : Step σ Q A} {Post : σ → Prop}
    (h : ∀ s q, Post s → Eqv (st' s q) (st s q) ∧ ∀ r, (st s q).Supp r → Post r.2)
    (T : Prog Q A α) (s : σ) (hs : Post s) (g : α × σ → Rat) : (T.run st' s).E g = (T.run st s).E g := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih =>
    simp only [run, E_bind]
    rw [(h s q hs).1]
    exact E_congr_supp fun r hr => ih r.1 r.2 ((h s q hs).2 r hr)
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ fun b => ih b s hs

theorem plant_eq (d : Dist ρ) (hd : d.mass = 1) {st : Step σ Q A} {st' : ρ → Step σ Q A} {Pre Post : σ → Prop}
    (post : ∀ x s q, Post s → Eqv (st' x s q) (st s q) ∧ ∀ r, (st s q).Supp r → Post r.2)
    (pre : ∀ s q, Pre s → ((∀ x, Eqv (st' x s q) (st s q)) ∧ ∀ r, (st s q).Supp r → Pre r.2) ∨
      (Eqv (d.bind fun x => st' x s q) (st s q) ∧ ∀ x r, (st' x s q).Supp r → Post r.2))
    (T : Prog Q A α) (s : σ) (hs : Pre s) (g : α × σ → Rat) :
    (T.run st s).E g = d.E fun x => (T.run (st' x) s).E g := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure, E_const, hd, Rat.one_mul]
  | ask q k ih =>
    simp only [run, E_bind]
    rcases pre s q hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [E_congr_supp fun r hr => ih r.1 r.2 (h2 r hr), E_comm]
      exact E_congr _ fun x => (h1 x _).symm
    · rw [← h1, E_bind]
      exact E_congr _ fun x => E_congr_supp fun r hr => (run_post (post x) _ _ (h2 x r hr) g).symm
  | coin c k ih => simp only [run, E_bind]; rw [E_congr _ fun b => ih b s hs, E_comm]

theorem plant_le (d : Dist ρ) (hd : d.mass = 1) {st : Step σ Q A} {st' : ρ → Step σ Q A} {Pre : σ → Prop} (c : Q → Nat)
    {γ ε : Rat} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) {g : α → Rat} (hg : Test g)
    (pre : ∀ s q, Pre s →
      ((∀ r, (st s q).Supp r → Pre r.2) ∧ ∀ F : ρ → A × σ → Rat, (∀ x, Test (F x)) →
        (st s q).E (fun r => d.E fun x => F x r) ≤ d.E (fun x => (st' x s q).E (F x)) + c q * γ) ∨
      ∀ k : A → Prog Q A α, (st s q).E (fun r => ((k r.1).run st r.2).E fun z => g z.1) ≤
        d.E (fun x => (st' x s q).E fun r => ((k r.1).run (st' x) r.2).E fun z => g z.1) + ε)
    (T : Prog Q A α) (n : Nat) (hT : Budget c T n) (s : σ) (hs : Pre s) :
    (T.run st s).E (fun z => g z.1) ≤ d.E (fun x => (T.run (st' x) s).E fun z => g z.1) + (ε + n * γ) := by
  have nn : ∀ m : Nat, (0 : Rat) ≤ m * γ := fun m => Rat.mul_nonneg Rat.natCast_nonneg hγ
  induction T generalizing s n with
  | ret x =>
    simp only [run, E_pure, E_const, hd, Rat.one_mul]
    have := nn n; grind
  | ask q k ih =>
    simp only [run, E_bind]
    rcases pre s q hs with ⟨h1, h2⟩ | h
    · have a := E_mono_supp (d := st s q) fun r hr => ih r.1 (n - c q) (hT.2 r.1) r.2 (h1 r hr)
      rw [E_add, E_const] at a
      have b := h2 (fun x r => ((k r.1).run (st' x) r.2).E fun z => g z.1) fun x r =>
        ⟨E_nonneg _ fun z => (hg z.1).1, E_test_le_one _ (g := fun z : α × σ => g z.1) fun z => hg z.1⟩
      have m := (st s q).mass_le_one
      have p : 0 ≤ ε + ((n - c q : Nat) : Rat) * γ := Rat.add_nonneg hε (nn _)
      have e : ((n - c q : Nat) : Rat) + (c q : Nat) = n := by rw [← Rat.natCast_add, Nat.sub_add_cancel hT.1]
      have m' := Rat.mul_le_mul_of_nonneg_right m p
      have e' : ((n - c q : Nat) : Rat) * γ + (c q : Nat) * γ = n * γ := by rw [← Rat.add_mul, e]
      grind
    · have := h k; have := nn n; grind
  | coin e k ih =>
    simp only [run, E_bind]
    have a := E_mono_supp (d := e) fun b hb => ih b n (hT b hb) s hs
    rw [E_add, E_const, E_comm] at a
    have m' := Rat.mul_le_mul_of_nonneg_right e.mass_le_one (Rat.add_nonneg hε (nn n))
    grind

theorem E_le_off {d : Dist ρ} {f f' : ρ → Rat} (bad : ρ → Bool) (h1 : ∀ x, f x ≤ 1) (h0 : ∀ x, 0 ≤ f' x)
    (h : ∀ x, bad x = false → f x ≤ f' x) : d.E f ≤ d.E f' + d.Pr bad := by
  rw [Dist.Pr, ← E_add]
  refine E_mono _ fun x => ?_
  have := h1 x; have := h0 x
  cases e : bad x
  · have := h x e; simp only [ind_false]; grind
  · simp only [ind_true]; grind

theorem Pr_mem_le {β : Type} [DecidableEq β] (d : Dist ρ) (f : ρ → β) {γ : Rat} (hγ : 0 ≤ γ)
    (h : ∀ b, d.Pr (fun x => decide (f x = b)) ≤ γ) (l : List β) : d.Pr (fun x => decide (f x ∈ l)) ≤ l.length * γ := by
  induction l with
  | nil => simp [Dist.Pr, E_zero]
  | cons b l ih =>
    have a : d.Pr (fun x => decide (f x ∈ b :: l)) ≤ d.Pr (fun x => decide (f x = b)) + d.Pr (fun x => decide (f x ∈ l)) := by
      simp only [Dist.Pr]; rw [← E_add]
      refine E_mono _ fun x => ?_
      have := ind_nonneg (decide (f x ∈ l)); have := ind_nonneg (decide (f x = b))
      by_cases e : f x = b
      · simp [e]; grind
      · by_cases e' : f x ∈ l <;> simp [e, e']
    have := h b
    rw [List.length_cons, Rat.natCast_add, Rat.add_mul]
    simp only [Rat.natCast_ofNat, Rat.one_mul]; grind

end E2E.QK
