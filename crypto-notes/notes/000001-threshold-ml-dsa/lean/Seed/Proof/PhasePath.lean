import Seed.Proof.PhaseBase
/-! # The game as a tree, tables with no shift, and later states -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

theorem law_both {Q St : Type} {R : Q → Type} (step : Q → St → St) (init : St) (reply : St → (x : Q) → R x)
    (E : α → St → Prop) (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun x s => .pure (reply s x, step x s)) p (xs.foldr step init)).map fun r => E r.1 r.2) True =
      Tree.val (fun ys x => reply (ys.foldr step init) x) (fun a ys => if E a (ys.foldr step init) then 1 else 0) p
          xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [lawWith, Tree.val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (xs.foldr step init) <;> simp [hE]
  | draw q k ih => simp only [lawWith, Tree.val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [lawWith, Tree.val, PMF.pure_bind]
    exact ih _ (x :: xs)
theorem play_eq (real : Bool) (𝒜 : w.Adversary α) (E : α → w.Draws → w.State → Prop) :
    play real 𝒜 E = (Tree.prob (rep real) 𝒜 fun a z xs => E a z (after real z xs)).toReal := by
  unfold play chance Tree.prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_both (fun x σ => step z σ real x) w.init (fun σ => reply z σ real) (fun a s => E a z s) 𝒜 []

theorem after_cons (real : Bool) (x : w.Call) : after real z (x :: xs) = step z (after real z xs) real x := rfl
theorem tables_zero {δ : w.Shift} (h : δ.poly = 0) : tables z δ = raw z := by
  simp only [tables, raw, h, Pi.zero_apply, map_zero, neg_zero, Prod.mk_zero_zero, ite_self, add_zero, sub_zero]
theorem env_zero {δ : w.Shift} (h : δ.tail = none) : env δ = env0 z := by
  funext j
  simp only [env, env0, h, Option.getD_none]
theorem clean_none (h : σ.shift.tail = none) (j : F) : clean σ j = σ := by
  unfold clean
  rw [h]
/-- A round on a state with no shift. -/
theorem out_cases (h : σ.shift.poly = 0 ∧ σ.shift.tail = none) {j : F} {x : Inbox F w.τ} {o} (ho : out z σ j x = some
    o) :
    j ∈ w.base.committee ∧ j ∉ w.first ∧ j ∉ σ.corrupt ∧
      round w.plan (raw z) (env0 z j) (σ.mem j) (filtered σ x) = some o := by
  unfold out at ho
  obtain ⟨⟨h1, h2, -⟩, ho⟩ := Option.ite_none_right_eq_some.1 ho
  rw [tables_zero h.1, env_zero (z := z) h.2] at ho
  exact ⟨(mem_sdiff.1 h1).1, (mem_sdiff.1 h1).2, h2, ho⟩
theorem out_fail {j : F} {x : Inbox F w.τ} {o} (ho : out z σ j x = some o) : ¬ Fail σ j x := by
  unfold out at ho
  exact (Option.ite_none_right_eq_some.1 ho).1.2.2.2
theorem under_sig {x : Inbox F w.τ} {c : Ctx w.τ} {s : Step} {i : F} {a}
    (h : (under (filtered σ x) c).1 s i = some a) : a.1.step = s ∧ Sig σ i c a.1 := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hu
  obtain ⟨-, h3⟩ := Option.filter_eq_some_iff.1 h1
  rw [of_decide_eq_true h2] at h3
  exact of_decide_eq_true (p := Counts σ c s i u.2.1) h3
theorem under_sig₂ {x : Inbox F w.τ} {c : Ctx w.τ} {s : Step} {i : F} {a}
    (h : (under (filtered σ x) c).2 s i = some a) : a.step = s ∧ Sig σ i c a := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hu
  obtain ⟨-, h3⟩ := Option.filter_eq_some_iff.1 h1
  rw [of_decide_eq_true h2] at h3
  exact of_decide_eq_true (p := Counts σ c s i u.2) h3
theorem heard_sig {j : F} {x : Inbox F w.τ} {s : Step} {i : F} {a} (h : heard σ j x s i = some a) :
    a.1.step = s ∧ Sig σ i (context w.plan (σ.mem j) s) a.1 := under_sig h

/-- In the real world goOn sets the secret alone. -/
theorem before_real (j : F) (x : Inbox F w.τ) : ∃ s, before z σ true j x = { σ with secret := s } := by
  unfold before
  split
  · split_ifs
    · unfold goOn
      rw [if_pos (rfl : true = true)]
      split_ifs <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem secret_record (j : F) (x : Inbox F w.τ) : (record z σ j x).secret = σ.secret := by
  unfold record
  split <;> rfl
theorem before_of_ne (real : Bool) (h : σ.secret ≠ none) (j : F) (x : Inbox F w.τ) : before z σ real j x = σ := by
  unfold before
  split
  · rw [if_neg fun a => h a.2]
  · rfl
theorem secret_step (real : Bool) (x : w.Call) (h : σ.secret ≠ none) : (step z σ real x).secret = σ.secret := by
  cases x <;> simp only [step] <;> (try split_ifs) <;> (try rfl)
  rw [secret_record, before_of_ne real h]
theorem before_same (j : F) (x : Inbox F w.τ) (h : (before z σ false j x).secret.join = none) :
    before z σ false j x = before z σ true j x := by
  unfold before at h ⊢
  split at h
  · split_ifs at h ⊢
    · unfold goOn at h ⊢
      rw [if_neg Bool.false_ne_true] at h ⊢
      rename_i m _ _ _
      by_cases c : f < #(m.out ∪ σ.exposed)
      · rw [if_pos c, if_pos c]
      · rw [if_neg c] at h
        cases h
    · rfl
  · rfl
theorem join_step (real : Bool) (x : w.Call) (h : (step z σ real x).secret.join = none) : σ.secret.join = none := by
  by_cases e : σ.secret = none
  · rw [e]; rfl
  · rwa [secret_step real x e] at h
/-- The two worlds are one until the simulator moves. -/
theorem after_same (h : (after false z xs).secret.join = none) : after false z xs = after true z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [after_cons] at h
    rw [after_cons, after_cons, ← ih (join_step false x h)]
    cases x <;> try rfl
    simp only [step, secret_record] at h ⊢
    rw [before_same _ _ h]

/-- σ' is a later state. -/
structure _root_.Seed.Phase.Core.State.Le (σ σ' : w.State) : Prop where
  corrupt : σ.corrupt ⊆ σ'.corrupt
  exposed : σ.exposed ⊆ σ'.exposed
  log : σ.log ⊆ σ'.log
  fixed : σ.fixed ⊆ σ'.fixed
theorem _root_.Seed.Phase.Core.State.Le.refl (σ : w.State) : σ.Le σ := ⟨Subset.rfl, Subset.rfl, List.Subset.refl _,
    List.Subset.refl _⟩
theorem _root_.Seed.Phase.Core.State.Le.trans {σ'' : w.State} (h : σ.Le σ') (h' : σ'.Le σ'') : σ.Le σ'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, List.Subset.trans h.3 h'.3, List.Subset.trans h.4 h'.4⟩
theorem le_before (real : Bool) (j : F) (x : Inbox F w.τ) : (before z σ real j x).corrupt = σ.corrupt ∧
    (before z σ real j x).exposed = σ.exposed ∧ (before z σ real j x).log = σ.log ∧
    (before z σ real j x).fixed = σ.fixed ∧ (before z σ real j x).wiped = σ.wiped := by
  unfold before
  split
  · split_ifs
    · unfold goOn
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem le_step (real : Bool) (x : w.Call) : σ.Le (step z σ real x) := by
  cases x <;> simp only [step] <;> (try split_ifs) <;> try exact .refl _
  · exact ⟨subset_insert _ _, Subset.rfl, List.Subset.refl _, List.Subset.refl _⟩
  · exact ⟨subset_insert _ _, subset_insert _ _, List.Subset.refl _, List.Subset.refl _⟩
  · exact ⟨Subset.rfl, Subset.rfl, List.Subset.refl _, List.Subset.refl _⟩
  · rename_i j x
    obtain ⟨h1, h2, h3, h4, -⟩ := le_before (z := z) (σ := σ) real j x
    unfold record
    split
    · exact ⟨h1.ge, h2.ge, h3 ▸ List.Subset.refl _, h4 ▸ List.Subset.refl _⟩
    · exact ⟨h1.ge, h2.ge, h3 ▸ List.subset_append_right _ _, h4 ▸ List.Subset.refl _⟩
  · exact ⟨Subset.rfl, Subset.rfl, List.Subset.refl _, List.subset_cons_self _ _⟩
theorem le_after (real : Bool) (h : ys <:+ xs) : (after real z ys).Le (after real z xs) := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact .refl _
  | cons x t ih => exact ih.trans (le_step real x)
end Seed.Phase.Game
