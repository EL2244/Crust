import Sylvanite.Proof.Math.Sponge.Defs
import Sylvanite.Proof.Math.Sponge.Perms
/-! A run of the ideal world that ends in a `Full` state is at least as likely in the real world. -/
open ENNReal Classical
namespace Sylvanite
open PMF

/-- Drawing `t` uniformly is paid for by the factor `|T|`, if each `π` fits one `t` only. -/
theorem ex_fresh {T P : Type} [Fintype T] [Nonempty T] (U : PMF P) (a : ℝ≥0∞) (φ : P → T)
    [DecidableEq T] {g : T → ℝ≥0∞} {G : P → ℝ≥0∞}
    (h : ∀ t, g t ≤ a * Fintype.card T * Ex U fun π => if φ π = t then G π else 0) :
    Ex (uniformOfFintype T) g ≤ a * Ex U G := by
  have hc : (Fintype.card T : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (by simp)
  refine (ex_mono _ fun t _ => h t).trans_eq ?_
  have : ∀ x : ℝ≥0∞, (Fintype.card T : ℝ≥0∞)⁻¹ * (a * Fintype.card T * x) = a * x := fun x => by
    rw [mul_comm, mul_right_comm, mul_assoc a, hc, mul_one]
  simp only [Ex, uniformOfFintype_apply, this, ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun π => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (φ π) fun t ht => if_neg ht.symm, if_pos rfl]

namespace Sponge
variable {M R C α : Type} (S : Sponge M R C)

/-- The answers of the real world with the permutation `π`. -/
def world (π : Equiv.Perm (R × C)) :
    ∀ q : PermQ (R × C) ⊕ M, SumR (fun _ => R × C) (fun _ => R) q
  | .inl q => q.ans π
  | .inr m => S.hash π m

theorem model_run (D : PMF (Equiv.Perm (R × C))) (c : Prog M R C α) :
    (S.model D).run c = D.bind fun π => c.eval (S.world π) := by
  refine congrArg D.bind (funext fun π => ?_)
  induction c with
  | pure a => exact PMF.pure_map ..
  | query q k ih =>
    rcases q with q | m
    · exact (congrArg _ (PMF.pure_bind ..)).trans (ih _)
    · exact (congrArg _ (PMF.pure_bind ..)).trans (ih _)
  | sample p k ih => exact (PMF.map_bind ..).trans (congrArg p.bind (funext ih))

variable [DecidableEq M] {l : ℕ}

/-- `π` agrees with the pairs and with the oracle's table. -/
def Sat (π : Equiv.Perm (R × C)) (s : St M R C) : Prop :=
  Extends π s.1 ∧ ∀ m a, s.2.get m = some a → S.hash π m = a

variable [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C]

/-- The inverse of the probability of the values drawn so far. -/
noncomputable def wt (s : St M R C) : ℝ≥0∞ :=
  (Fintype.card (R × C) : ℝ≥0∞) ^ s.1.pairs.length * (Fintype.card R : ℝ≥0∞) ^ s.2.length *
    ((Fintype.card R : ℝ≥0∞)⁻¹) ^ S.asked s.1

/-- One step of the ideal world. -/
noncomputable def istep (l : ℕ) : ∀ q : PermQ (R × C) ⊕ M, St M R C →
    PMF (SumR (fun _ => R × C) (fun _ => R) q × St M R C) := (S.ideal l).step

theorem istep_inr (m : M) (s : St M R C) :
    S.istep l (.inr m) s = (ro (unif fun _ => R) m s.2).map fun o => (o.1, s.1, o.2) := rfl

theorem istep_inl (q) (s : St M R C) : S.istep l (.inl q) s =
    ((S.sim l q s.1).run (ro (unif fun _ => R)) s.2).map fun o => (o.1.1, o.1.2, o.2) := rfl

omit [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C] in
theorem Sat.of_cons {π} {t t' : Tab R C} {L : Log M fun _ => R} {x y}
    (h : S.Sat π (t', L)) (e : t'.pairs = (x, y) :: t.pairs) : S.Sat π (t, L) ∧ π x = y :=
  ⟨⟨fun p hp => h.1 p (e ▸ List.mem_cons_of_mem _ hp), h.2⟩, h.1 (x, y) (e ▸ List.mem_cons_self)⟩

omit [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C] in
theorem Sat.of_log {π} {t : Tab R C} {L : Log M fun _ => R} {m a}
    (h : S.Sat π (t, ⟨m, a⟩ :: L)) (e : L.get m = none) : S.Sat π (t, L) ∧ S.hash π m = a :=
  ⟨⟨h.1, fun m' a' h' => h.2 m' a' (Log.Le.cons e a m' a' h')⟩, h.2 m a (Log.get_cons_self ..)⟩

private theorem ite_le {p p' : Prop} {_ : Decidable p} {_ : Decidable p'} {a b : ℝ≥0∞} (h : p → p' ∧ a = b) :
    (if p then a else 0) ≤ if p' then b else 0 := by
  split_ifs with h₁ h₂
  · exact (h h₁).2.le
  · exact absurd (h h₁).1 h₂
  · exact zero_le
  · exact le_rfl

private theorem ite_le₂ {p p' p'' : Prop} {_ : Decidable p} {_ : Decidable p'} {_ : Decidable p''}
    {a b : ℝ≥0∞} (h : p → p' ∧ p'' ∧ a = b) :
    (if p then a else 0) ≤ if p' then if p'' then b else 0 else 0 := by
  by_cases hp : p
  · obtain ⟨h₁, h₂, h₃⟩ := h hp; simp [hp, h₁, h₂, h₃]
  · simp [hp]

private theorem ite_le₃ {p p' p'' p''' : Prop} {_ : Decidable p} {_ : Decidable p'}
    {_ : Decidable p''} {_ : Decidable p'''} {a b : ℝ≥0∞} (h : p → p' ∧ p'' ∧ p''' ∧ a = b) :
    (if p then a else 0) ≤ if p' then if p'' then if p''' then b else 0 else 0 else 0 := by
  by_cases hp : p
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h hp; simp [hp, h₁, h₂, h₃, h₄]
  · simp [hp]

private theorem mem_of_lookup {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {x y}
    (h : l.lookup x = some y) : (x, y) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem step_le (U : PMF (Equiv.Perm (R × C))) (q) (s : St M R C)
    (g : SumR (fun _ => R × C) (fun _ => R) q × St M R C → ℝ≥0∞)
    (h : Equiv.Perm (R × C) → SumR (fun _ => R × C) (fun _ => R) q → ℝ≥0∞)
    (hg : ∀ o, g o ≤ S.wt o.2 * Ex U fun π => if S.Sat π o.2 then h π o.1 else 0) :
    Ex (S.istep l q s) g ≤ S.wt s * Ex U fun π => if S.Sat π s then h π (S.world π q) else 0 := by
  have hc : (Fintype.card R : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (by simp)
  have hB : (Fintype.card (R × C) : ℝ≥0∞) = Fintype.card R * Fintype.card C := by simp
  obtain ⟨t, L⟩ := s
  rcases q with (x | y) | m
  · rw [istep_inl, ex_map]
    simp only [sim]
    rcases hx : t.pairs.lookup x with _ | y
    · generalize List.find? _ t.nodes = o
      rcases o with _ | n
      · simp only [Comp.run_map, Comp.run_coin, ex_map]
        refine ex_fresh U _ (fun π => π x) fun y => (hg _).trans (mul_le_mul' (le_of_eq ?_) ?_)
        · simp only [wt, asked, List.length_cons]; ring
        · exact ex_mono _ fun π _ => ite_le₂ fun hs =>
            have := Sat.of_cons S hs rfl
            ⟨this.2, this.1, congrArg _ this.2.symm⟩
      · rcases hu : S.unpad (n.path ++ [S.xor n.out x.1]) with _ | m
        · simp only [hu, Option.elim_none, Comp.run_bind, Comp.run_coin, ex_bind, ex_map, Comp.pure_def,
            Comp.run_pure, ex_pure]
          refine ex_fresh U _ (fun π => (π x).1) fun a => ex_fresh U _ (fun π => (π x).2) fun c =>
            (hg _).trans (mul_le_mul' (le_of_eq ?_) ?_)
          · simp only [wt, asked, List.length_cons, List.countP_cons, hu, hB]; simp; ring
          · exact ex_mono _ fun π _ => ite_le₃ fun hs =>
              have := Sat.of_cons S hs rfl
              ⟨congrArg _ this.2, congrArg _ this.2, this.1, congrArg _ this.2.symm⟩
        · simp only [hu, Option.elim_some, Comp.run_bind, Comp.run_coin, Comp.run_ask, ex_bind, ex_map,
            Comp.pure_def, Comp.run_pure, ex_pure]
          rcases hL : L.get m with _ | a
          · rw [ro_of_none _ hL, ex_map]
            refine ex_fresh U _ (fun π => (π x).1) fun a => ex_fresh U _ (fun π => (π x).2) fun c =>
              (hg _).trans (mul_le_mul' (le_of_eq ?_) ?_)
            · simp only [wt, asked, List.length_cons, List.countP_cons, hu, hB, Option.isSome_some,
                if_true, pow_succ]
              refine Eq.trans ?_ ((congrArg (_ * ·) hc).trans (mul_one _))
              ring
            · exact ex_mono _ fun π _ => ite_le₃ fun hs =>
                have := Sat.of_cons S (Sat.of_log S hs hL).1 rfl
                ⟨congrArg _ this.2, congrArg _ this.2, this.1, congrArg _ this.2.symm⟩
          · rw [ro_of_some _ hL, ex_pure]
            refine ex_fresh U _ (fun π => (π x).2) fun c =>
              (hg _).trans (mul_le_mul' (le_of_eq ?_) ?_)
            · simp only [wt, asked, List.length_cons, List.countP_cons, hu, hB, Option.isSome_some,
                if_true, pow_succ]
              refine Eq.trans ?_ ((congrArg (_ * ·) hc).trans (mul_one _))
              ring
            · exact ex_mono _ fun π _ => ite_le₂ fun hs =>
                have := Sat.of_cons S hs rfl
                ⟨congrArg _ this.2, this.1, congrArg _ this.2.symm⟩
    · simp only [Comp.pure_def, Comp.run_pure, ex_pure]
      refine (hg _).trans (mul_le_mul' le_rfl (ex_mono _ fun π _ => ite_le fun hs => ⟨hs, ?_⟩))
      exact congrArg _ (hs.1 (x, y) (mem_of_lookup hx)).symm
  · rw [istep_inl, ex_map]
    simp only [sim]
    generalize hy : List.find? _ t.pairs = o
    rcases o with _ | e
    · simp only [Comp.run_map, Comp.run_coin, ex_map]
      refine ex_fresh U _ (fun π => π.symm y) fun x => (hg _).trans (mul_le_mul' (le_of_eq ?_) ?_)
      · simp only [wt, asked, List.length_cons]; ring
      · exact ex_mono _ fun π _ => ite_le₂ fun hs =>
          have := Sat.of_cons S hs rfl
          have e := π.symm_apply_eq.2 this.2.symm
          ⟨e, this.1, congrArg _ e.symm⟩
    · simp only [Comp.pure_def, Comp.run_pure, ex_pure]
      refine (hg _).trans (mul_le_mul' le_rfl (ex_mono _ fun π _ => ite_le fun hs => ⟨hs, ?_⟩))
      have h₁ := hs.1 e (List.mem_of_find?_eq_some hy)
      have h₂ : e.2 = y := by simpa using List.find?_some hy
      exact congrArg _ (π.symm_apply_eq.2 (h₁.trans h₂).symm).symm
  · rw [istep_inr, ex_map]
    rcases hL : L.get m with _ | a
    · rw [ro_of_none _ hL, ex_map]
      refine ex_fresh U _ (fun π => S.hash π m) fun a => (hg _).trans (mul_le_mul' (le_of_eq ?_) ?_)
      · simp only [wt, List.length_cons]; ring
      · exact ex_mono _ fun π _ => ite_le₂ fun hs =>
          have := Sat.of_log S hs hL
          ⟨this.2, this.1, congrArg _ this.2.symm⟩
    · rw [ro_of_some _ hL, ex_pure]
      exact (hg _).trans (mul_le_mul' le_rfl (ex_mono _ fun π _ => ite_le fun hs =>
        ⟨hs, congrArg _ (hs.2 m a hL).symm⟩))

omit [Nonempty C] in
theorem Full.one_le {s : St M R C} (h : S.Full s) :
    1 ≤ S.wt s * Ex (uniformOfFintype _) fun π => if S.Sat π s then 1 else 0 := by
  refine (one_le_pr_extends _ h.ins h.outs).trans (mul_le_mul' ?_ ?_)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.count
    rw [wt, hd, pow_add, mul_assoc, mul_right_comm, ← mul_pow,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]
    exact le_mul_of_one_le_right' (one_le_pow₀ (by exact_mod_cast Fintype.card_pos))
  · rw [pr_eq_ex]
    exact ex_mono _ fun π _ => ite_le fun hπ => ⟨⟨hπ, h.hash π hπ⟩, rfl⟩

theorem run_le (c : Prog M R C α) (E : α → Prop) (s : St M R C) :
    Pr (c.run (S.istep l) s) (fun o => E o.1 ∧ S.Full o.2) ≤ S.wt s * Ex (uniformOfFintype _)
      fun π => if S.Sat π s then Pr (c.eval (S.world π)) E else 0 := by
  induction c generalizing s with
  | pure a =>
    simp only [Comp.run_pure, Comp.eval_pure, Privacy.Pr_pure]
    split_ifs with h₁ h₂
    · exact Full.one_le S h₁.2
    · exact absurd h₁.1 h₂
    all_goals exact zero_le
  | query q k ih =>
    rw [Comp.run_query, pr_bind_ex]
    exact S.step_le _ q s _ (fun π a => Pr ((k a).eval (S.world π)) E) fun o => ih o.1 o.2
  | sample p k ih =>
    rw [Comp.run_sample, pr_bind_ex]
    refine (ex_mono _ fun b _ => ih b s).trans_eq ?_
    simp only [Comp.eval_sample, pr_bind_ex, mul_comm (S.wt s), ex_mul_const]
    congr 1
    simp only [Ex, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun π => ?_
    split_ifs
    · simp only [← ENNReal.tsum_mul_left, mul_left_comm]
    · simp

theorem ratio : S.RatioGoal l := fun α c E => by
  refine (S.run_le c E _).trans ?_
  have : S.wt (S.start, []) = 1 := by
    have : S.unpad [] = none := by
      rcases h : S.unpad [] with _ | m
      exacts [rfl, absurd ((S.unpad_iff _ _).1 h) (S.pad_ne m)]
    simp [wt, start, asked, this]
  rw [this, one_mul, show S.rpm.run c = _ from S.model_run _ c, pr_bind_ex]
  exact ex_mono _ fun π _ => by split_ifs <;> simp

end Sponge
end Sylvanite
