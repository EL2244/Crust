import RobustTables.Proof.Run.Plan

/-! # The run for `u`: two runs side by side, and views in a clean table -/
noncomputable section
namespace RobustTables.Run.Bare
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal

/-! ## Equal means along a relation -/
section
variable {α β α' β' : Type}
/-- Tests that agree along the relation have one mean. -/
def Twin (R : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a ∈ p.support, ∀ b ∈ p'.support, R a b → F a = F' b) → mean p F = mean p' F'
variable {R : α → β → Prop} {R' : α' → β' → Prop} {p : PMF α} {p' : PMF β}
theorem Twin.refl (p : PMF α) : Twin Eq p p := fun _ _ h => mean_congr _ fun a ha => h a ha a ha rfl
theorem Twin.pure {a : α} {b : β} (h : R a b) : Twin R (.pure a) (.pure b) := fun F F' e => by
  rw [mean_pure, mean_pure]; exact e a (by simp) b (by simp) h
theorem Twin.mono {R₂ : α → β → Prop} (c : Twin R p p') (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, R a b → R₂ a b) : Twin R₂ p p' :=
  fun F F' e => c F F' fun a ha b hb r => e a ha b hb (h a ha b hb r)
theorem Twin.bind {f : α → PMF α'} {g : β → PMF β'} (c : Twin R p p') (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, R a b → Twin R' (f a) (g b)) :
    Twin R' (p.bind f) (p'.bind g) := fun F F' e => by
  rw [mean_bind, mean_bind]
  exact c _ _ fun a ha b hb r => h a ha b hb r F F' fun x hx y hy => e x ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, hx⟩) y
    ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hy⟩)
theorem Twin.map {f : α → α'} {g : β → β'} (c : Twin (fun a b => R' (f a) (g b)) p p') : Twin R' (p.map f) (p'.map g) :=
  Twin.bind c fun _ _ _ _ r => .pure r
theorem Twin.same {f : α → PMF α'} {g : α → PMF β'} (p : PMF α) (h : ∀ a ∈ p.support, Twin R' (f a) (g a)) : Twin R' (p.bind f) (p.bind g) :=
  (Twin.refl p).bind fun a ha _ _ e => e ▸ h a ha
theorem Twin.same_map {f : α → α'} {g : α → β'} (p : PMF α) (h : ∀ a ∈ p.support, R' (f a) (g a)) : Twin R' (p.map f) (p.map g) :=
  Twin.same p fun a ha => .pure (h a ha)
/-- Any two values are related. -/
theorem Twin.all (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, R a b) : Twin R p p' := fun F F' e => by
  calc mean p F = mean p' fun _ => mean p F := (mean_const _ _).symm
    _ = mean p' F' := mean_congr _ fun b hb => (mean_congr _ fun a ha => e a ha b hb (h a ha b hb)).trans (mean_const _ _)
end

section
variable {Q σ τ α : Type} {A : Q → Type}
theorem dead {h : (x : Q) → σ → PMF (A x × σ)} {Ok : σ → Prop} (mono : ∀ x s, ∀ r ∈ (h x s).support, Ok r.2 → Ok s) (P : Prog Q A α)
    (F : α → ℝ≥0∞) {s : σ} (no : ¬ Ok s) : mean (lawWith h P s) (fun r => if Ok r.2 then F r.1 else 0) = 0 :=
  (mean_congr _ fun r hr => if_neg (lawWith_inv (Inv := fun s => ¬ Ok s) (fun x s n r hr k => n (mono x s r hr k)) P no r hr)).trans (mean_const _ _)
/-- Two hosts that answer alike until both leave the states that count. -/
theorem twin_run {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)} {Ok : σ → Prop} {Ok' : τ → Prop} {Rel : σ → τ → Prop}
    (mono : ∀ x s, ∀ r ∈ (h x s).support, Ok r.2 → Ok s) (mono' : ∀ x t, ∀ r ∈ (h' x t).support, Ok' r.2 → Ok' t)
    (ok : ∀ s t, Rel s t → Ok s ∧ Ok' t)
    (step : ∀ x s t, Rel s t → Twin (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ (¬ Ok r.2 ∧ ¬ Ok' r'.2)) (h x s) (h' x t))
    (P : Prog Q A α) (F : α → ℝ≥0∞) {s : σ} {t : τ} (rel : Rel s t) :
    mean (lawWith h P s) (fun r => if Ok r.2 then F r.1 else 0) = mean (lawWith h' P t) fun r => if Ok' r.2 then F r.1 else 0 := by
  induction P generalizing s t with
  | ret a => simp only [lawWith, mean_pure, (ok s t rel).1, (ok s t rel).2]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b rel
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine step x s t rel _ _ fun r _ r' _ c => ?_
    rcases c with ⟨e, c⟩ | ⟨n, n'⟩
    · rw [← e]; exact ih _ c
    · rw [dead mono _ F n, dead mono' _ F n']
end

variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-! ## Views -/
theorem reach_unique {P : Pub Y C} (hc : P.Clean) {b b' : Name} {u u' : Y.Sight} (h : Reach P b u) (h' : Reach P b' u') (e : u.last = u'.last) :
    b = b' ∧ u = u' := by
  obtain ⟨x, c⟩ := h; obtain ⟨x', c'⟩ := h'
  obtain ⟨e₁, e₂, e₃⟩ := c.unique hc c' e
  exact ⟨(Prod.mk.inj e₁).1, by cases u; cases u'; simp_all⟩
theorem leads_take {Name Dg Str Coins : Type} {T : Proof.Chain.Tb Name Dg Str Coins} {x g₀ g t} (c : Proof.Chain.Leads T x g₀ g t) {n : ℕ}
    (hn : n ≤ t.length) : ∃ g', Proof.Chain.Leads T x g₀ g' (t.take n) := by
  induction c with
  | base h => exact ⟨_, by simpa using Proof.Chain.Leads.base h⟩
  | @step g g' t e k c h ih =>
    by_cases l : n ≤ t.length
    · rw [List.take_append_of_le_length l]; exact ih l
    · rw [List.take_of_length_le (by simp at hn ⊢; omega)]; exact ⟨_, .step c h⟩
/-- Each earlier state of a view is a view. -/
theorem reach_prefix {P : Pub Y C} {b : Name} {u : Y.Sight} (h : Reach P b u) {n : ℕ} (hn : n ≤ u.said.length) :
    ∃ u', Reach P b u' ∧ Before u' u ∧ u'.said.length = n := by
  obtain ⟨x, c⟩ := h
  obtain ⟨g, c'⟩ := leads_take c hn
  exact ⟨⟨u.name, g, u.said.take n⟩, ⟨x, c'⟩, ⟨rfl, List.take_prefix ..⟩, by simpa using hn⟩
theorem clean_of_sub {Name Dg Str Coins : Type} {T T' : Proof.Chain.Tb Name Dg Str Coins} (e : ∀ z a, T z = some a → T' z = some a)
    (h : Proof.Chain.Clean T') : Proof.Chain.Clean T := fun z z' a a' k k' => h z z' a a' (e _ _ k) (e _ _ k')

/-! ## Parts of masks -/
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem part_part (k : Option ℕ) (μ : Y.Masks) : part Y k (part Y k μ) = part Y k μ := by
  cases k with
  | none => rfl
  | some n => refine Prod.ext (funext fun x => ?_) rfl; show (if _ then (if _ then _ else _) else _) = if _ then _ else _; split_ifs <;> rfl
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem part_other {k k' : Option ℕ} (h : k ≠ k') (μ : Y.Masks) : part Y k (part Y k' μ) = 0 := by
  rcases k with _ | n <;> rcases k' with _ | n'
  · exact absurd rfl h
  · rfl
  · refine Prod.ext (funext fun x => ?_) rfl; show (if _ then (0 : Y.Λ) else 0) = 0; simp
  · refine Prod.ext (funext fun x => ?_) rfl
    show (if _ then (if _ then _ else _) else _) = (0 : Y.Λ)
    split_ifs with a c
    · exact absurd (congrArg some (a.symm.trans c)) h
    all_goals rfl
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem maskAt_part (μ : Y.Masks) (n m : ℕ) : maskAt (part Y (some n) μ) n m = maskAt μ n m := by
  unfold maskAt; split_ifs
  · exact if_pos rfl
  · rfl

/-! ## The table grows under any answers to the acts -/
theorem onward_ch {σ : Type} (ops : (o : Op Y C) → σ → PMF (o.Ans × σ)) (G j b u) (P : Pub Y C) (S : σ) :
    ∀ r ∈ (lawWith ops (onward G j b u P) S).support, r.1.2.ch = P.ch := by
  intro r hr
  unfold onward at hr
  split_ifs at hr
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr; rfl
  · obtain rfl := mem_lawWith_pure.1 hr; rfl
theorem front_grows {σ : Type} (ops : (o : Op Y C) → σ → PMF (o.Ans × σ)) (c : Ask Y C) (P : Pub Y C) (S : σ) :
    ∀ r ∈ (lawWith ops (front c P) S).support, ∀ z a, P.ch z = some a → r.1.2.ch z = some a := by
  obtain ⟨F, v, x⟩ := c
  intro r hr
  have still (P' : Pub Y C) (e : P'.ch = P.ch) : ∀ z a, P.ch z = some a → P'.ch z = some a := fun _ _ h => e ▸ h
  rcases x with (z | z) | k | ⟨b, o⟩ | ⟨j, b, x⟩ | ⟨j, b, y⟩ | ⟨j, b, ρ⟩ | ⟨j, b, E⟩ <;> simp only [front, steps] at hr
  · split_ifs at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
    · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr; exact Proof.Chain.ro_extends (mem_lawWith_sample.1 ha).1
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr; exact still _ rfl
  · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
  · split_ifs at hr
    · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr; exact still _ rfl
    · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
  · split at hr
    · split_ifs at hr
      · obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
        obtain rfl := mem_lawWith_pure.1 hr
        exact Proof.Chain.ro_extends (mem_lawWith_sample.1 ha).1
      · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
    · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
  · split at hr
    · split_ifs at hr
      · obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
        have grow := Proof.Chain.ro_extends (mem_lawWith_sample.1 ha).1
        split_ifs at hr
        · obtain rfl := mem_lawWith_pure.1 hr; exact grow
        · rw [onward_ch ops _ _ _ _ _ _ r hr]; exact grow
      · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
    · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
  · split at hr
    · split_ifs at hr <;> (obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl)
    · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
  · split at hr
    · split_ifs at hr
      · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
        refine still _ ?_
        dsimp only; split_ifs <;> rfl
      · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl
    · obtain rfl := mem_lawWith_pure.1 hr; exact still _ rfl

end RobustTables.Run.Bare
