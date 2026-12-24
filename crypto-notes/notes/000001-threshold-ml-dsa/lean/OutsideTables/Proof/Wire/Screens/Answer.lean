import OutsideTables.Proof.Wire.Screens.Open
import Moulin.Proof.Uniform

/-! # The sums under Answer are tokens or uniform, until a lock key is guessed -/
noncomputable section
namespace OutsideTables.Wire.Screens
open Common SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp)
open MoulinCores (coupled_binds coupled_seq)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}
attribute [-instance] instDecidableEqSum

/-- Fresh factors against uniform sums, where a product vanishes if `y.1`, or `y.2` plus the lock at `b = false`, is zero. -/
theorem factors_couple (hc : ∀ y ≠ 0, Surjective (R.circ · y)) (κ : Sums R) (w : p.Place → Wrap R) (y : R.L × R.K) (lock : R.K) :
    Coupled (fun (g : Guard R) (u : Sums R) => ∀ t, ((sums κ w g y lock t).1 = if y.1 = 0 then (κ t).1 else (u t).1) ∧
      ∀ b, (sums κ w g y lock t).2 b = if (y.2 + if b then 0 else lock) = 0 then (κ t).2 b + ∑ t', w t' t b else (u t).2 b) 1 0 (unif _) (unif _) :=
  fun F F' _ hF => by
  let z (b : Bool) : R.K := y.2 + if b then 0 else lock
  let φ : Guard R × Sums R →+ Sums R :=
    { toFun x t := (if y.1 = 0 then (x.2 t).1 else R.circ (x.1.1.2 t) y.1, fun b => if z b = 0 then (x.2 t).2 b else x.1.2.2 t b * z b)
      map_zero' := by ext <;> simp
      map_add' a b := by ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> simp [add_mul] }
  have onto : Surjective φ := fun s => by
    refine ⟨(((0, fun t => if h : y.1 = 0 then 0 else (hc _ h (s t).1).choose), 0, fun t b => (s t).2 b / z b), s), funext fun t => Prod.ext ?_ (funext fun b => ?_)⟩
    · by_cases h : y.1 = 0
      · simp [φ, h]
      · simpa [φ, h] using (hc _ h (s t).1).choose_spec
    · by_cases h : z b = 0 <;> simp [φ, h]
  let c : Sums R := fun t => ((κ t).1, fun b => (κ t).2 b + ∑ t', w t' t b)
  rw [one_mul, add_zero, ← unif_map_add c, ← Moulin.Proof.map_unif_onto φ onto, mean_map, mean_map, mean_unif_prod (α := Guard R) (β := Sums R)]
  refine mean_mono _ fun g _ => le_mean _ fun u _ => hF g _ fun t => ⟨?_, fun b => ?_⟩
  · by_cases h : y.1 = 0 <;> simp [sums, φ, c, h]
  · by_cases h : z b = 0
    · simp only [z] at h; simp [sums, h]
    · have h' := h; simp only [z] at h'
      simp only [sums, if_neg h', φ, c, Pi.add_apply, Prod.snd_add, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_neg h]
      ring

/-- A guess of `λ`, or of `λ'`, at an Answer. -/
def HitP (lock : R.L) (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e e' : R.L × R.K) : Prop :=
  v ≠ B.number l i π ∧ (B.number l i π - v) • lock = e'.1 - e.1
def Hit2 (lock : R.K) (e e' : R.L × R.K) : Prop := e.2 ≠ e'.2 ∧ lock = e.2 - e'.2
variable (C Cs) in
/-- A complete Answer, with the true `e^P` and `e²`. -/
def Ended (t : Board R × Cells R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e e' : R.L × R.K) : Prop :=
  Done Cs t.1 (.answer l i π v e) ∧ ∃ r, RowsAt t.2 l i r ∧ e' = told Cs t.1 l i π v (restOf C t.1.desk (.open l i π v) r)
variable (C Cs cap) in
def Bad (lock : R.L × R.K) (t : Board R × Cells R) : Prop :=
  Inv C Cs cap t.1 ∧ (lock.2 = 0 ∨ ∃ l i π v e e', Ended C Cs t l i π v e e' ∧ (HitP lock.1 t.1 l i π v e e' ∨ Hit2 lock.2 e e'))
theorem bad_stays {op an} (lock : R.L × R.K) (x) (t : Board R × Cells R) (h : Bad C Cs cap lock t) :
    ∀ r ∈ (under cells (host C Cs cap op an) x t).support, Bad C Cs cap lock r.2 := by
  intro r h₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₀
  obtain ⟨i, n, -⟩ := lawWith_leaves (keeps h.1 x) _ r hr
  refine ⟨i, h.2.imp_right ?_⟩
  rintro ⟨l, k, π, v, e, e', ⟨d, y, a, b⟩, c⟩
  have o := h.1.done_open d; have s := h.1.done_stands o; have z := s.key h.1.jobs
  refine ⟨l, k, π, v, e, e', ⟨n.done d, y, a.grow (grows (a := r.1) (K := r.2) hr), ?_⟩, ?_⟩
  · rw [n.told o, n.rest z s, b]
  · simpa only [HitP, n.number z s] using c
theorem finish_eq {B : Board R} {l i π v e e' κ w g u} {lock : R.L × R.K} (b : bitAt B (l.at i).kit v = 0 ∨ bitAt B (l.at i).kit v = 1) (h₀ : lock.2 ≠ 0)
    (h₁ : ¬ HitP lock.1 B l i π v e e') (h₂ : ¬ Hit2 lock.2 e e') (y) (hy : y = e + (inner B l i π v lock - e'))
    (h : ∀ t, ((sums κ w g y lock.2 t).1 = if y.1 = 0 then (κ t).1 else (u t).1) ∧
      ∀ b, (sums κ w g y lock.2 t).2 b = if (y.2 + if b then 0 else lock.2) = 0 then (κ t).2 b + ∑ t', w t' t b else (u t).2 b) :
    sums κ w g y lock.2 = finish B l i π v e e' κ w u := by
  have two : lock.2 + lock.2 = 0 := CharTwo.add_self_eq_zero _
  have e₁ : y.1 = 0 ↔ v = B.number l i π ∧ e.1 = e'.1 := by
    have : y.1 = (B.number l i π - v) • lock.1 - (e'.1 - e.1) := by rw [hy]; simp only [inner, Prod.fst_add, Prod.fst_sub]; abel
    rw [this, sub_eq_zero]
    by_cases c : v = B.number l i π
    · simp [← c, eq_comm, sub_eq_zero]
    · exact iff_of_false (fun k => h₁ ⟨c, k⟩) fun k => c k.1
  have e₂ (x : Bool) : (y.2 + if x then 0 else lock.2) = 0 ↔ e.2 = e'.2 ∧ x = decide (B.Passes (l.at i).kit v) := by
    have a : y.2 = (e.2 - e'.2) + lock.2 * (1 + bitAt B (l.at i).kit v) := by rw [hy]; simp only [inner, Prod.snd_add, Prod.snd_sub]; ring
    have zero : e.2 - e'.2 = 0 ↔ e.2 = e'.2 := sub_eq_zero
    have one : ¬ e.2 - e'.2 + lock.2 = 0 := fun k => by
      have k : lock.2 = e.2 - e'.2 := by linear_combination two - k
      exact h₂ ⟨fun c => h₀ (by rw [k, c, sub_self]), k⟩
    have P : B.Passes (l.at i).kit v ↔ bitAt B (l.at i).kit v = 1 := Iff.rfl
    rcases b with b | b <;> cases x <;> simp only [a, P, b, add_zero, mul_one, mul_add, two, zero_ne_one, decide_false, decide_true, and_true, if_true,
      Bool.false_eq_true, Bool.true_eq_false, if_false, and_false, iff_false, add_assoc, zero_add, zero, one, not_false_eq_true]
  funext t
  refine Prod.ext ((h t).1.trans (if_congr e₁ rfl rfl)) (funext fun x => ((h t).2 x).trans ?_)
  simp only [e₂, finish]
  by_cases c : e.2 = e'.2
  · by_cases k : x = decide (B.Passes (l.at i).kit v)
    · subst k; simp [c]
    · simp [c, k, update_of_ne k]
  · simp [c]

variable (C Cs cap) in
/-- The guard of a kit is not drawn before its Answer is complete. -/
def Rel₂ (s t : Board R × Cells R) : Prop := s.1 = t.1 ∧ Inv C Cs cap s.1 ∧ Agree s.2 t.2 ∧
  ∀ κ, (∀ l i π v e, Done Cs s.1 (.answer l i π v e) → (l.at i).kit ≠ κ) → s.2 (guardCell κ) = none
theorem step_answer (hc : ∀ y ≠ 0, Surjective (R.circ · y)) (lock : R.L × R.K) (x) (s t) (h : Rel₂ C Cs cap s t) (nb : ¬ Bad C Cs cap lock t) :
    Coupled (fun r r' => Bad C Cs cap lock r'.2 ∨ r.1 = r'.1 ∧ Rel₂ C Cs cap r.2 r'.2) 1 0
      (under cells (host C Cs cap op₃ (an₂ C Cs lock)) x s) (under cells (host C Cs cap op₃ (an₄ C Cs)) x t) := by
  obtain ⟨B, T⟩ := s; obtain ⟨_, T'⟩ := t; obtain ⟨rfl, inv, ag, fr⟩ := h
  have same (h : host C Cs cap op₃ (an₂ C Cs lock) x B = host C Cs cap op₃ (an₄ C Cs) x B ∧ Frees (host C Cs cap op₃ (an₂ C Cs lock) x B)) :
      Coupled (fun r r' => Bad C Cs cap lock r'.2 ∨ r.1 = r'.1 ∧ Rel₂ C Cs cap r.2 r'.2) 1 0
        (under cells (host C Cs cap op₃ (an₂ C Cs lock)) x (B, T)) (under cells (host C Cs cap op₃ (an₄ C Cs)) x (B, T')) := by
    refine (same_couple inv h ag).mono ?_ le_rfl le_rfl
    rintro r r' ⟨a, b, e, o, -, i, n, -⟩
    exact .inr ⟨a, b, i, e, fun κ k => (o _ (guard_bound κ)).1.trans (fr κ fun l x π v e d => k l x π v e (n.done d))⟩
  by_cases c : ∀ j l, x = .send j l → Last C Cs cap B j l → ¬ Hot l
  · exact same (cold c)
  push Not at c
  obtain ⟨j, l, rfl, la, ho⟩ := c
  cases l with
  | list | mask | respond => exact ho.elim
  | «open» l i π v => exact same (by rw [hot la, hot la]; exact ⟨rfl, fun _ => trivial⟩)
  | answer l i π v e =>
    have dn := la.opened inv
    have hm := (inv.opened _ _ _ _ _ la.1.2.1).1
    have fresh := fr (l.at i).kit fun l' i' π' v' e' d k => la.1.2.2 _ _ _ _ _ (.inr k) (inv.in_answer hm d (.inr k))
    have nx (m) := next_note la.2.1 m
    have done (m) : Done Cs (B.note j (.answer l i π v e) m) (.answer l i π v e) :=
      ⟨⟨j, mem_note.2 (.inr ⟨rfl, rfl⟩)⟩, fun k hk => mem_note.2 (if c : k = j then .inr ⟨c, rfl⟩ else .inl (la.2.2 (mem_erase.2 ⟨c, hk⟩)))⟩
    unfold under
    refine Coupled.map ?_
    dsimp only
    rw [hot la, hot la, lawWith_sample_seq, lawWith_sample_seq]
    simp only [total, an₂, an₄, bind_assoc, pure_bind, bind_map_left, lawWith_seq cells (body C B l i π v e)]
    rw [PMF.bind_const, PMF.bind_comm]
    refine coupled_seq (free_couple (free_body C B l i π v e) ag) ?_
    rintro ⟨y, K⟩ ⟨_, K'⟩ ⟨rfl, ag', o, hs⟩
    obtain ⟨r, ra, hy⟩ := body_at hs
    have ra' : RowsAt K' l i r := fun g => (ag' _ (free_mine (.rows _)).1).symm.trans (ra g)
    dsimp only at *
    rw [read_fresh _ ((o _ (guard_bound _)).1.trans fresh)]
    by_cases hit : HitP lock.1 B l i π v e (told Cs B l i π v y.2.2.1) ∨ Hit2 lock.2 e (told Cs B l i π v y.2.2.1)
    · refine Coupled.of_forall _ fun b hb _ => .inl ?_
      obtain ⟨u, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
      cases mem_lawWith_pure.1 hb
      exact ⟨inv.note la.1 _, .inr ⟨l, i, π, v, e, _, ⟨done _, r, ra', by rw [(nx _).told dn, hy]; rfl⟩, hit⟩⟩
    refine coupled_seq (factors_couple hc y.1 y.2.1 (e + (inner B l i π v lock - told Cs B l i π v y.2.2.1)) lock.2) fun g u k => ?_
    rw [finish_eq (bit_cases inv.jobs (inv.done_stands dn)) (fun z => nb ⟨inv, .inl z⟩) (fun z => hit (.inl z)) (fun z => hit (.inr z)) _ rfl k]
    refine Coupled.pure (.inr ⟨rfl, rfl, inv.note la.1 _, fun c f => ?_, fun κ k => ?_⟩)
    · have := f.2 (l.at i).kit
      simp only [update_of_ne this]; exact ag' c f
    · have := guard_ne (R := R) (k _ _ _ _ _ (done _)).symm
      simp only [update_of_ne this]
      exact (o _ (guard_bound κ)).1.trans (fr κ fun l x π v e d => k l x π v e ((nx _).done d))

/-! ## The chance of a guess -/
theorem encard_le {α β : Type} [Nonempty β] {S : Set α} {A : Set β} (r : α → β → Prop) (h : ∀ x ∈ S, ∃ a ∈ A, r x a) (u : ∀ x y a, r x a → r y a → x = y) :
    S.encard ≤ A.encard := by
  choose! f hf using h
  exact Set.encard_le_encard_of_injOn (f := f) (fun x hx => (hf x hx).1) fun x hx y hy e => u x y _ (hf x hx).2 (e ▸ (hf y hy).2)
theorem Ended.unique {t : Board R × Cells R} (h : Inv C Cs cap t.1) {l i π v e e' l₂ i₂ π₂ v₂ e₂ e₂'} (a : Ended C Cs t l i π v e e')
    (b : Ended C Cs t l₂ i₂ π₂ v₂ e₂ e₂') (k : (l₂.at i₂).attempt = (l.at i).attempt) : l₂ = l ∧ i₂ = i ∧ π₂ = π ∧ v₂ = v ∧ e₂ = e ∧ e₂' = e' := by
  obtain ⟨⟨⟨j, hj⟩, -⟩, r, ra, rfl⟩ := a
  obtain ⟨d, r₂, rb, rfl⟩ := b
  have := (h.answered _ _ _ _ _ _ hj).2 _ _ _ _ _ (h.in_answer (h.opened _ _ _ _ _ (h.answered _ _ _ _ _ _ hj).1).1 d (.inl k)) (.inl k)
  cases this; cases ra.unique rb
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Ended.mem {t : Board R × Cells R} (h : Inv C Cs cap t.1) {l i π v e e'} (a : Ended C Cs t l i π v e e') : (l.at i).attempt ∈ attempts t.1 := by
  obtain ⟨J, b, c, -⟩ := (h.done_stands (h.done_open a.1)).1
  exact ⟨J, b, c.2⟩
theorem bad_le (inj : Injective (algebraMap Fp R.L)) (t : Board R × Cells R) :
    mean (unif (R.L × R.K)) (fun lock => ind (Bad C Cs cap lock t)) ≤ (cap : ℕ) / Fintype.card R.L + (cap + 1 : ℕ) / Fintype.card R.K := by
  by_cases h : Inv C Cs cap t.1
  swap
  · exact (mean_le _ fun _ _ => (ind_neg fun b => h b.1).le).trans zero_le
  have few : (attempts t.1).encard ≤ cap := h.jobs.count.1.trans (by exact_mod_cast h.jobs.count.2)
  let S₁ : Set R.L := {x | ∃ l i π v e e', Ended C Cs t l i π v e e' ∧ HitP x t.1 l i π v e e'}
  let S₂ : Set R.K := {x | ∃ l i π v e e', Ended C Cs t l i π v e e' ∧ Hit2 x e e'}
  have s₁ : S₁.encard ≤ cap := (encard_le (S := S₁) (fun x a => ∃ l i π v e e', (l.at i).attempt = a ∧ Ended C Cs t l i π v e e' ∧ HitP x t.1 l i π v e e')
    (fun x ⟨l, i, π, v, e, e', a, b⟩ => ⟨_, a.mem h, l, i, π, v, e, e', rfl, a, b⟩) (by
      rintro x y _ ⟨l, i, π, v, e, e', rfl, a, b⟩ ⟨l₂, i₂, π₂, v₂, e₂, e₂', k, c, d⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := a.unique h c k
      have := b.2.trans d.2.symm
      rw [Algebra.smul_def, Algebra.smul_def] at this
      exact mul_left_cancel₀ (fun z => b.1 (sub_eq_zero.1 (inj (z.trans (map_zero _).symm))).symm) this)).trans few
  have s₂ : S₂.encard ≤ cap := (encard_le (S := S₂) (fun x a => ∃ l i π v e e', (l.at i).attempt = a ∧ Ended C Cs t l i π v e e' ∧ Hit2 x e e')
    (fun x ⟨l, i, π, v, e, e', a, b⟩ => ⟨_, a.mem h, l, i, π, v, e, e', rfl, a, b⟩) (by
      rintro x y _ ⟨l, i, π, v, e, e', rfl, a, b⟩ ⟨l₂, i₂, π₂, v₂, e₂, e₂', k, c, d⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := a.unique h c k
      exact b.2.trans d.2.symm)).trans few
  have s₃ : (insert 0 S₂).encard ≤ (cap + 1 : ℕ) := (Set.encard_insert_le _ _).trans (by push_cast; gcongr)
  refine (mean_mono _ (g' := fun lock => ind (lock.1 ∈ S₁) + ind (lock.2 ∈ insert 0 S₂)) fun lock _ => (ind_mono ?_).trans (ind_or_le _ _)).trans ?_
  · rintro ⟨-, z | ⟨l, i, π, v, e, e', a, b | b⟩⟩
    exacts [.inr (.inl z), .inl ⟨l, i, π, v, e, e', a, b⟩, .inr (.inr ⟨l, i, π, v, e, e', a, b⟩)]
  · rw [mean_add, mean_unif_prod, mean_unif_prod]
    simp only [mean_const]
    exact add_le_add (mean_unif_set S₁ cap s₁) (mean_unif_set _ _ s₃)

end OutsideTables.Wire.Screens
