import Pingo.Game.Wire.Events
import Common.Tools.OracleTable

/-! # Pingo: potentials on records

A call of the mirror under the random oracles gets a fresh draw, or an answer that the record already holds. So a potential on
records that neither kind of step raises bounds the chance of an event of the last record. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common
open scoped ENNReal
variable {Γ : Family} {α : Type}

/-- The distribution of the answer to a new call. -/
def Cal.law : (c : Cal Γ) → PMF c.Ans
  | .fips _ => unif Out | .mint z => lawOf z | .bytes => unif Salt | .note _ => .pure ()
/-- The record holds this answer of the oracle. -/
def Rec.Knows (L : Rec Γ) : (c : Cal Γ) → c.Ans → Prop
  | .fips y, a => ⟨.other (.fips y), a⟩ ∈ L.calls
  | .mint z, a => ⟨z, a⟩ ∈ L.calls
  | _, _ => False
/-- The record over the random oracles, as one host. -/
abbrev recorder (Γ : Family) := under (ro (lawOf (Γ := Γ))) (logged (Γ := Γ))
/-- Each value in the table is in the record. -/
def Kept (u : Rec Γ × Tab (Ora.Ans (Γ := Γ))) : Prop := ∀ z v, u.2 z = some v → ⟨z, v⟩ ∈ u.1.calls
/-- The chance that the result and the record of a run meet `E`. -/
def chance (p : Common.Prog (Cal Γ) Cal.Ans α) (E : α → Rec Γ → Prop) : ℝ≥0∞ :=
  mean (lawWith (recorder Γ) p ([], fun _ => none)) fun r => ind (E r.1 r.2.1)

theorem law_eq_chance (p : Common.Prog (Cal Γ) Cal.Ans α) (E : α × Rec Γ → Prop) :
    (rom Γ).law (E <$> p.serve logged []) True = chance p fun a L => E (a, L) := by
  rw [Env.law_true]
  show mean (PMF.pure fun _ => none) (fun s => mean (lawWith (ro (lawOf (Γ := Γ))) _ s) _) = _
  rw [mean_pure]
  exact (mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ fun r => ind (E r.1))

theorem mean_ro_le {z : Ora Γ} {T : Tab (Ora.Ans (Γ := Γ))} {ψ : z.Ans × Tab (Ora.Ans (Γ := Γ)) → ℝ≥0∞} {G : z.Ans → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ a, ψ (a, update T z (some a)) ≤ G a) (fresh : mean (lawOf z) G ≤ b) (known : ∀ a, T z = some a → G a ≤ b) :
    mean (ro lawOf z T) ψ ≤ b := by
  rcases e : T z with _ | a
  · rw [ro_none _ e, mean_map]; exact (mean_mono _ fun a _ => h a).trans fresh
  · rw [ro_some _ e, mean_pure]
    have := h a; rw [← e, update_eq_self] at this; exact this.trans (known a e)
theorem Kept.update {L L' : Rec Γ} {T : Tab (Ora.Ans (Γ := Γ))} (h : Kept (L, T)) {z : Ora Γ} {a : z.Ans}
    (e : L'.calls = ⟨z, a⟩ :: L.calls) : Kept (L', update T z (some a)) := by
  intro y v hv
  show _ ∈ L'.calls
  rw [e]
  by_cases hy : y = z
  · subst hy; simp only [update_self, Option.some.injEq] at hv; subst hv; exact List.mem_cons_self
  · simp only [update_of_ne hy] at hv; exact List.mem_cons_of_mem _ (h y v hv)

theorem mean_recorder_le {c : Cal Γ} {u : Rec Γ × Tab (Ora.Ans (Γ := Γ))} (hu : Kept u)
    {φ : c.Ans × Rec Γ × Tab (Ora.Ans (Γ := Γ)) → ℝ≥0∞} {G : c.Ans → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ a T, Kept (⟨c, a⟩ :: u.1, T) → φ (a, ⟨c, a⟩ :: u.1, T) ≤ G a) (fresh : mean c.law G ≤ b)
    (known : ∀ a, u.1.Knows c a → G a ≤ b) : mean (recorder Γ c u) φ ≤ b := by
  obtain ⟨L, T⟩ := u
  cases c with
  | fips y =>
    simp only [recorder, under, logged, mean_map]
    erw [mean_lawWith_map, lawWith_call]
    exact mean_ro_le (z := .other (.fips y)) (G := G) (fun a => h a _ (hu.update rfl)) fresh fun a e => known a (hu _ _ e)
  | mint z =>
    simp only [recorder, under, logged, mean_map]
    erw [mean_lawWith_map, lawWith_call]
    exact mean_ro_le (G := G) (fun a => h a _ (hu.update rfl)) fresh fun a e => known a (hu _ _ e)
  | bytes =>
    simp only [recorder, under, logged, mean_map]
    erw [mean_lawWith_map, mean_lawWith_sample]
    exact (mean_mono _ fun a _ => h a T hu).trans fresh
  | note d =>
    simp only [recorder, under, logged, mean_map]
    erw [mean_lawWith_pure]
    exact (h () T hu).trans ((mean_pure () G).symm.le.trans fresh)

/-- **Potentials with a budget.** -/
theorem mean_le_potential {w : Cal Γ → ℕ} {Φ : ℕ → Rec Γ → ℝ≥0∞} {ψ : Rec Γ → ℝ≥0∞} (last : ∀ n L, ψ L ≤ Φ n L)
    (fresh : ∀ c L n, w c ≤ n → mean c.law (fun a => Φ (n - w c) (⟨c, a⟩ :: L)) ≤ Φ n L)
    (known : ∀ c a (L : Rec Γ) n, w c ≤ n → L.Knows c a → Φ (n - w c) (⟨c, a⟩ :: L) ≤ Φ n L)
    {p : Common.Prog (Cal Γ) Cal.Ans α} {n : ℕ} (hp : Weighs w p n) {u} (hu : Kept u) :
    mean (lawWith (recorder Γ) p u) (fun r => ψ r.2.1) ≤ Φ n u.1 := by
  induction p generalizing u n with
  | ret a => exact (mean_pure _ _).le.trans (last _ _)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) hu)
  | ask x k ih =>
    exact (mean_bind _ _ _).le.trans (mean_recorder_le hu (G := fun a => Φ (n - w x) (⟨x, a⟩ :: u.1))
      (fun a T hT => ih a (hp.2 a) hT) (fresh x _ n hp.1) fun a ha => known x a _ n hp.1 ha)
theorem chance_le {w : Cal Γ → ℕ} {Φ : ℕ → Rec Γ → ℝ≥0∞} {E : Rec Γ → Prop} (last : ∀ n L, ind (E L) ≤ Φ n L)
    (fresh : ∀ c L n, w c ≤ n → mean c.law (fun a => Φ (n - w c) (⟨c, a⟩ :: L)) ≤ Φ n L)
    (known : ∀ c a (L : Rec Γ) n, w c ≤ n → L.Knows c a → Φ (n - w c) (⟨c, a⟩ :: L) ≤ Φ n L)
    {p : Common.Prog (Cal Γ) Cal.Ans α} {n : ℕ} (hp : Weighs w p n) : chance p (fun _ => E) ≤ Φ n [] :=
  mean_le_potential (ψ := fun L => ind (E L)) last fresh known hp (u := ([], fun _ => none)) fun _ _ h => nomatch h

theorem weighs_of_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Common.Prog Q R α} {n : ℕ} (h : Law.Calls o p n) :
    Weighs (fun x => (o x).toNat) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The weight of the calls in a record. -/
def Rec.weight (w : Cal Γ → ℕ) (L : Rec Γ) : ℕ := (L.map fun e => w e.1).sum
theorem Rec.weight_cons (w : Cal Γ → ℕ) (L : Rec Γ) (e) : Rec.weight w (e :: L) = w e.1 + L.weight w := by simp [Rec.weight]
/-- The record keeps to the budget. -/
theorem chance_weight {w : Cal Γ → ℕ} {p : Common.Prog (Cal Γ) Cal.Ans α} {n : ℕ} (hp : Weighs w p n) :
    chance p (fun _ L => n < L.weight w) ≤ 0 := by
  have step : ∀ c a (L : Rec Γ) m, w c ≤ m → ind (n < Rec.weight w (⟨c, a⟩ :: L) + (m - w c)) ≤ ind (n < L.weight w + m) :=
    fun c a L m l => ind_mono fun h => by rw [Rec.weight_cons] at h; dsimp only at h; omega
  refine (chance_le (Φ := fun m L => ind (n < L.weight w + m)) (fun m L => ind_mono fun h => by omega)
    (fun c L m l => mean_le _ fun a _ => step c a L m l) (fun c a L m l _ => step c a L m l) hp).trans ?_
  simp [Rec.weight]

/-- An event that a fresh answer to a marked call brings about with chance at most `δ`. -/
theorem chance_le_calls {o : Cal Γ → Bool} {E : Rec Γ → Prop} {δ : ℝ≥0∞} (start : ¬ E [])
    (fresh : ∀ c L, ¬ E L → mean c.law (fun a => ind (E (⟨c, a⟩ :: L))) ≤ (o c).toNat * δ)
    (known : ∀ c a (L : Rec Γ), L.Knows c a → E (⟨c, a⟩ :: L) → E L)
    {p : Common.Prog (Cal Γ) Cal.Ans α} {n : ℕ} (hp : Law.Calls o p n) : chance p (fun _ => E) ≤ n * δ := by
  refine (chance_le (Φ := fun m L => ind (E L) + m * δ) (fun m L => le_self_add) (fun c L m l => ?_) (fun c a L m l h => ?_)
    (weighs_of_calls hp)).trans (by simp [ind_neg start])
  · rw [mean_add_const]
    by_cases hE : E L
    · rw [ind_pos hE]; gcongr
      exacts [mean_ind_le_one _ _, Nat.sub_le _ _]
    · rw [ind_neg hE, zero_add]
      calc _ ≤ (o c).toNat * δ + (m - (o c).toNat : ℕ) * δ := by gcongr; exact fresh c L hE
        _ = m * δ := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' l]
  · gcongr
    exacts [ind_mono (known c a L h), Nat.sub_le _ _]

/-- **The birthday bound.** A fresh answer to a marked call brings the event about with chance at most `2 ε` for each earlier marked
call. -/
theorem chance_le_square {o : Cal Γ → Bool} {E : Rec Γ → Prop} {ε : ℝ≥0∞} (start : ¬ E [])
    (fresh : ∀ c L, ¬ E L → mean c.law (fun a => ind (E (⟨c, a⟩ :: L))) ≤
      ((o c).toNat * (2 * Rec.weight (fun c => (o c).toNat) L) : ℕ) * ε)
    (known : ∀ c a (L : Rec Γ), L.Knows c a → E (⟨c, a⟩ :: L) → E L)
    {p : Common.Prog (Cal Γ) Cal.Ans α} {n : ℕ} (hp : Law.Calls o p n) : chance p (fun _ => E) ≤ n ^ 2 * ε := by
  have key : ∀ (t m k : ℕ), t ≤ 1 → t ≤ m → t * (2 * k) + (2 * (m - t) * (t + k) + (m - t) ^ 2) ≤ 2 * m * k + m ^ 2 := by
    intro t m k h1 h2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [Nat.add_sub_cancel_left]
    interval_cases t <;> nlinarith
  refine (chance_le (Φ := fun m L => ind (E L) + (2 * m * L.weight (fun c => (o c).toNat) + m ^ 2 : ℕ) * ε) (fun m L => le_self_add)
    (fun c L m l => ?_) (fun c a L m l h => ?_) (weighs_of_calls hp)).trans (by simp [ind_neg start, Rec.weight])
  · simp only [Rec.weight_cons]
    rw [mean_add_const]
    have := key _ m (Rec.weight (fun c => (o c).toNat) L) (Bool.toNat_le (o c)) l
    by_cases hE : E L
    · rw [ind_pos hE]
      exact add_le_add (mean_ind_le_one _ _) (mul_le_mul_left (Nat.cast_le.2 (le_add_self.trans this)) _)
    · rw [ind_neg hE, zero_add]
      refine (add_le_add (fresh c L hE) le_rfl).trans ?_
      rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_left (Nat.cast_le.2 this) _
  · simp only [Rec.weight_cons]
    have := key _ m (L.weight fun c => (o c).toNat) (Bool.toNat_le (o c)) l
    exact add_le_add (ind_mono (known c a L h)) (mul_le_mul_left (Nat.cast_le.2 (le_add_self.trans this)) _)
end Pingo.Game
