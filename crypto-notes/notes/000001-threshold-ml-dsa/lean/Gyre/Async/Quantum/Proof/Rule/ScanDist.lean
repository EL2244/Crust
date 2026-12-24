import Gyre.Async.Quantum.Proof.Rule.Scan
open Common
noncomputable section
namespace Gyre.Async.Ahead
open Classical Function
open scoped ENNReal
variable {X Q σ β : Type} {Y : X → Type} {R : Q → Type} {ν : (x : X) → PMF (Y x)}

theorem anew_cons (ρ : (x : X) → Y x) (x : X) (S : List X) (g : ((x : X) → Y x) → ℝ≥0∞) :
    mean (anew ν ρ (x :: S)) g = mean (anew ν ρ S) fun τ => mean (ν x) fun a => g (update τ x a) := by
  simp [anew]
theorem anew_off {ρ τ : (x : X) → Y x} {L : List X} (h : τ ∈ (anew ν ρ L).support) {y : X} (hy : y ∉ L) : τ y = ρ y := by
  induction L generalizing τ with
  | nil =>
    have : τ = ρ := by simpa [anew, pure] using h
    rw [this]
  | cons x S ih =>
    simp only [anew, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨τ', h1, a, -, rfl⟩ := h
    rw [update_of_ne (fun e => hy (by rw [e]; exact List.mem_cons_self)), ih h1 fun e => hy (List.mem_cons_of_mem _ e)]
theorem anew_again (ρ : (x : X) → Y x) {y : X} {L : List X} (hy : y ∈ L) (g : ((x : X) → Y x) → ℝ≥0∞) :
    mean (anew ν ρ L) g = mean (anew ν ρ L) fun τ => mean (ν y) fun a => g (update τ y a) := by
  induction L generalizing g with
  | nil => cases hy
  | cons x S ih =>
    rw [anew_cons, anew_cons]
    by_cases e : y = x
    · subst e
      simp only [update_idem, mean_const]
    · rw [ih ((List.mem_cons.1 hy).resolve_left e)]
      refine mean_congr _ fun τ _ => ?_
      rw [mean_comm]
      simp only [update_comm e]
theorem anew_twice (ρ : (x : X) → Y x) {S L : List X} (h : L ⊆ S) (g : ((x : X) → Y x) → ℝ≥0∞) :
    mean (anew ν ρ S) g = mean (anew ν ρ S) fun τ => mean (anew ν τ L) g := by
  induction L generalizing g with
  | nil => simp [anew]
  | cons x L ih =>
    simp only [anew_cons]
    rw [← ih (fun z hz => h (List.mem_cons_of_mem _ hz)), ← anew_again ρ (h List.mem_cons_self)]

def miss (p : PMF β) (B : Set β) : PMF β := if h : ∃ a ∈ Bᶜ, a ∈ p.support then p.filter Bᶜ h else p
theorem mean_mem (p : PMF β) (B : Set β) : mean p (fun a => ind (a ∈ B)) = p.toOuterMeasure B := by
  rw [PMF.toOuterMeasure_apply, mean]
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ B <;> simp [ind, h]
theorem mean_miss (p : PMF β) (B : Set β) (g : β → ℝ≥0∞) :
    mean p (fun a => ind (a ∉ B) * g a) = mean p (fun a => ind (a ∉ B)) * mean (miss p B) g := by
  unfold miss
  split_ifs with h
  · have e : mean p (fun a => ind (a ∉ B)) = ∑' a, Bᶜ.indicator p a := (mean_mem p Bᶜ).trans (PMF.toOuterMeasure_apply ..)
    have h0 : ∑' a, Bᶜ.indicator p a ≠ 0 := by
      obtain ⟨a, ha, hs⟩ := h
      exact fun e => hs (by simpa [ha] using ENNReal.tsum_eq_zero.1 e a)
    have h1 : ∑' a, Bᶜ.indicator p a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (e ▸ mean_le _ fun a _ => ind_le_one _)
    rw [e, ← mean_mul, mean, mean]
    refine tsum_congr fun a => ?_
    rw [PMF.filter_apply, mul_assoc, ← mul_assoc _⁻¹, ENNReal.inv_mul_cancel h0 h1, one_mul]
    by_cases ha : a ∈ B <;> simp [ind, ha]
  · have z : ∀ a ∈ p.support, ind (a ∉ B) = 0 := fun a ha => if_neg fun hb => h ⟨a, hb, ha⟩
    rw [mean_congr p (g' := fun _ => 0) fun a ha => by rw [z a ha, zero_mul], mean_congr p z]
    simp
theorem mean_hit (p : PMF β) (B : Set β) (g : β → ℝ≥0∞) :
    mean p (fun a => mean (miss p B) fun b => g (if a ∈ B then b else a) * ind (a ∈ B)) =
      p.toOuterMeasure B * mean (miss p B) g := by
  rw [← mean_mem, mul_comm, ← mean_mul]
  refine mean_congr _ fun a _ => ?_
  by_cases h : a ∈ B <;> simp [ind, h]
theorem mean_redraw (p : PMF β) (B : Set β) (g : β → ℝ≥0∞) :
    mean p (fun a => mean (miss p B) fun b => g (if a ∈ B then b else a)) = mean (miss p B) g := by
  have e : ∀ a, (mean (miss p B) fun b => g (if a ∈ B then b else a)) =
      mean (miss p B) g * ind (a ∈ B) + ind (a ∉ B) * g a := fun a => by
    by_cases h : a ∈ B <;> simp [ind, h]
  simp only [e]
  rw [mean_add, mean_mul, mean_miss, mul_comm, ← add_mul, ← mean_add,
    mean_congr p (g' := fun _ => 1) fun a _ => by by_cases h : a ∈ B <;> simp [ind, h], mean_const, one_mul]

namespace Scan
variable (D : Scan X Y Q R σ) (ν)
def pairs (ρ : (x : X) → Y x) : List X → PMF (((x : X) → Y x) × ((x : X) → Y x))
  | [] => PMF.pure (ρ, ρ)
  | x :: L => (pairs ρ L).bind fun t => (ν x).bind fun a => (miss (ν x) (D.bad t.2 x)).bind fun b =>
      PMF.pure (update t.1 x a, update t.2 x (if a ∈ D.bad t.2 x then b else a))
structure Sorted (L : List X) : Prop where
  call : ∀ y ∈ L, D.call y
  once : L.Nodup
  self : ∀ y ∈ L, y ∉ D.pre y
  late : L.Pairwise fun x y => x ∉ D.pre y
def Rare (L : List X) (t : ((x : X) → Y x) × ((x : X) → Y x)) (y : X) : Prop := y ∈ L ∧ t.1 y ∈ D.bad t.2 y
variable {D ν} {ρ : (x : X) → Y x} {L : List X} {o : Q → Bool} {w : ℕ} {ε : ℝ≥0∞}
theorem Sorted.tail {x : X} (h : D.Sorted (x :: L)) : D.Sorted L :=
  ⟨fun y hy => h.call y (List.mem_cons_of_mem _ hy), h.once.of_cons, fun y hy => h.self y (List.mem_cons_of_mem _ hy),
    h.late.of_cons⟩
theorem pairs_fst (g : ((x : X) → Y x) → ℝ≥0∞) : mean (D.pairs ν ρ L) (fun t => g t.1) = mean (anew ν ρ L) g := by
  induction L generalizing g with
  | nil => simp [pairs, anew]
  | cons x L ih =>
    rw [anew_cons, ← ih]
    simp only [pairs, mean_bind, mean_pure, mean_const]
theorem bad_update (hD : D.Good ν o w ε) {x y : X} (hx : D.call x) (hy : x ∉ D.pre y) (G : (x : X) → Y x) (c : Y x) :
    D.bad (update G x c) y = D.bad G y :=
  hD.badLoc _ _ y (fun z hz => update_of_ne (fun e : z = x => hz (e ▸ hx)) ..)
    fun z hz => update_of_ne (fun e : z = x => hy (e ▸ hz)) ..
theorem pairs_support (hD : D.Good ν o w ε) (hL : D.Sorted L) {t} (ht : t ∈ (D.pairs ν ρ L).support) :
    (∀ y ∉ L, t.1 y = ρ y) ∧ ∀ y, ¬ D.Rare L t y → t.1 y = t.2 y := by
  induction L generalizing t with
  | nil =>
    obtain rfl : t = (ρ, ρ) := by simpa [pairs] using ht
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons x L ih =>
    simp only [pairs, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
    obtain ⟨t', h1, a, -, b, -, rfl⟩ := ht
    obtain ⟨i1, i2⟩ := ih hL.tail h1
    have hx := hL.call x List.mem_cons_self
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · dsimp only
      rw [update_of_ne (fun e => hy (by rw [e]; exact List.mem_cons_self)), i1 y fun e => hy (List.mem_cons_of_mem _ e)]
    · dsimp only
      by_cases e : y = x
      · subst e
        rw [update_self, update_self, if_neg fun ha => hy ⟨List.mem_cons_self, ?_⟩]
        dsimp only
        rwa [update_self, bad_update hD hx (hL.self y List.mem_cons_self)]
      · rw [update_of_ne e, update_of_ne e]
        refine i2 y fun hr => hy ⟨List.mem_cons_of_mem _ hr.1, ?_⟩
        dsimp only
        rw [update_of_ne e, bad_update hD hx (List.rel_of_pairwise_cons hL.late hr.1)]
        exact hr.2
theorem rare_le (hD : D.Good ν o w ε) (hL : D.Sorted L) {y : X} (hy : y ∈ L) (f : ((x : X) → Y x) → ℝ≥0∞) :
    mean (D.pairs ν ρ L) (fun t => f t.2 * ind (t.1 y ∈ D.bad t.2 y)) ≤ ε * mean (D.pairs ν ρ L) fun t => f t.2 := by
  induction L generalizing f with
  | nil => cases hy
  | cons x L ih =>
    have hx := hL.call x List.mem_cons_self
    simp only [pairs, mean_bind, mean_pure]
    by_cases e : y = x
    · subst e
      rw [← mean_mul]
      refine mean_mono _ fun t _ => ?_
      simp only [update_self, bad_update hD hx (hL.self y List.mem_cons_self)]
      rw [mean_hit (ν y) _ fun c => f (update t.2 y c), mean_redraw (ν y) _ fun c => f (update t.2 y c)]
      exact mul_le_mul_left (hD.share _ _) _
    · have hy' := (List.mem_cons.1 hy).resolve_left e
      simp only [update_of_ne e, bad_update hD hx (List.rel_of_pairwise_cons hL.late hy')]
      refine le_trans (le_of_eq (mean_congr _ fun t _ => ?_)) (ih hL.tail hy' fun G => mean (ν x) fun a =>
        mean (miss (ν x) (D.bad G x)) fun b => f (update G x (if a ∈ D.bad G x then b else a)))
      simp only [mul_comm _ (ind _), mean_mul]
theorem named_le (hD : D.Good ν o w ε) (hL : D.Sorted L) (N : ((x : X) → Y x) → List X) {m : ℕ} (hN : ∀ G, (N G).length ≤ m) :
    mean (D.pairs ν ρ L) (fun t => ind (∃ y ∈ N t.2, D.Rare L t y)) ≤ m * ε := by
  calc _ ≤ mean (D.pairs ν ρ L) fun t => ∑ y ∈ L.toFinset, ind (y ∈ N t.2) * ind (t.1 y ∈ D.bad t.2 y) := by
        refine mean_mono _ fun t _ => ?_
        by_cases h : ∃ y ∈ N t.2, D.Rare L t y
        · obtain ⟨y, h1, h2, h3⟩ := h
          refine (ind_le_one _).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (List.mem_toFinset.2 h2)))
          simp [ind, h1, h3]
        · simp [ind, h]
    _ ≤ ∑ y ∈ L.toFinset, ε * mean (D.pairs ν ρ L) fun t => ind (y ∈ N t.2) := by
        rw [mean_sum]
        exact Finset.sum_le_sum fun y hy => rare_le hD hL (List.mem_toFinset.1 hy) fun G => ind (y ∈ N G)
    _ ≤ m * ε := by
        rw [← Finset.mul_sum, ← mean_sum, mul_comm]
        refine mul_le_mul_left (mean_le _ fun t _ => ?_) _
        have key : (L.toFinset.filter (· ∈ N t.2)).card ≤ m :=
          (Finset.card_le_card fun y hy => List.mem_toFinset.2 (Finset.mem_filter.1 hy).2).trans
            ((List.toFinset_card_le _).trans (hN _))
        refine le_trans (le_of_eq ?_) (Nat.cast_le.2 key)
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun y _ => by by_cases h : y ∈ N t.2 <;> simp [ind, h]
end Scan
end Gyre.Async.Ahead
