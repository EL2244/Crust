import Ogive.Proof.Terms.Price
import Ogive.Proof.Terms.ValuesBooks
/-! # Terms: a ledger that bounds the charge

A *tariff* gives a cost to each pair of a public call and a handle, to each pair of handles and to each test, and it bounds the mass of a mark. If each call is
*fair* while no call has hit, the charge stays under the *total* of the tariff on the lists of the state. -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {s : 𝒯.State} (a : 𝒯.Vals)

/-! ## The lists of a state -/
/-- It holds on all states of a run. -/
structure State.Tidy (s : 𝒯.State) : Prop where
  nodup : s.made.Nodup
  sub : s.shut.Sublist s.made
theorem State.tidy_start : (State.start : 𝒯.State).Tidy := ⟨List.nodup_nil, .slnil⟩
theorem State.Tidy.next (h : s.Tidy) (x : 𝒯.Call) (y : x.Reply) : (s.next a x y).Tidy := by
  obtain ⟨h₁, h₂⟩ := h
  cases x with
  | make d =>
    by_cases m : d ∈ s.made
    · simpa only [State.next, State.note, if_pos m] using ⟨h₁, h₂⟩
    · simpa only [State.next, State.note, if_neg m] using ⟨List.nodup_cons.2 ⟨m, h₁⟩, h₂.cons₂ d⟩
  | bind d =>
    by_cases m : d ∈ s.made
    · simpa only [State.next, State.note, if_pos m] using ⟨h₁, h₂⟩
    · simpa only [State.next, State.note, if_neg m] using ⟨List.nodup_cons.2 ⟨m, h₁⟩, h₂.cons d⟩
  | unlock P => exact ⟨h₁, List.filter_sublist.trans h₂⟩
  | _ => exact ⟨h₁, h₂⟩
def Call.isAsk : 𝒯.Call → Bool | .ask _ => true | _ => false
def Call.isNew : 𝒯.Call → Bool | .make _ | .bind _ => true | _ => false
def Call.isTest : 𝒯.Call → Bool | .test _ => true | _ => false
def Call.isNote : 𝒯.Call → Bool | .note _ => true | _ => false
/-- The calls that the count of a state can count. -/
def Call.isCounted : 𝒯.Call → Bool | .ask _ | .make _ | .bind _ | .note _ => true | _ => false
section
variable (s) (x : 𝒯.Call) (y : x.Reply)
theorem State.asked_next : (s.next a x y).asked.length = s.asked.length + x.isAsk.toNat := by
  cases x <;> simp only [State.next, State.note] <;> first | rfl | (split_ifs <;> rfl)
theorem State.tried_next : (s.next a x y).tried.length = s.tried.length + x.isTest.toNat := by
  cases x <;> simp only [State.next, State.note] <;> first | rfl | (split_ifs <;> rfl)
theorem State.noted_next : (s.next a x y).noted.length = s.noted.length + x.isNote.toNat := by
  cases x <;> simp only [State.next, State.note] <;> first | rfl | (split_ifs <;> rfl)
theorem State.made_next : (s.next a x y).made.length ≤ s.made.length + x.isNew.toNat := by
  cases x <;> simp only [State.next, State.note] <;> first | exact le_rfl | (split_ifs <;> simp [Call.isNew])
theorem State.count_next : (s.next a x y).count ≤ s.count + x.isCounted.toNat := by
  have := s.asked_next a x y; have := s.noted_next a x y; have := s.made_next a x y
  unfold State.count
  cases x <;> simp only [Call.isAsk, Call.isNote, Call.isNew, Call.isCounted, Bool.toNat_true, Bool.toNat_false] at * <;> omega
theorem State.made_suffix : s.made <:+ (s.next a x y).made := by
  cases x <;> simp only [State.next, State.note] <;> first | exact List.suffix_rfl | (split_ifs <;> simp)
theorem State.asked_suffix : s.asked <:+ (s.next a x y).asked := by
  cases x <;> simp only [State.next, State.note] <;> first | exact List.suffix_rfl | (split_ifs <;> simp) | simp
theorem State.facts_suffix : s.facts <:+ (s.next a x y).facts := by
  cases x <;> simp only [State.next, State.note] <;>
    first | exact List.suffix_rfl | exact List.suffix_append _ _ | exact List.suffix_cons _ _ |
      (split_ifs; exacts [List.suffix_rfl, List.suffix_rfl]) |
      (split_ifs; exacts [List.suffix_rfl, (List.suffix_cons _ _).trans (List.suffix_cons _ _)])
end

/-! ## Tariffs -/
variable (𝒯) in
structure Tariff where (ask : 𝒯.Z → 𝒯.H → ℝ≥0∞) (pair : 𝒯.H → 𝒯.H → ℝ≥0∞) (test : 𝒯.T → ℝ≥0∞) (γ : ℝ≥0∞)
/-- The number of pairs among n things. -/
def tri : ℕ → ℕ | 0 => 0 | n + 1 => tri n + n
theorem tri_mono {n m : ℕ} (h : n ≤ m) : tri n ≤ tri m := monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _) h
theorem two_tri (n : ℕ) : 2 * tri n + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri]; nlinarith
theorem tri_le (n : ℕ) : (tri n : ℝ≥0∞) ≤ n ^ 2 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  exact_mod_cast (show tri n * 2 ≤ n ^ 2 by have := two_tri n; omega)
namespace Tariff
variable (τ : 𝒯.Tariff)
/-- Each handle against those that were made before it. -/
def pairs : List 𝒯.H → ℝ≥0∞ | [] => 0 | h :: l => (l.map (τ.pair h)).sum + pairs l
def asks (s : 𝒯.State) : ℝ≥0∞ := (s.asked.map fun z => (s.made.map (τ.ask z)).sum).sum
def total (s : 𝒯.State) : ℝ≥0∞ := τ.asks s + τ.pairs s.made + (s.tried.map τ.test).sum + τ.γ * tri s.count
/-- The call reads handles that are made, and its prices are under the tariff. -/
def Fair (s : 𝒯.State) : 𝒯.Call → Prop
  | .ask z => (∀ h ∈ s.shut, price s.facts (𝒯.point h · = z) ≤ τ.ask z h) ∧ peak (𝒯.ν z) (𝒯.mark z) ≤ τ.γ
  | .make h => h ∉ s.made → (∀ d ∈ 𝒯.needs h, d ∈ s.made) ∧ (∀ z ∈ s.asked, price s.facts (𝒯.point h · = z) ≤ τ.ask z h) ∧
      (∀ h' ∈ s.made, (price s.facts fun a => 𝒯.point h a = 𝒯.point h' a) ≤ τ.pair h h') ∧ peak (𝒯.μ h) (𝒯.stamp h) ≤ τ.γ
  | .bind h => h ∉ s.made → ¬ 𝒯.own h ∧ (∀ d ∈ 𝒯.needs h, d ∈ s.made) ∧
      (∀ h' ∈ s.made, h' ∈ s.shut ∨ 𝒯.own h' → (price s.facts fun a => 𝒯.point h a = 𝒯.point h' a) ≤ τ.pair h h') ∧ peak (𝒯.μ h) (𝒯.stamp h) ≤ τ.γ
  | .unlock _ | .note _ => True
  | .get h => h ∈ s.made
  | .look b => ∀ d ∈ 𝒯.reads b, d ∈ s.made
  | .test t => (∀ d ∈ 𝒯.uses t, d ∈ s.made) ∧ price s.facts (𝒯.holds t) ≤ τ.test t
variable {τ}
theorem total_start : τ.total .start = 0 := by simp [total, asks, pairs, State.start, State.count, tri]
theorem sum_sublist {β : Type} {l l' : List β} (h : l.Sublist l') {f g : β → ℝ≥0∞} (k : ∀ b ∈ l, f b ≤ g b) : (l.map f).sum ≤ (l'.map g).sum :=
  (List.sum_le_sum k).trans ((h.map g).sum_le_sum fun _ _ => zero_le)
theorem fee_zero {l : List 𝒯.H} (h : ∀ d ∈ l, d ∈ s.made) : s.fee l = 0 := if_pos h
theorem asks_cons (h : 𝒯.H) (l : List 𝒯.Z) (m : List 𝒯.H) : (l.map fun z => ((h :: m).map (τ.ask z)).sum).sum =
    (l.map (τ.ask · h)).sum + (l.map fun z => (m.map (τ.ask z)).sum).sum := by
  simp only [List.map_cons, List.sum_cons, List.sum_map_add]
theorem gain {x y u v p q c : ℝ≥0∞} {n : ℕ} (h : x + p ≤ y) (k : q ≤ c) (e : u = v) :
    x + u + c * tri n + (p + q * n) ≤ y + v + c * tri (n + 1) := by
  rw [tri, Nat.cast_add, mul_add, e]
  calc _ = x + p + v + (c * tri n + q * n) := by ring
    _ ≤ _ := by gcongr
/-- A fair call adds at least its cost to the total. -/
theorem total_next (t : s.Tidy) {x : 𝒯.Call} (f : τ.Fair s x) (y : x.Reply) : τ.total s + s.cost x ≤ τ.total (s.next a x y) := by
  cases x with
  | ask z =>
    have e : (s.next a (.ask z) y).count = s.count + 1 := by simp only [State.next, State.note, State.count, List.length_cons]; omega
    unfold total; rw [e]
    refine gain ?_ f.2 rfl
    simp only [State.next, State.note, asks, State.prices, List.map_cons, List.sum_cons]
    rw [add_right_comm, add_comm _ (List.sum _)]
    gcongr; exact sum_sublist t.sub f.1
  | make h =>
    by_cases m : h ∈ s.made
    · simp only [State.cost, State.prices, State.risk, if_pos m, add_zero, total, asks, State.next, State.note, State.count, le_refl]
    obtain ⟨f₁, f₂, f₃, f₄⟩ := f m
    have e : (s.next a (.make h) y).count = s.count + 1 := by simp only [State.next, State.note, if_neg m, State.count, List.length_cons]; omega
    unfold total; rw [e]
    simp only [State.cost, State.risk, if_neg m]
    refine gain ?_ f₄ (by simp only [State.next, State.note, if_neg m])
    simp only [State.next, State.note, asks, State.prices, if_neg m, asks_cons, pairs, fee_zero f₁, zero_add]
    calc _ ≤ (s.asked.map fun z => (s.made.map (τ.ask z)).sum).sum + τ.pairs s.made + ((s.asked.map (τ.ask · h)).sum + (s.made.map (τ.pair h)).sum) := by
          gcongr; exacts [List.sum_le_sum f₂, List.sum_le_sum f₃]
      _ = _ := by ring
  | bind h =>
    by_cases m : h ∈ s.made
    · simp only [State.cost, State.prices, State.risk, if_pos m, add_zero, total, asks, State.next, State.note, State.count, le_refl]
    obtain ⟨f₀, f₁, f₃, f₄⟩ := f m
    have e : (s.next a (.bind h) y).count = s.count + 1 := by simp only [State.next, State.note, if_neg m, State.count, List.length_cons]; omega
    unfold total; rw [e]
    simp only [State.cost, State.risk, if_neg m]
    refine gain ?_ f₄ (by simp only [State.next, State.note, if_neg m])
    simp only [State.next, State.note, asks, State.prices, if_neg m, if_neg f₀, asks_cons, pairs, fee_zero f₁, zero_add]
    calc _ ≤ (s.asked.map fun z => (s.made.map (τ.ask z)).sum).sum + τ.pairs s.made + ((s.asked.map (τ.ask · h)).sum + (s.made.map (τ.pair h)).sum) := by
          gcongr
          exact le_add_left (sum_sublist List.filter_sublist fun d r => f₃ d (List.mem_filter.1 r).1 (by simpa using (List.mem_filter.1 r).2))
      _ = _ := by ring
  | test u =>
    simp only [State.cost, State.prices, State.risk, fee_zero f.1, zero_add, add_zero, total, asks, State.next, State.note, State.count,
      List.map_cons, List.sum_cons]
    rw [add_right_comm, add_assoc _ (List.sum _), add_comm (List.sum _) (price _ _)]
    gcongr; exact f.2
  | get h => exact le_of_eq (by simp only [State.cost, State.prices, State.risk, fee_zero (List.forall_mem_singleton.2 f), add_zero]; rfl)
  | look b => exact le_of_eq (by simp only [State.cost, State.prices, State.risk, fee_zero f, add_zero]; rfl)
  | unlock P => exact le_of_eq (by simp only [State.cost, State.prices, State.risk, add_zero]; rfl)
  | note d =>
    simp only [State.cost, State.prices, State.risk, add_zero, total, asks, State.next, State.note, State.count, List.length_cons]
    gcongr; exact tri_mono (by omega)
end Tariff
variable (τ : 𝒯.Tariff) in
/-- The books are tidy, and the charge was under the total when it last moved. -/
structure State.Paid (s : 𝒯.State) : Prop where
  tidy : s.Tidy
  le : s.charge ≤ τ.total s
variable {τ : 𝒯.Tariff}
theorem State.paid_start : (State.start : 𝒯.State).Paid τ := ⟨tidy_start, zero_le⟩
theorem Tariff.total_mono (τ : 𝒯.Tariff) (s : 𝒯.State) (x : 𝒯.Call) (y : x.Reply) : τ.total s ≤ τ.total (s.next a x y) := by
  have p {l l' : List 𝒯.H} (h : l <:+ l') : τ.pairs l ≤ τ.pairs l' := by
    obtain ⟨u, rfl⟩ := h
    induction u with
    | nil => exact le_rfl
    | cons d u ih => exact le_add_left ih
  have m := s.made_suffix a x y; have k := s.asked_suffix a x y
  have c : s.count ≤ (s.next a x y).count := by
    have := m.length_le; have := k.length_le; have := s.noted_next a x y; unfold State.count; omega
  have t : s.tried.Sublist (s.next a x y).tried := by
    cases x <;> simp only [State.next, State.note] <;> first | exact .refl _ | (split_ifs <;> exact .refl _) | simp
  unfold Tariff.total Tariff.asks
  gcongr
  exacts [sum_sublist k.sublist fun _ _ => sum_sublist m.sublist fun _ _ => le_rfl, p m, sum_sublist t fun _ _ => le_rfl, tri_mono c]
/-- **The ledger.** A call must be fair only while no call has hit. -/
theorem State.Paid.next (h : s.Paid τ) {x : 𝒯.Call} (f : ¬ s.hit → τ.Fair s x) (y : x.Reply) : (s.next a x y).Paid τ := by
  refine ⟨h.tidy.next a x y, ?_⟩
  by_cases m : s.hit
  · exact ((State.Stop.next (.inl m) a x y).2.trans_le h.le).trans (τ.total_mono a s x y)
  · exact ((State.next_charge m a x y).trans_le (add_le_add_left h.le _)).trans (Tariff.total_next a h.tidy (f m) y)
end Ogive.Terms
