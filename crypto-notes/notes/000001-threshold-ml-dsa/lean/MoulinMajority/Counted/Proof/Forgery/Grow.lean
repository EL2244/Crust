import MoulinMajority.Counted.Proof.Forgery.Plan
import MoulinMajority.Counted.Proof.Forgery.Thin
open Cost Cost.Circuit
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Forgery
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Cost.Circuit (apart keyBits)
open MoulinMajority.Counted.Forgery.Thin (Lean Open)
variable {κ κ' b b' n n' : ℕ} {w₀ w₁ w k : Val}

theorem Since.refl (κ : ℕ) (w : Val) : Since κ w w := ⟨le_rfl, ∅, Nat.zero_le _, nofun, fun _ _ => rfl⟩
theorem Tab.empty (h : w.fst = num 0) (h' : w.snd = num 0) : Tab κ b n w :=
  ⟨⟨0, Nat.zero_le _, h⟩, h' ▸ Thin.lean_zero _, fun k => ⟨0, by rw [h', get_zero], Nat.zero_le _⟩,
    Nat.zero_le _, ∅, Nat.zero_le _, nofun, fun k _ => by rw [h']; rfl⟩

namespace Grow

variable {T T' : Val}
theorem apart_numbers (h : _root_.Cost.Lean [] T) (h' : _root_.Cost.Lean [] T') (N : ∀ k : Val, ∃ i, T'.get k.path = num i) {K : Finset Val}
    (H : ∀ k ∉ K, T.get k.path = T'.get k.path) :
    ∀ (x : Val) (p : List Bool), T'.get p = x → Open p → apart (T.get p) x ≤ ∑ k ∈ K with p <+: k.path, (k.path.length - p.length + 1) := by
  intro x
  have some (x : Val) (p : List Bool) (ex : T'.get p = x) (ho : Open p) (d : T.get p ≠ x) : ∃ k ∈ K, p <+: k.path := by
    by_contra c
    exact d ((Thin.same_under h h' _ p le_rfl List.nil_prefix ho fun k u => H k fun m => c ⟨k, m, u⟩).trans ex)
  induction x with
  | num n =>
    intro p ex ho
    rw [apart]
    split_ifs with d
    · exact Nat.zero_le _
    obtain ⟨k, m, u⟩ := some _ p ex ho d
    have := single_le_sum (f := fun k : Val => k.path.length - p.length + 1) (fun _ _ => Nat.zero_le _)
      ((mem_filter (p := fun k : Val => p <+: k.path)).2 ⟨m, u⟩)
    omega
  | pair x y ihx ihy =>
    intro p ex ho
    rw [apart]
    split_ifs with d
    · exact Nat.zero_le _
    obtain ⟨k, m, u⟩ := some _ p ex ho d
    have e (k : Val) (q : k.path = p) : False := by
      obtain ⟨i, z⟩ := N k
      rw [q, ex] at z; cases z
    have a := ihx (p ++ [false]) (by rw [Thin.get_append, ex]; rfl) (ho.step e _)
    have c := ihy (p ++ [true]) (by rw [Thin.get_append, ex]; rfl) (ho.step e _)
    rw [Thin.get_append] at a c
    have turn (k : Val) (u : p <+: k.path) : ∃ t r, k.path = p ++ t :: r := by
      obtain ⟨_ | ⟨t, r⟩, q⟩ := u
      exacts [absurd (by rw [← q, List.append_nil]) (e k), ⟨t, r, q.symm⟩]
    have split : ∑ k ∈ K with p ++ [false] <+: k.path, (k.path.length - (p ++ [false]).length + 1) +
        ∑ k ∈ K with p ++ [true] <+: k.path, (k.path.length - (p ++ [true]).length + 1) +
        ∑ k ∈ K with p <+: k.path, 1 ≤ ∑ k ∈ K with p <+: k.path, (k.path.length - p.length + 1) := by
      simp only [sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      by_cases u : p <+: k.path
      · obtain ⟨t, r, q⟩ := turn k u
        have l : k.path.length = p.length + r.length + 1 := by rw [q]; simp; omega
        have f (c : Bool) : p ++ [c] <+: k.path ↔ c = t := by
          rw [q, List.prefix_append_right_inj]; simp
        rw [if_pos u, if_pos u]; simp only [f, List.length_append, List.length_singleton]
        cases t <;> simp <;> omega
      · have n (c : Bool) : ¬ p ++ [c] <+: k.path := fun z => u ((List.prefix_append _ _).trans z)
        simp only [n, u, if_false]; omega
    have one := single_le_sum (f := fun _ : Val => 1) (fun _ _ => Nat.zero_le _) ((mem_filter (p := fun k : Val => p <+: k.path)).2 ⟨m, u⟩)
    change apart (T.get p).fst x ≤ _ at a; change apart (T.get p).snd y ≤ _ at c
    omega
theorem whole_bits (l : b ≤ 2 ^ 64) : (Shape.bits b).whole ≤ b + 6 := by
  cases b with
  | zero => decide
  | succ b =>
    have : (b + 1) / 2 ^ 64 ≤ 1 := Nat.div_le_of_le_mul (by omega)
    simp only [Shape.bits, Shape.whole, Shape.reads, Shape.text, Need.cut, Need.fst, Need.snd, Val.size, Nat.size_zero]
    omega
theorem holds_bits {i : ℕ} (l : i.size ≤ b) : (Shape.bits b).Holds (num i) := by
  cases b with
  | zero => exact congrArg num (Nat.size_eq_zero.1 (Nat.le_zero.1 l))
  | succ b => exact l
end Grow
theorem Since.writes {κ₀ κ₁ b₀ b₁ n₀ n₁ : ℕ} (h : Since κ w₀ w) (h₀ : Tab κ₀ b₀ n₀ w₀) (h₁ : Tab κ₁ b₁ n₁ w) (l : b ≤ 2 ^ 64) (T : Val) :
    (Shape.table T (.bits b)).Writes keyBits w₀.snd w.snd ((w.fst.nat - w₀.fst.nat) * (4 * κ + b + 8)) := by
  obtain ⟨-, K, c, d, e⟩ := h
  refine ⟨K, fun k m _ => e k m, ?_⟩
  have a := (Forgery.Grow.apart_numbers h₀.2.1 h₁.2.1 (fun k => let ⟨i, u, _⟩ := h₁.2.2.1 k; ⟨i, u⟩) e _ [] rfl Thin.open_nil).trans
    (sum_le_sum_of_subset (filter_subset _ _))
  refine (Nat.add_le_add_right a _).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul K _ (4 * κ + b + 8) fun k m => ?_).trans (Nat.mul_le_mul_right _ c)
  have := Thin.length_path k; have := d k m; have := Forgery.Grow.whole_bits l
  omega
theorem Tab.writes (h : Tab κ b' n w) (l : b ≤ 2 ^ 64) (T : Val) :
    (Shape.table T (.bits b)).Writes keyBits (num 0) w.snd (w.fst.nat * (4 * κ + b + 8)) :=
  h.2.2.2.writes (Tab.empty (κ := 0) (b := 0) (n := 0) rfl rfl) h l T
theorem Tab.holds (h : Tab κ b n w) (l : b ≤ b') (T : Val) : ((Shape.table T (.bits b')).fill w.snd).Holds w.snd :=
  ⟨rfl, fun k => let ⟨i, u, s⟩ := h.2.2.1 k; u ▸ Forgery.Grow.holds_bits (s.trans l)⟩
end MoulinMajority.Counted.Forgery
