import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Proof.Packed.Base
/-! # The place of a party in a turned list -/
namespace Refine.Moulin.Pk
open Rust
open MoulinMajority

def turnPlace (m p g : ℕ) : ℕ := (p + m - g % m) % m

theorem turnPlace_add {m p g : ℕ} (hp : p < m) : (turnPlace m p g + g) % m = p := by
  have hm : 0 < m := by omega
  have hr := Nat.mod_lt g hm
  have hd := Nat.mod_add_div g m
  unfold turnPlace
  rw [Nat.mod_add_mod]
  have e : p + m - g % m + g = p + m * (1 + g / m) := by
    rw [Nat.mul_add, Nat.mul_one]
    generalize g % m = r at hr hd ⊢
    generalize m * (g / m) = v at hd ⊢
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

theorem mem_rotate_take {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {p : ℕ} (hp : p < l.length) (g c : ℕ) :
    l[p] ∈ (l.rotate g).take c ↔ turnPlace l.length p g < c := by
  have hm : 0 < l.length := by omega
  have hq : turnPlace l.length p g < (l.rotate g).length := by rw [List.length_rotate]; exact Nat.mod_lt _ hm
  have h1 : (l.rotate g)[turnPlace l.length p g] = l[p] := by
    rw [List.getElem_rotate]
    congr 1
    exact turnPlace_add hp
  have hn : (l.rotate g).Nodup := (List.nodup_rotate).2 hl
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := List.mem_take_iff_getElem.1 h
    have hi' : i < (l.rotate g).length := by omega
    have := (hn.getElem_inj_iff (i := i) (j := turnPlace l.length p g) (hi := hi') (hj := hq)).1 (e.trans h1.symm)
    omega
  · intro h
    rw [← h1]
    exact List.mem_take_iff_getElem.2 ⟨_, by rw [List.length_rotate] at hq ⊢; omega, rfl⟩

theorem mem_rotate_drop {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {p : ℕ} (hp : p < l.length) (g c : ℕ) :
    l[p] ∈ (l.rotate g).drop c ↔ ¬ turnPlace l.length p g < c := by
  have hn : (l.rotate g).Nodup := (List.nodup_rotate).2 hl
  have hmem : l[p] ∈ l.rotate g := List.mem_rotate.2 (List.getElem_mem hp)
  rw [← mem_rotate_take hl hp g c]
  constructor
  · intro hd ht
    have := List.disjoint_take_drop hn (le_refl c)
    exact this ht hd
  · intro ht
    rw [← List.take_append_drop c (l.rotate g), List.mem_append] at hmem
    exact hmem.resolve_left ht

theorem turnPlace_period (m p q g : ℕ) : turnPlace m p (m * q + g) = turnPlace m p g := by
  unfold turnPlace; rw [Nat.mul_add_mod]

theorem turnPlace_lt {m p : ℕ} (hp : p < m) (g : ℕ) : turnPlace m p g < m := Nat.mod_lt _ (by omega)

theorem turnPlace_injOn {m p : ℕ} (hp : p < m) : Set.InjOn (turnPlace m p) (Finset.range m : Set ℕ) := by
  intro a ha b hb e
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have h1 := turnPlace_add (g := a) hp
  have h2 := turnPlace_add (g := b) hp
  rw [e] at h1
  have : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' (turnPlace m p b) (h1.trans h2.symm)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem count_period {m p : ℕ} (hp : p < m) (f : ℕ) :
    (List.range m).countP (fun g => decide (f ≤ turnPlace m p g)) = m - f := by
  have hc : (List.range m).countP (fun g => decide (f ≤ turnPlace m p g)) =
      ((Finset.range m).filter fun g => f ≤ turnPlace m p g).card := by
    rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
    rfl
  have him : (Finset.range m).image (turnPlace m p) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (turnPlace_lt hp g)
    · rw [Finset.card_image_of_injOn (turnPlace_injOn hp)]
  rw [hc, ← Finset.card_image_of_injOn ((turnPlace_injOn hp).mono (Finset.filter_subset _ _)), ← Finset.filter_image,
    him]
  have : (Finset.range m).filter (fun q => f ≤ q) = Finset.Ico f m := by
    ext q; simp [Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]

theorem count_turns {m p : ℕ} (hp : p < m) (f n : ℕ) :
    (List.range n).countP (fun g => decide (f ≤ turnPlace m p g)) =
      n / m * (m - f) + (List.range (n % m)).countP (fun g => decide (f ≤ turnPlace m p g)) := by
  have key : ∀ q r : ℕ, (List.range (m * q + r)).countP (fun g => decide (f ≤ turnPlace m p g)) =
      q * (m - f) + (List.range r).countP (fun g => decide (f ≤ turnPlace m p g)) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have e : m * (q + 1) + r = m * q + (m + r) := by ring
      rw [e, ih, List.range_add, List.countP_append, List.countP_map, count_period hp]
      have : (fun g => decide (f ≤ turnPlace m p g)) ∘ (m + ·) = fun g => decide (f ≤ turnPlace m p g) := by
        funext g; simp only [Function.comp]; have := turnPlace_period m p 1 g; rw [Nat.mul_one] at this; rw [this]
      rw [this]; ring
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [key]
end Refine.Moulin.Pk
