import Sponge.ShortDef
import Sponge.Path
import Sponge.Law
/-! SHAKE128 on one block: kinds of paths, and facts that hold for any rule. -/
namespace Threshold.Sponge.Sh
open Skel Classical
open E2E (Y)

theorem wide_eq {x y : St} : wide x = wide y ↔ ∀ i : Fin 200, 136 ≤ i.val → x i = y i := by
  unfold wide
  rw [List.map_inj_left]
  refine ⟨fun h i hi => h i ?_, fun h i hi => h i ?_⟩
  · exact List.mem_iff_getElem.2 ⟨i - 136, by rw [List.length_drop, List.length_finRange]; omega,
      by rw [List.getElem_drop, List.getElem_finRange]; exact Fin.ext (by show 136 + (i.val - 136) = i; omega)⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
    rw [List.getElem_drop, List.getElem_finRange]
    show 136 ≤ 136 + k
    omega
theorem wide_inner {x y : St} (h : wide x = wide y) : inner x = inner y := inner_eq.2 fun i hi => wide_eq.1 h i (by omega)
/-- The block ends in 32 zeros. -/
abbrev Flat (b : Bytes) : Prop := b.drop 136 = .replicate 32 0
theorem Flat.at {b : Bytes} (h : Flat b) {i : Nat} (hi : 136 ≤ i) : b.getD i 0 = 0 := by
  have e : b[i]? = (b.drop 136)[i - 136]? := by rw [List.getElem?_drop, show 136 + (i - 136) = i by omega]
  rw [List.getD_eq_getElem?_getD, e, h, List.getElem?_replicate]
  split <;> rfl
theorem flat_diff {x z : St} (h : wide z = wide x) : Flat (diff x z) := by
  refine List.ext_getElem (by rw [List.length_drop, length_diff, List.length_replicate]) fun k h1 h2 => ?_
  rw [List.length_replicate] at h2
  rw [List.getElem_drop, diff_at _ _ (by omega), wide_eq.1 h _ (by show 136 ≤ 136 + k; omega), Nat.xor_self, List.getElem_replicate]
theorem wide_mix (z : St) {b : Bytes} (h : Flat b) : wide z = wide (mix z b) :=
  wide_eq.2 fun i hi => Fin.ext (by rw [mix_val, h.at hi]; exact (Nat.xor_zero _).symm)
theorem diff_self (x : St) : diff x x = .replicate 168 0 :=
  List.ext_getElem (by rw [length_diff, List.length_replicate]) fun k h1 h2 => by
    rw [List.length_replicate] at h2
    rw [diff_at _ _ h2, Nat.xor_self, List.getElem_replicate]
theorem flat_one {x z : St} (h : wide z = wide x) : ∀ b ∈ [diff x z], Flat b := fun b hb => by
  rw [List.mem_singleton.1 hb]; exact flat_diff h
theorem same_of_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) h.1
    · exact ih h.2 ha' hb'
/-- The pair that a call and its answer make. -/
def pairOf : PQ → St → St × St
  | (true, x), a => (x, a)
  | (false, y), a => (a, y)
theorem known_mem {s : Sim} {p : PQ} {a : St} (h : s.known p = some a) : pairOf p a ∈ s.pairs := by
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.known, Option.map_eq_some_iff] at h <;> obtain ⟨e, he, rfl⟩ := h
  all_goals
    have m := List.mem_of_find?_eq_some he
    have k := List.find?_some he
    have k := of_decide_eq_true k
    subst k
    exact m
theorem unknown_fwd {s : Sim} {x : St} (h : s.known (true, x) = none) : ∀ e ∈ s.pairs, e.1 ≠ x := by
  simpa [Sim.known] using h
theorem unknown_back {s : Sim} {y : St} (h : s.known (false, y) = none) : ∀ e ∈ s.pairs, e.2 ≠ y := by
  simpa [Sim.known] using h
variable {next : Rule} {h : His}
theorem add_cases (next : Rule) (s : Sim) (p : PQ) (a : St) : ((s.known p).isSome ∧ s.add next p a = s) ∨ s.known p = none ∧
    ((∃ x, p = (true, x) ∧ next s x = none ∧ s.add next p a = { s with pairs := (x, a) :: s.pairs }) ∨
      (∃ x q, p = (true, x) ∧ next s x = some q ∧ s.add next p a = ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩) ∨
      ∃ y, p = (false, y) ∧ s.add next p a = { s with pairs := (a, y) :: s.pairs }) := by
  cases e : s.known p with
  | some b => exact .inl ⟨rfl, by simp [Sim.add, e]⟩
  | none =>
    refine .inr ⟨rfl, ?_⟩
    obtain ⟨_ | _, x⟩ := p
    · exact .inr (.inr ⟨x, rfl, by simp [Sim.add, e]⟩)
    · cases f : next s x with
      | none => exact .inl ⟨x, rfl, f, by simp only [Sim.add, e, f]; rfl⟩
      | some q => exact .inr (.inl ⟨x, q, rfl, f, by simp only [Sim.add, e, f]; rfl⟩)
theorem add_pairs (s : Sim) (p : PQ) (a : St) : ∀ e ∈ s.pairs, e ∈ (s.add next p a).pairs := fun e he => by
  rcases add_cases next s p a with ⟨-, k⟩ | ⟨-, ⟨_, -, -, k⟩ | ⟨_, _, -, -, k⟩ | ⟨_, -, k⟩⟩ <;> rw [k]
  · exact he
  all_goals exact List.mem_cons_of_mem _ he
theorem add_new {s : Sim} {p : PQ} (a : St) (h : s.known p = none) : pairOf p a ∈ (s.add next p a).pairs := by
  rcases add_cases next s p a with ⟨k, -⟩ | ⟨-, ⟨_, rfl, -, k⟩ | ⟨_, _, rfl, -, k⟩ | ⟨_, rfl, k⟩⟩
  · rw [h] at k; cases k
  all_goals rw [k]; exact List.mem_cons_self
end Threshold.Sponge.Sh
