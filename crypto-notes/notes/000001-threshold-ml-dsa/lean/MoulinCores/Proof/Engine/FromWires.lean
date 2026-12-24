import MoulinCores.Statement.Engine.Gates
import MoulinCores.Proof.Circuits.Gates

/-! # From kept wires to circuits as data -/
noncomputable section
namespace MoulinCores.Run.FromWires
open Common Finset Classical Circuits Circuits.Gates
variable {Pub V I Ω : Type}

theorem lin_congr {l : Lin Pub V} {T} (h : l.Reads T) (π) {x y : V → Bit} (e : ∀ v, T v → x v = y v) : l.value π x = l.value π y := by
  unfold Lin.value; rw [List.map_congr_left fun t ht => by rw [e _ (h t ht)]]
theorem quad_congr {φ : Run.Quad Pub V} {T} (h : φ.Reads T) (π) {x y : V → Bit} (e : ∀ v, T v → x v = y v) : φ.value π x = φ.value π y := by
  unfold Run.Quad.value
  rw [List.map_congr_left fun t ht => by rw [lin_congr (h.1 t ht).1 π e, lin_congr (h.1 t ht).2 π e], lin_congr h.2 π e]

variable [Fintype V] (x : Pub → V → Ω → Bit) (T : V → Prop) (g : Pub → Ω → Bit)
theorem exists_lin (h : ∀ π, Linear (x π '' {v | T v}) (g π)) : ∃ l : Lin Pub V, l.Reads T ∧ ∀ π ω, l.value π (x π · ω) = g π ω := by
  have key (π : Pub) : ∃ (c : V → Bit) (d : Bit), ∀ ω, ∑ v with T v, c v * x π v ω + d = g π ω := by
    refine Submodule.span_induction (p := fun g _ => ∃ (c : V → Bit) (d : Bit), ∀ ω, ∑ v with T v, c v * x π v ω + d = g ω) ?_
      ⟨0, 0, by simp⟩ ?_ ?_ (h π)
    · rintro _ (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨0, 1, by simp⟩
      · exact ⟨Pi.single v 1, 0, fun ω => by simp [Pi.single_apply, show T v from hv]⟩
    · rintro a b - - ⟨c, d, e⟩ ⟨c', d', e'⟩
      exact ⟨c + c', d + d', fun ω => by simp only [Pi.add_apply, ← e, ← e', add_mul, sum_add_distrib]; ring⟩
    · rintro r a - ⟨c, d, e⟩
      exact ⟨r • c, r * d, fun ω => by simp only [Pi.smul_apply, smul_eq_mul, ← e, mul_add, mul_sum, mul_assoc]⟩
  choose c d e using key
  refine ⟨⟨(univ.filter T).toList.map fun v => (v, (c · v)), d⟩, fun t ht => ?_, fun π ω => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht; simpa using hv
  · rw [← e, Lin.value, List.map_map, ← sum_map_toList]; rfl
theorem exists_quad (h : ∀ π, Gates.Quad (x π '' {v | T v}) (g π)) :
    ∃ φ : Run.Quad Pub V, φ.Reads T ∧ ∀ π ω, φ.value π (x π · ω) = g π ω := by
  let P (π : Pub) (g : Ω → Bit) := ∃ (c : V → Ω → Bit) (d : Ω → Bit), (∀ v, Linear (x π '' {v | T v}) (c v)) ∧ Linear (x π '' {v | T v}) d ∧
    ∀ ω, ∑ v with T v, x π v ω * c v ω + d ω = g ω
  have key (π : Pub) : P π (g π) := by
    refine Submodule.span_induction (p := fun g _ => P π g) ?_ ⟨0, 0, fun _ => Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩ ?_ ?_ (h π)
    · rintro _ ⟨a, rfl | ⟨v, hv, rfl⟩, b, hb, rfl⟩
      · exact ⟨0, b, fun _ => Submodule.zero_mem _, Submodule.subset_span hb, by simp⟩
      · refine ⟨Pi.single v b, 0, fun u => ?_, Submodule.zero_mem _, fun ω => by simp [Pi.single_apply, ite_apply, show T v from hv]⟩
        rw [Pi.single_apply]; split_ifs
        exacts [Submodule.subset_span hb, Submodule.zero_mem _]
    · rintro a b - - ⟨c, d, l, m, e⟩ ⟨c', d', l', m', e'⟩
      exact ⟨c + c', d + d', fun v => Submodule.add_mem _ (l v) (l' v), Submodule.add_mem _ m m',
        fun ω => by simp only [Pi.add_apply, ← e, ← e', mul_add, sum_add_distrib]; ring⟩
    · rintro r a - ⟨c, d, l, m, e⟩
      exact ⟨r • c, r • d, fun v => Submodule.smul_mem _ r (l v), Submodule.smul_mem _ r m,
        fun ω => by simp only [Pi.smul_apply, smul_eq_mul, ← e, mul_add, mul_sum, mul_left_comm]⟩
  choose c d l m e using key
  choose L hL eL using fun v => exists_lin x T (c · v) fun π => l π v
  obtain ⟨M, hM, eM⟩ := exists_lin x T d m
  refine ⟨⟨(univ.filter T).toList.map fun v => (⟨[(v, 1)], 0⟩, L v), M⟩, ⟨fun t ht => ?_, hM⟩, fun π ω => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
    exact ⟨fun t ht => by rw [List.mem_singleton.1 ht]; simpa using hv, hL v⟩
  · rw [← e, Run.Quad.value, List.map_map, ← sum_map_toList, eM]
    congr 2
    exact List.map_congr_left fun v _ => by simp only [Function.comp, eL]; simp [Lin.value]

theorem kept_get : ∀ {l : List (Ω → Bit)} {W}, Kept W l → ∀ i (hi : i < l.length), Gates.Quad (with' W (l.take i)) l[i]
  | _ :: _, _, h, 0, _ => quad_mono Set.subset_union_left h.1
  | _ :: _, _, h, i + 1, hi => quad_mono (fun x hx => by
      simp only [Set.mem_union, Set.mem_setOf_eq, List.take_succ_cons, List.mem_cons, Set.mem_insert_iff] at hx ⊢; tauto)
      (kept_get h.2 i (Nat.lt_of_succ_lt_succ hi))

/-- The input bits, as wires. -/
abbrev inputs (I : Type) : Set ((I → Bit) → Bit) := Set.range fun i ω => ω i
/-- A list of kept wires is a circuit with one gate for each, and each sum or form in these wires is one of the circuit. -/
theorem exists_circuit [Fintype I] (l : List (Pub → (I → Bit) → Bit)) (h : ∀ π, Kept (inputs I) (l.map (· π))) :
    ∃ c : Circuit Pub I, c.Layered ∧ Fintype.card c.Gate = l.length ∧
      (∀ g : Pub → (I → Bit) → Bit, (∀ π, Linear (with' (inputs I) (l.map (· π))) (g π)) →
        ∃ f : Lin Pub (I ⊕ c.Gate), ∀ π ω, f.value π (c.wires π ω) = g π ω) ∧
      ∀ g : Pub → (I → Bit) → Bit, (∀ π, Gates.Quad (with' (inputs I) (l.map (· π))) (g π)) →
        ∃ f : Run.Quad Pub (I ⊕ c.Gate), ∀ π ω, f.value π (c.wires π ω) = g π ω := by
  let x (π : Pub) : I ⊕ Fin l.length → (I → Bit) → Bit := Sum.elim (fun i ω => ω i) fun j => l[j] π
  have sub (π : Pub) (n : ℕ) : with' (inputs I) ((l.map (· π)).take n) ⊆ x π '' {v | Sum.elim (fun _ => True) (fun j : Fin l.length => j.val + 1 < n + 1) v} := by
    rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨.inl i, trivial, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      simp only [List.length_take, List.length_map, lt_min_iff] at hj
      exact ⟨.inr ⟨j, hj.2⟩, Nat.succ_lt_succ hj.1, by simp [x]⟩
  choose φ reads value using fun j : Fin l.length => exists_quad x _ (l[j] ·) fun π =>
    quad_mono (sub π j) (by simpa using kept_get (h π) j (by simp))
  let c : Circuit Pub I := { Gate := Fin l.length, layer := (·.val + 1), depth := l.length, form := φ }
  have up (π ω) (r) (j : Fin l.length) : j.val < r → c.upTo π ω r j = l[j] π ω := by
    induction r generalizing j with
    | zero => exact fun h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro hj
      simp only [Circuit.upTo]
      split_ifs with e
      · rw [← value j π ω]
        refine quad_congr (reads j) π ?_
        rintro (i | i) hi
        · rfl
        · exact ih i (by have : i.val + 1 < j.val + 1 := hi; have : j.val + 1 = r + 1 := e; omega)
      · exact ih j (by have : j.val + 1 ≠ r + 1 := e; omega)
  have wires (π ω) : c.wires π ω = (x π · ω) := funext fun | .inl _ => rfl | .inr j => up π ω _ j j.2
  have all (π : Pub) := sub π l.length
  simp only [← List.map_take, List.take_length] at all
  refine ⟨c, fun j => ⟨Nat.succ_pos _, j.2, reads j⟩, by simp [c], fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨f, -, e⟩ := exists_lin x _ g fun π => lin_mono (all π) (hg π)
    exact ⟨f, fun π ω => wires π ω ▸ e π ω⟩
  · obtain ⟨f, -, e⟩ := exists_quad x _ g fun π => quad_mono (all π) (hg π)
    exact ⟨f, fun π ω => wires π ω ▸ e π ω⟩

end MoulinCores.Run.FromWires
