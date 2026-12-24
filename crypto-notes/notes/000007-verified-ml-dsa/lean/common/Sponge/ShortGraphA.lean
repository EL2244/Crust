import Sponge.ShortDef
import Sponge.Path
import Sponge.Law
/-! SHAKE128 on one block: kinds of paths, and facts that hold for any rule. -/
namespace MlDsa.Sponge
open Skel Classical
open Problems (Y)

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

theorem meets_iff {n : St × List Bytes} {x : St} :
    (if is128 n.2 = true then decide (n.1 = x) else decide (wide n.1 = wide x)) = true ↔ meets n x := by
  unfold meets
  split <;> exact decide_eq_true_iff
theorem is128_nil : is128 [] = false := not128 nofun
theorem path_succ (d M i) : path (d, M, i) ++ [.replicate 168 0] = path (d, M, i + 1) := by
  show (_ ++ _) ++ _ = _ ++ _
  rw [List.append_assoc, ← List.replicate_succ']
theorem is128_more : ∀ {p : List Bytes}, is128 p = true → ∀ q, is128 (p ++ q) = true
  | [], h, _ => by rw [is128_nil] at h; cases h
  | _ :: _, h, _ => h
theorem meets_wide {n : St × List Bytes} {x : St} (h : meets n x) : wide n.1 = wide x := by
  unfold meets at h
  split at h
  · rw [h]
  · exact h

variable {New : Test} {O : XQ → Y}
theorem mem_shows {n : St × List Bytes} {c} (hc : c ∈ shows n) : ∃ d M i k, parse n.2 = some (d, M, i) ∧ k < rate d ∧
    c = ((d, M, rate d * i + k), n.1 (.ofNat 200 k)) := by
  unfold shows at hc
  split at hc
  · rename_i d M i e
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact ⟨d, M, i, k, e, List.mem_range.1 hk, rfl⟩
  · cases hc
theorem asked_nodup {s : Sim} (hs : (s.nodes.map (·.2)).Nodup) : (s.asked.map (·.1)).Nodup := by
  unfold Sim.asked
  rw [List.Nodup, List.pairwise_map, List.pairwise_flatMap]
  refine ⟨fun n _ => ?_, (List.pairwise_map.1 hs).imp fun {n m} ne x hx y hy e => ne ?_⟩
  · unfold shows
    split
    · rw [List.pairwise_map]
      exact List.nodup_range.imp fun ne e => ne (by simpa using e)
    · exact .nil
  · obtain ⟨d, M, i, k, a, b, rfl⟩ := mem_shows hx
    obtain ⟨d', M', i', k', a', b', rfl⟩ := mem_shows hy
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have r := rate_pos d
    have e1 : (rate d * i + k) / rate d = i := by rw [Nat.mul_add_div r, Nat.div_eq_of_lt b]; rfl
    have e2 : (rate d * i' + k') / rate d = i' := by rw [Nat.mul_add_div r, Nat.div_eq_of_lt b']; rfl
    obtain rfl : i = i' := by rw [← e1, e, e2]
    rw [← path_parse a, ← path_parse a']
theorem fits_left (hf : Fits next New O h) {p a} (m : (.inl p, a) ∈ h) : a = .inl (O p) := by
  induction h with
  | nil => cases m
  | cons e h ih =>
    obtain ⟨q | q, b | b⟩ := e
    · rcases List.mem_cons.1 m with k | m
      · cases k; exact congrArg _ hf.1.symm
      · exact ih hf.2 m
    · exact hf.elim
    · exact hf.elim
    · exact ih hf.2.2.2 ((List.mem_cons.1 m).resolve_left nofun)
theorem fits_pair (hf : Fits next New O h) {p a} (m : (.inr p, a) ∈ h) : ∃ b, a = .inr b ∧ pairOf p b ∈ (replay next h).pairs := by
  induction h with
  | nil => cases m
  | cons e h ih =>
    obtain ⟨q | q, b | b⟩ := e
    · exact ih hf.2 ((List.mem_cons.1 m).resolve_left nofun)
    · exact hf.elim
    · exact hf.elim
    · rcases List.mem_cons.1 m with k | m
      · cases k
        refine ⟨b, rfl, ?_⟩
        cases e : (replay next h).known p with
        | none => exact add_new b e
        | some c => exact add_pairs _ _ _ _ (hf.1 c e ▸ known_mem e)
      · obtain ⟨c, k1, k2⟩ := ih hf.2.2.2 m
        exact ⟨c, k1, add_pairs _ _ _ _ k2⟩
end MlDsa.Sponge
