import Refine.GlazeKeygen.Proof.Sets.Words
/-! # The groups of a party, as words over the others -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)


theorem Sx.parts_take {α : Type} (l : List α) (f : ℕ → ℕ) (h0 : f 0 = 0) (hf : ∀ w, f w ≤ f (w + 1)) (t : ℕ) :
    ((range t).flatMap fun w => (l.drop (f w)).take (f (w + 1) - f w)) = l.take (f t) := by
  induction t with
  | zero => simp [h0]
  | succ t ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, ← List.take_add, Nat.add_sub_cancel' (hf t)]
theorem cut_flat (k : Held) {parts : ℕ} (h : 1 ≤ parts) (a : ℕ) : ((range parts).flatMap fun w => k.cut parts w a) = k.level a := by
  have := Sx.parts_take (k.level a) (fun w => (k.level a).length * w / parts) (by simp)
    (fun w => Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) parts
  rwa [Nat.mul_div_cancel _ h, List.take_length] at this
/-- The parts of all workers are the levels, in another order. -/
theorem cover (k : Held) {parts : ℕ} (h : 1 ≤ parts) : ((range parts).flatMap fun w => k.upTo parts w k.c.m).Perm k.levels := by
  unfold Held.levels
  generalize k.c.m = m
  induction m with
  | zero => simp [Held.upTo]
  | succ m ih =>
    simp only [Held.upTo, List.range_succ, List.flatMap_append, List.flatMap_singleton] at ih ⊢
    exact (List.flatMap_append_perm ..).symm.trans (ih.append (by rw [cut_flat k h]))
theorem Sx.holder_bits {c : Class} (hN : c.N ≤ 25) {H : ℕ} (h : H ∈ c.ordered) : H < 2 ^ c.N ∧ pop H = c.m ∧
    (range 32).filter H.testBit = (range c.N).filter H.testBit := by
  obtain ⟨a, b⟩ := (mem_lex_range (by omega)).1 h
  refine ⟨a, b, ?_⟩
  rw [show 32 = c.N + (32 - c.N) by omega, List.range_add, List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
  intro u hu x
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
  have := Sx.bit_lt a x; omega
theorem dealer_mem {c : Class} (hN : c.N ≤ 25) (hm : 1 ≤ c.m) {H : ℕ} (h : H ∈ c.ordered) : c.dealer H < c.N ∧ H.testBit (c.dealer H) := by
  obtain ⟨-, b, e⟩ := Sx.holder_bits hN h
  rw [pop, e] at b
  rw [Class.dealer, getElem!_pos _ _ (by rw [b]; exact Nat.mod_lt _ hm)]
  have := List.mem_filter.1 (List.getElem_mem (l := (range c.N).filter H.testBit) (n := c.ordered.idxOf H % c.m) (by rw [b]; exact Nat.mod_lt _ hm))
  exact ⟨List.mem_range.1 this.1, this.2⟩
theorem Sx.filter_ne (i d : ℕ) : (range (i + 1 + d)).filter (· ≠ i) = (range (i + d)).map (other i) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.range_succ, List.filter_append, List.filter_eq_self.2 fun a ha => by have := List.mem_range.1 ha; simp; omega,
      Nat.add_zero, List.map_congr_left (f := other i) (g := id) fun a ha => if_pos (List.mem_range.1 ha)]
    simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, ih, ← Nat.add_assoc, List.range_succ, List.map_append]
    congr 1
    rw [List.filter_cons_of_pos (by simp; omega), List.map_singleton, other, if_neg (by omega)]
    simp; omega
theorem Sx.mem_levels {k : Held} (hN : k.c.N ≤ 25) {w : ℕ} : w ∈ k.levels ↔ w < 2 ^ (k.c.N - 1) ∧ pop w < k.c.m := by
  simp only [Held.levels, Held.level, List.mem_flatMap, List.mem_range, mem_lex_range (show k.c.N - 1 ≤ 32 by omega)]
  exact ⟨fun ⟨a, h, x, e⟩ => ⟨x, e ▸ h⟩, fun ⟨x, h⟩ => ⟨_, h, x, rfl⟩⟩
theorem Sx.levels_nodup {k : Held} (hN : k.c.N ≤ 25) : k.levels.Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => Pingo.lex_nodup .., List.nodup_range.imp fun {a b} h w x y => h ?_⟩
  rw [← ((mem_lex_range (by omega)).1 x).2, ← ((mem_lex_range (by omega)).1 y).2]
theorem Sx.testBit_idle (k : Held) (S : Finset ℕ) (p : ℕ) : (k.idle S).testBit p ↔ p < k.c.N - 1 ∧ other k.i p ∉ S := by
  rw [show k.idle S = word _ from rfl, testBit_word]; simp
section
variable {k : Held} (hN : k.c.N ≤ 25) (hi : k.i < k.c.N)
include hi
theorem Sx.others_eq' : k.others = (range (k.c.N - 1)).map (other k.i) := by
  obtain ⟨d, e⟩ : ∃ d, k.c.N = k.i + 1 + d := ⟨k.c.N - (k.i + 1), by omega⟩
  rw [Held.others, e, Sx.filter_ne, show k.i + 1 + d - 1 = k.i + d by omega]
theorem Sx.lex_others (a : ℕ) : lex k.others a = (k.level a).map (Sx.moved (other k.i)) := by
  rw [Sx.others_eq' hi, Sx.lex_map (Sx.other_inj _) List.nodup_range, Held.level]
theorem Sx.mem_grp {w u : ℕ} (hw : w < 2 ^ (k.c.N - 1)) : u ∈ k.grp w ↔ u = k.i ∨ ∃ p, other k.i p = u ∧ w.testBit p := by
  rw [Held.grp, mem_members, testBit_up]
  refine ⟨fun x => x.2, fun x => ⟨?_, x⟩⟩
  rcases x with rfl | ⟨p, rfl, b⟩
  exacts [hi, (Sx.other_lt hi).2 (Sx.bit_lt hw b)]
theorem Sx.other_grp {w : ℕ} (hw : w < 2 ^ (k.c.N - 1)) (p : ℕ) : other k.i p ∈ k.grp w ↔ w.testBit p := by
  rw [Sx.mem_grp hi hw]
  exact ⟨fun | .inl e => (Sx.other_ne _ _ e).elim | .inr ⟨_, e, b⟩ => Sx.other_inj _ e ▸ b, fun b => .inr ⟨p, rfl, b⟩⟩
/-- A set with the party is the party and the others at some places. -/
theorem Sx.card_places {G : Finset ℕ} (hG : G ⊆ Finset.range k.c.N) (h : k.i ∈ G) :
    G.card = ((Finset.range (k.c.N - 1)).filter (other k.i · ∈ G)).card + 1 := by
  rw [← Finset.card_image_of_injective (Finset.filter _ _) (Sx.other_inj k.i), ← Finset.card_insert_of_notMem (a := k.i) (by simp [Sx.other_ne])]
  congr 1; ext u
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro x
    by_cases e : u = k.i
    · exact .inl e
    · obtain ⟨p, rfl⟩ := Sx.other_onto e
      exact .inr ⟨p, ⟨(Sx.other_lt hi).1 (Finset.mem_range.1 (hG x)), x⟩, rfl⟩
  · rintro (rfl | ⟨p, x, rfl⟩)
    exacts [h, x.2]
theorem Sx.set_ext {G S : Finset ℕ} (hG : G ⊆ Finset.range k.c.N) (hS : S ⊆ Finset.range k.c.N) (g : k.i ∈ G) (s : k.i ∈ S)
    (h : ∀ p < k.c.N - 1, other k.i p ∈ G ↔ other k.i p ∈ S) : G = S := by
  ext u
  by_cases e : u = k.i
  · simp [e, g, s]
  · obtain ⟨p, rfl⟩ := Sx.other_onto e
    exact ⟨fun x => (h p ((Sx.other_lt hi).1 (Finset.mem_range.1 (hG x)))).1 x, fun x => (h p ((Sx.other_lt hi).1 (Finset.mem_range.1 (hS x)))).2 x⟩
include hN
theorem others_eq : k.others = (range (k.c.N - 1)).map (other k.i) := Sx.others_eq' hi
theorem held_eq (hm : 1 ≤ k.c.m) : k.held = (k.level (k.c.m - 1)).map (up k.i) := by
  have := Sx.lex_with (List.nodup_range (n := k.c.N)) (List.mem_range.2 hi) (k.c.m - 1)
  rw [Nat.sub_add_cancel hm] at this
  rw [Held.held, Class.ordered, this, ← Held.others, Sx.lex_others hi, List.map_map]
  exact List.map_congr_left fun w _ => (Sx.up_eq ..).symm
theorem held_nodup : k.held.Nodup := (Pingo.lex_nodup ..).filter _
theorem grp_facts {w : ℕ} (hw : w < 2 ^ (k.c.N - 1)) : word (k.grp w) = up k.i w ∧ (k.grp w).card = pop w + 1 ∧ k.i ∈ k.grp w ∧
    ∀ p < k.c.N - 1, (other k.i p ∈ k.grp w ↔ w.testBit p) := by
  have own : k.i ∈ k.grp w := (Sx.mem_grp hi hw).2 (.inl rfl)
  refine ⟨Sx.bits_ext fun u => by rw [testBit_word, Sx.mem_grp hi hw, testBit_up], ?_, own, fun p _ => Sx.other_grp hi hw p⟩
  rw [Sx.card_places hi (G := k.grp w) (Sx.members_sub ..) own, Sx.pop_members (by omega) hw]
  congr 2; ext p
  rw [Finset.mem_filter, Finset.mem_range, mem_members]
  exact and_congr_right fun _ => Sx.other_grp hi hw p
theorem grp_pair {p : ℕ} (hp : p < k.c.N - 1) : k.grp (2 ^ p) = {k.i, other k.i p} ∧ k.grp 0 = {k.i} := by
  constructor <;> ext u
  · rw [Sx.mem_grp hi (Nat.pow_lt_pow_right (by norm_num) hp)]; simp [Nat.testBit_two_pow, eq_comm]
  · rw [Sx.mem_grp hi (by positivity)]; simp
theorem Sx.grp_onto {G : Finset ℕ} (hG : G ⊆ Finset.range k.c.N) (h : k.i ∈ G) : ∃ w < 2 ^ (k.c.N - 1), k.grp w = G := by
  have lt := (members_word (Finset.filter_subset (other k.i · ∈ G) (Finset.range (k.c.N - 1)))).2
  refine ⟨_, lt, Sx.set_ext hi (Sx.members_sub ..) hG (grp_facts hN hi lt).2.2.1 h fun p hp => ?_⟩
  rw [Sx.other_grp hi lt, testBit_word]; simp [hp]
theorem Sx.grp_groups {G : Finset ℕ} : G ∈ k.groups ↔ ∃ w ∈ k.levels, k.grp w = G := by
  simp only [Held.groups, Finset.mem_filter, Finset.mem_powerset, Sx.mem_levels hN]
  constructor
  · rintro ⟨a, b, c⟩
    obtain ⟨w, hw, rfl⟩ := Sx.grp_onto hN hi a b
    exact ⟨w, ⟨hw, by have := (grp_facts hN hi hw).2.1; omega⟩, rfl⟩
  · rintro ⟨w, ⟨hw, c⟩, rfl⟩
    have := grp_facts hN hi hw
    exact ⟨Sx.members_sub .., this.2.2.1, by omega⟩
/-- A sum over the words of all levels is one over the groups of the party. -/
theorem sum_levels {M : Type} [AddCommMonoid M] (F : Finset ℕ → M) : (k.levels.map fun w => F (k.grp w)).sum = ∑ G ∈ k.groups, F G := by
  rw [← List.sum_toFinset _ (Sx.levels_nodup hN)]
  refine Finset.sum_bij (fun w _ => k.grp w) (fun w hw => (Sx.grp_groups hN hi).2 ⟨w, List.mem_toFinset.1 hw, rfl⟩) (fun a ha b hb e => ?_)
    (fun G hG => ?_) fun _ _ => rfl
  · have x := ((Sx.mem_levels hN).1 (List.mem_toFinset.1 ha)).1
    have y := ((Sx.mem_levels hN).1 (List.mem_toFinset.1 hb)).1
    exact Sx.bits_ext fun p => by rw [← Sx.other_grp hi x, ← Sx.other_grp hi y, show k.grp a = k.grp b from e]
  · obtain ⟨w, hw, e⟩ := (Sx.grp_groups hN hi).1 hG
    exact ⟨w, List.mem_toFinset.2 hw, e⟩
theorem fine_iff : k.Fine k.levels ↔ k.Good :=
  ⟨fun h G hG => by obtain ⟨w, hw, rfl⟩ := (Sx.grp_groups hN hi).1 hG; exact h w hw, fun h w hw => h _ ((Sx.grp_groups hN hi).2 ⟨w, hw, rfl⟩)⟩
theorem idle_facts {S : Finset ℕ} (hS : S ⊆ Finset.range k.c.N) (h : k.i ∈ S) : k.idle S < 2 ^ (k.c.N - 1) ∧ pop (k.idle S) = k.c.N - S.card ∧
    ∀ w < 2 ^ (k.c.N - 1), (k.grp w ∩ S).card + pop (w &&& k.idle S) = pop w + 1 := by
  have lt : k.idle S < 2 ^ (k.c.N - 1) := Sx.lt_of_bits fun p b => ((Sx.testBit_idle ..).1 b).1
  refine ⟨lt, ?_, fun w hw => ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := Finset.range (k.c.N - 1)) (other k.i · ∈ S)
    rw [show k.idle S = word _ from rfl, pop_word ((Finset.filter_subset ..).trans (Finset.range_mono (by omega))), Sx.card_places hi hS h]
    rw [Finset.card_range] at this; omega
  · have := Finset.card_filter_add_card_filter_not (s := Run.members (k.c.N - 1) w) (other k.i · ∈ S)
    rw [Sx.card_places hi (Finset.inter_subset_right.trans hS) (Finset.mem_inter.2 ⟨(grp_facts hN hi hw).2.2.1, h⟩),
      Sx.pop_members (n := k.c.N - 1) (by omega) (Nat.and_le_left.trans_lt hw), Sx.pop_members (by omega) hw, ← this,
      show (Finset.range (k.c.N - 1)).filter (other k.i · ∈ k.grp w ∩ S) = (Run.members (k.c.N - 1) w).filter (other k.i · ∈ S) by
        ext p; simp [mem_members, Sx.other_grp hi hw, and_assoc],
      show Run.members (k.c.N - 1) (w &&& k.idle S) = (Run.members (k.c.N - 1) w).filter (¬ other k.i · ∈ S) by
        ext p; simp only [mem_members, Nat.testBit_and, Bool.and_eq_true, Sx.testBit_idle, Finset.mem_filter]; tauto]
    omega
theorem Sx.mem_busy {size h : ℕ} (hh : h < (k.level (k.c.N - size)).length) (u : ℕ) :
    u ∈ k.busy size h ↔ u < k.c.N ∧ ¬ ∃ p, other k.i p = u ∧ (k.level (k.c.N - size))[h]!.testBit p := by
  rw [Held.busy, Finset.mem_filter, Finset.mem_range, Sx.lex_others hi, getElem!_pos _ h (by simpa using hh), List.getElem_map, Sx.testBit_moved,
    getElem!_pos _ h hh]
theorem busy_facts {size h : ℕ} (hs : 1 ≤ size ∧ size ≤ k.c.N) (hh : h < (k.level (k.c.N - size)).length) : k.busy size h ⊆ Finset.range k.c.N ∧
    k.i ∈ k.busy size h ∧ (k.busy size h).card = size ∧ k.idle (k.busy size h) = (k.level (k.c.N - size))[h]! ∧
    (lex k.others (k.c.N - size)).length = (k.level (k.c.N - size)).length := by
  have sub : k.busy size h ⊆ Finset.range k.c.N := Finset.filter_subset ..
  have own : k.i ∈ k.busy size h := (Sx.mem_busy hN hi hh _).2 ⟨hi, fun ⟨_, e, _⟩ => Sx.other_ne _ _ e⟩
  obtain ⟨lt, e⟩ : (k.level (k.c.N - size))[h]! < 2 ^ (k.c.N - 1) ∧ pop (k.level (k.c.N - size))[h]! = k.c.N - size :=
    (mem_lex_range (by omega)).1 (by rw [getElem!_pos _ h hh]; exact List.getElem_mem _)
  have idle : k.idle (k.busy size h) = (k.level (k.c.N - size))[h]! := Sx.bits_ext fun p => by
    rw [Sx.testBit_idle, Sx.mem_busy hN hi hh, Sx.other_lt hi]
    refine ⟨fun ⟨a, b⟩ => ?_, fun b => ⟨Sx.bit_lt lt b, fun x => x.2 ⟨p, rfl, b⟩⟩⟩
    by_contra c
    exact b ⟨a, fun ⟨_, x, y⟩ => c (Sx.other_inj _ x ▸ y)⟩
  refine ⟨sub, own, ?_, idle, by rw [Sx.lex_others hi, List.length_map]⟩
  have := (idle_facts hN hi sub own).2.1
  have le := Finset.card_le_card sub
  rw [idle, e] at this
  rw [Finset.card_range] at le; omega
theorem busy_onto {S : Finset ℕ} (hS : S ⊆ Finset.range k.c.N) (h : k.i ∈ S) : ∃ x < (k.level (k.c.N - S.card)).length, k.busy S.card x = S := by
  obtain ⟨a, b, -⟩ := idle_facts hN hi hS h
  obtain ⟨x, hx, e⟩ := List.getElem_of_mem (l := k.level (k.c.N - S.card)) ((mem_lex_range (by omega)).2 ⟨a, b⟩)
  refine ⟨x, hx, Sx.set_ext hi (Finset.filter_subset ..) hS ((Sx.mem_busy hN hi hx _).2 ⟨hi, fun ⟨_, e, _⟩ => Sx.other_ne _ _ e⟩) h fun p hp => ?_⟩
  rw [Sx.mem_busy hN hi hx, getElem!_pos _ x hx, e, Sx.other_lt hi]
  refine ⟨fun y => ?_, fun y => ⟨hp, fun ⟨r, u, v⟩ => ((Sx.testBit_idle ..).1 v).2 (u ▸ y)⟩⟩
  by_contra c
  exact y.2 ⟨p, rfl, (Sx.testBit_idle ..).2 ⟨hp, c⟩⟩
end

end Refine.GlazeKeygen
