import Refine.GlazeSamples.Proof.Tie.Ties
/-! # The readings of the tie can be met -/
noncomputable section
namespace Refine.GlazeSamples.Tie
open Aeneas Aeneas.Std Rust glaze_lasting_samples
open GlazeLasting GlazeLasting.Setup

def filled {α} (n : ℕ) (h : n ≤ 2 ^ 20) (x : α) : alloc.vec.Vec α := .from (.replicate n x) (by rw [List.length_replicate]; have := usize_big; omega)
theorem filled_val {α} (n h) (x : α) : (filled n h x).val = .replicate n x := alloc.vec.Vec.from_val ..
theorem holds_filled {α β} {R : α → β → Prop} {x y} (n h) (r : R x y) : Tags.Holds R (filled n h x).val n fun _ => y := by
  rw [filled_val]; exact ⟨List.length_replicate, fun i _ => by rw [List.getElem_replicate]; exact r⟩
theorem rel_filled {α β} {R : α → β → Prop} {x y} (n h) (r : R x y) : List.Forall₂ R (filled n h x).val (.replicate n y) := by
  rw [filled_val]; clear h; induction n with
  | zero => exact .nil
  | succ n ih => exact .cons r ih
theorem at_replicate {α} [Inhabited α] {n i} (x : α) (h : i < n) : (List.replicate n x)[i]! = x := by
  rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact h), List.getElem_replicate]
theorem first_met [Arith.Laws] (a b c d : ℕ) (ha : a = 4 * 9984) (hb : b = 32 * 9984) (hc : c = 8207) (hd : d = 12 * 8192) : ∃ f x, FirstIs f x := by
  refine ⟨⟨filled b (by omega) 0#i32, filled 2 (by omega) (filled c (by omega) glaze_lasting.zq.Zq.ONE), filled d (by omega) 1#u32⟩,
    ⟨.replicate a 0, .replicate 2 (.replicate c 1), .replicate d 1⟩, ⟨?_, fun y hy => ?_, ?_, fun l hl p hp i hi => ?_⟩, ⟨?_, fun l hl => ⟨?_, fun v hv => ?_⟩⟩, ?_, ?_, fun w hw => ?_⟩
  · rw [List.length_replicate, ha]
  · rw [List.eq_of_mem_replicate hy, Q2, Q_eq]; norm_num [Moulin.P]
  · rw [filled_val, List.length_replicate, hb]
  · rw [filled_val, at_replicate _ (by have : (8 * l + p) * 9984 ≤ 31 * 9984 := Nat.mul_le_mul_right _ (by omega); omega), at_replicate _ (by omega)]; simp
  · rw [filled_val, List.length_replicate]
  · simp only [filled_val, List.getElem_replicate, List.length_replicate, hc]
  · simp only [filled_val, List.getElem_replicate, List.length_replicate] at hl hv ⊢
    rw [at_replicate _ hl, at_replicate _ hv]; exact isZ_one
  · rw [filled_val, nats, List.map_replicate]; rfl
  · rw [List.length_replicate, hd]
  · rw [List.eq_of_mem_replicate hw]; norm_num

/-- On the laws of residues, each request that fits has a shape and weights of toss B, some value holds weights of toss A, and some value holds tags of a pair. -/
theorem met [Arith.Laws] : (∀ a : Ask, a.Fits → (∃ s, Sized s a) ∧ ∃ s x, SecondIs a s x) ∧ (∃ f x, FirstIs f x) ∧ ∃ s t m g, SideIs s t m g := by
  have one := isZ_one
  refine ⟨fun a fit => ?_, first_met _ _ _ _ rfl rfl rfl rfl, ?_⟩
  · obtain ⟨t2, tn, n4, n32⟩ := fit
    have big := usize_big
    refine ⟨⟨⟨params.Form.SAMPLES, .ofNat a.T (by scalar_tac), .ofNat a.N (by scalar_tac)⟩, rfl, by simp, by simp, t2, tn, n4, n32⟩, ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, n = 8192 := ⟨_, rfl⟩
    exact ⟨⟨filled 12 (by omega) glaze_lasting.zq.Zq.ONE, filled n (by omega) glaze_lasting.zq.Zq.ONE, filled n (by omega) glaze_lasting.zq.Zq.ONE, filled a.N (by omega) (Array.make 2#usize [glaze_lasting.zq.Zq.ONE, glaze_lasting.zq.Zq.ONE]),
        filled 12 (by omega) moulin_core.field.F3.ZERO⟩, ⟨.replicate 12 1, .replicate n 1, .replicate n 1, .replicate a.N (1, 1), .replicate 12 0⟩,
      ⟨rel_filled _ (by omega) one, List.length_replicate⟩, ⟨rel_filled _ (by omega) one, List.length_replicate.trans hn⟩, ⟨rel_filled _ (by omega) one, List.length_replicate.trans hn⟩,
      ⟨rel_filled _ (by omega) (by rw [Array.make_val]; exact .cons one (.cons one .nil)), List.length_replicate⟩, rel_filled _ (by omega) MoulinUnaided.f3_zero, List.length_replicate⟩
  · obtain ⟨a, ha⟩ : ∃ n, n = 40 * 9984 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ n, n = 20 * 9984 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ n, n = 20 * 8207 := ⟨_, rfl⟩
    refine ⟨⟨filled a (by omega) 1#i32, filled 160 (by omega) moulin_mpc.ring.int192.I192.ZERO, filled b (by omega) 1#i32, ⟨8207#usize, filled c (by omega) glaze_lasting.zq.Zq.ONE⟩⟩,
      fun _ => 1, fun _ => 0, fun _ => 1, ⟨by rw [← ha]; exact holds_filled a (by omega) (by simp), fun _ _ => by norm_num⟩,
      ⟨holds_filled 160 (by omega) MoulinUnaided.Ring.big_zero, fun _ _ => by rw [Q2, Q_eq]; norm_num [Moulin.P]⟩, ?_, by simp, by rw [← hc]; exact holds_filled c (by omega) one⟩
    rw [filled_val, List.length_replicate, hb]
theorem below_filled {n : ℕ} (h) : Below Moulin.P (filled n h (0#u64 : U64)).val (0 : Fin n → ZMod Moulin.P) := by
  rw [Below, filled_val, nats, List.map_replicate]; simp [List.ofFn_const]
/-- For some request in range, some value holds the keys of a party toward all parties, and some value holds a MAC row of 8,204 masks. -/
theorem seated : ∃ a : Ask, a.Fits ∧ (∃ p π, Seats p π a) ∧ ∃ R first, ∃ S : MoulinUnaided.RowsOf 1 8204, MoulinUnaided.Stores R first S := by
  refine ⟨⟨[], 2, 4⟩, by simp [Ask.Fits],
    ⟨⟨.from [0#usize, 1#usize, 2#usize, 3#usize] (by have := usize_big; simp; omega), 1#usize, ⟨filled 4 (by norm_num) (Array.repeat 32#usize 5#u8)⟩⟩, _, ⟨rfl, ?_⟩, ?_⟩,
    ⟨8204#usize, 0#u64, filled (1 * 8204) (by norm_num) 0#u64, filled 1 (by norm_num) moulin_core.field.F3.ZERO, filled (1 * 8204) (by norm_num) 0#u64,
      filled (1 * 8204) (by norm_num) moulin_core.field.F3.ZERO⟩, false, ⟨0, 0, 0, 0⟩, rfl, rfl, below_filled (by norm_num), ?_, below_filled (by norm_num), ?_⟩
  · simp [nats, Glaze.strs, filled_val]
  · simp [nats, List.range_succ]
  · dsimp only; show List.Forall₂ _ _ (List.ofFn fun _ : Fin 1 => (0 : Moulin.F)); rw [List.ofFn_const]; exact rel_filled _ (by norm_num) MoulinUnaided.f3_zero
  · dsimp only; show List.Forall₂ _ _ (List.ofFn fun _ : Fin (1 * 8204) => (0 : Moulin.F)); rw [List.ofFn_const]; exact rel_filled _ (by norm_num) MoulinUnaided.f3_zero
end Refine.GlazeSamples.Tie
