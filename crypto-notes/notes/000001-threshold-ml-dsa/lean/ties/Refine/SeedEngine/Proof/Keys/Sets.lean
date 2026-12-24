import Refine.SeedEngine.Proof.Keys.Members
import Refine.SeedEngine.Proof.Keys.Gosper
/-! # The sets of one size, by Gosper's step -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Gosper

theorem members_ones {U : ℕ} (h : U < 2 ^ 32) : (members U).card = ones U := ones_card 32 U h

theorem sets_loop_spec (n : Usize) (f : ℕ) (w : U32) (hn : n.val ≤ 31) (h1 : 1 ≤ f) (out : alloc.vec.Vec U32) (u : U64)
    (h : ones u.val = f ∧ out.val.length ≤ u.val ∧ (nats out.val).Pairwise (· < ·) ∧
      ∀ U, U ∈ nats out.val ↔ U < u.val ∧ U < 2 ^ n.val ∧ ones U = f ∧ U &&& w.val = 0) :
    keys.sets_loop n w out u ⦃ r => nats r.val = sets n.val f w.val ⦄ := by
  have p : 2 ^ n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn
  unfold keys.sets_loop
  refine loop.spec_decr_nat (fun x => 2 ^ n.val - x.2.val) (fun x => ones x.2.val = f ∧ x.1.val.length ≤ x.2.val ∧
    (nats x.1.val).Pairwise (· < ·) ∧ ∀ U, U ∈ nats x.1.val ↔ U < x.2.val ∧ U < 2 ^ n.val ∧ ones U = f ∧ U &&& w.val = 0) _ _ _ ?_ h
  rintro ⟨out, u⟩ ⟨h2, h3, h4, h5⟩
  dsimp only at h2 h3 h4 h5
  simp only [keys.sets_loop.body]
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  split
  · have hu : u.val < 2 ^ n.val := by
      have : i.val = 0 := by scalar_tac
      rw [this, eq_comm, Nat.div_eq_zero_iff] at hi
      exact hi.resolve_left (by positivity)
    have u0 : 0 < u.val := by
      by_contra c
      rw [show u.val = 0 by omega, ones_zero] at h2
      omega
    have cast : (UScalar.cast .U32 u).val = u.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2.val = u.val &&& w.val := by rw [hi2, UScalar.val_and, hi1, cast]
    refine spec_bind (Pₘ := fun o : alloc.vec.Vec U32 => nats o.val = nats out.val ++ (if u.val &&& w.val = 0 then [u.val] else [])) ?_ fun o ho => ?_
    · split
      · have z : u.val &&& w.val = 0 := by rw [← e2]; scalar_tac
        have := @usize_big
        step as ⟨i3, hi3⟩
        step as ⟨o, ho⟩
        rw [ho, if_pos z, hi3, nats_append]
        simp only [nats, List.map_cons, List.map_nil, cast]
      · have z : ¬ u.val &&& w.val = 0 := by rw [← e2]; scalar_tac
        simp [z]
    · step as ⟨i3, hi3⟩
      step as ⟨low, hlow⟩
      have el : low.val = u.val &&& (2 ^ 64 - u.val) % 2 ^ 64 := by rw [hlow, UScalar.val_and, hi3]
      have ll : low.val ≤ u.val := el ▸ Nat.and_le_left
      step as ⟨next, hnext⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨z, hz⟩
      have g := fun x => gosper u.val low.val z.val x u0 (by omega) el hz
      have := (g _ rfl).1
      step as ⟨i7, hi7⟩
      step as ⟨x, hx⟩
      obtain ⟨-, g1, g2, g3⟩ := g x.val (by rw [hx, UScalar.val_or, hi7, hi5, hi4, UScalar.val_xor, hnext])
      have lo : o.val.length ≤ out.val.length + 1 := by
        have := congrArg List.length ho
        rw [List.length_append, nats_length, nats_length] at this
        split at this <;> simp at this <;> omega
      refine ⟨g2.trans h2, by omega, ?_, fun U => ?_, by omega⟩
      · rw [ho, List.pairwise_append]
        refine ⟨h4, by split <;> simp, fun a ha b hb => ?_⟩
        have := ((h5 a).1 ha).1
        split at hb <;> simp at hb
        omega
      · rw [ho, List.mem_append, h5]
        have := g3 U
        by_cases c : U = u.val
        · subst c
          split <;> simp [*]
        · split <;> simp [c] <;> omega
  · have hu : 2 ^ n.val ≤ u.val := by
      by_contra c
      rw [Nat.div_eq_of_lt (by omega)] at hi
      scalar_tac
    simp only [spec_ok]
    refine h4.eq_of_mem_iff (sets_sorted ..) fun U => ?_
    rw [h5, mem_sets]
    by_cases c : U < 2 ^ n.val
    · rw [members_ones (by omega)]; omega
    · omega

@[step] theorem sets_spec (_ : Words64) (n f : Usize) (without : U32) (h1 : 1 ≤ f.val) (hf : f.val ≤ 31) (hn : n.val ≤ 31) :
    keys.sets n f without ⦃ r => nats r.val = sets n.val f.val without.val ⦄ := by
  unfold keys.sets
  have p : 2 ^ f.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hf
  have p0 : 0 < 2 ^ f.val := by positivity
  step as ⟨i, hi⟩
  have ei : i.val = 2 ^ f.val := by
    rw [hi, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
  step as ⟨u, hu⟩
  refine sets_loop_spec n f.val without hn h1 _ u ⟨by rw [hu, ei, ones_full], by simp, by simp [nats], fun U => ?_⟩
  have := (ones_le f.val U).2
  refine ⟨fun h => by simp [nats] at h, fun h => ?_⟩
  omega

end Refine.SeedEngine.Proof
