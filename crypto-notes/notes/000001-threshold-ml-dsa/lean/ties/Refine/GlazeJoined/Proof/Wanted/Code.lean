import Refine.GlazeJoined.Proof.Wanted.Lists
import Refine.GlazeProof.Proof.Merkle
/-! # Levels of places below 2^14 -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (lone ups Sib lone_cons ups_cons ups_le needed nats_drop even_spec mem_nats)
open glaze_proof

/-- A short list of small places. -/
def Few (p : List Usize) : Prop := p.length ≤ 64 ∧ ∀ x ∈ p, x.val < 2 ^ 14
theorem siblings_few (p : Slice Usize) (hp : Few p.val) (i : Usize) (hi : i.val < p.val.length) :
    hash.siblings p i ⦃ b => (b = true ↔ Sib p.val[i.val].val ((nats p.val).drop (i.val + 1))) ∧ (b = true → i.val + 1 < p.val.length) ⦄ := by
  unfold hash.siblings Sib
  have := @usize_big
  have := hp.1
  have := hp.2 _ (List.getElem_mem hi)
  step as ⟨a, ha⟩
  step with even_spec a as ⟨b, hb⟩
  rw [← ha]
  split
  swap; · rename_i c; exact (spec_ok _).2 ⟨⟨nofun, fun x => (c (hb.2 x.1)).elim⟩, nofun⟩
  rename_i c
  step as ⟨j, hj⟩
  split
  · rename_i k
    have k : i.val + 1 < p.val.length := by scalar_tac
    step as ⟨j', hj'⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨?_, fun _ => k⟩
    rw [nats_drop _ k, List.head?_cons, Option.some.injEq, decide_eq_true_iff, UScalar.eq_equiv, hz, hy, hx, ha]
    simp only [hj']
    exact ⟨fun e => ⟨ha ▸ hb.1 c, e⟩, fun e => e.2⟩
  · rename_i k
    refine (spec_ok _).2 ⟨⟨nofun, fun x => ?_⟩, nofun⟩
    rw [List.drop_of_length_le (by simp; scalar_tac)] at x
    cases x.2
theorem Few.up {p r : List Usize} (hp : Few p) (e : nats r = ups (nats p)) : Few r := by
  obtain ⟨h1, -, h2⟩ := ups_le (nats p)
  rw [← e] at h1 h2
  refine ⟨by have := hp.1; simp at h1; omega, fun x m => ?_⟩
  obtain ⟨y, m', e'⟩ := h2 _ (mem_nats.1 m)
  obtain ⟨w, m'', rfl⟩ := List.mem_map.1 m'
  have := hp.2 w m''; omega
theorem parents_few (p : Slice Usize) (hp : Few p.val) : hash.parents p ⦃ r => nats r.val = ups (nats p.val) ⦄ := by
  unfold hash.parents hash.parents_loop
  have := @usize_big
  have := hp.1
  apply loop.spec_decr_nat (fun x => p.val.length - x.2.val)
    (fun x => x.2.val ≤ p.val.length ∧ x.1.val.length ≤ x.2.val ∧ nats x.1.val ++ ups ((nats p.val).drop x.2.val) = ups (nats p.val))
  · rintro ⟨v, i⟩ ⟨h1, h2, h3⟩
    dsimp only at *
    unfold hash.parents_loop.body
    dsimp only
    split
    · rename_i c
      have c : i.val < p.val.length := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      · cases System.Platform.numBits_eq <;> simp [*]
      step as ⟨v1, hv⟩
      step with siblings_few p hp i c as ⟨b, hb, hb'⟩
      rw [nats_drop _ c, ups_cons, List.tail_drop] at h3
      have e : nats v1.val = nats v.val ++ [p.val[i.val].val / 2] := by
        rw [hv, nats_append, ← ha, ← pow_one 2, ← Nat.shiftRight_eq_div_pow, ← hu]; rfl
      have l : v1.val.length = v.val.length + 1 := by simp [hv]
      split
      · rename_i k
        have := hb' k
        simp only [bind_tc_ok]
        step as ⟨j, hj⟩
        rw [if_pos (hb.1 k)] at h3
        exact ⟨by omega, by omega, by rw [e, hj, ← h3]; simp, by omega⟩
      · rename_i k
        simp only [bind_tc_ok]
        step as ⟨j, hj⟩
        rw [if_neg (fun x => k (hb.2 x))] at h3
        exact ⟨by omega, by omega, by rw [e, hj, ← h3]; simp, by omega⟩
    · rename_i c
      rw [List.drop_of_length_le (by simp; scalar_tac)] at h3
      simpa [ups] using h3
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
theorem alone_few (p : Slice Usize) (hp : Few p.val) : hash.alone p ⦃ r => r.val = lone (nats p.val) ⦄ := by
  unfold hash.alone hash.alone_loop
  have := @usize_big
  have := hp.1
  apply loop.spec_decr_nat (fun x => p.val.length - x.2.val)
    (fun x => x.2.val ≤ p.val.length ∧ x.1.val ≤ x.2.val ∧ x.1.val + lone ((nats p.val).drop x.2.val) = lone (nats p.val))
  · rintro ⟨v, i⟩ ⟨h1, h2, h3⟩
    dsimp only at *
    unfold hash.alone_loop.body
    dsimp only
    split
    · rename_i c
      have c : i.val < p.val.length := by scalar_tac
      step with siblings_few p hp i c as ⟨b, hb, hb'⟩
      rw [nats_drop _ c, lone_cons, List.tail_drop] at h3
      split
      · rename_i k
        have := hb' k
        step as ⟨j, hj⟩
        rw [if_pos (hb.1 k)] at h3
        exact ⟨by omega, by omega, by rw [hj, ← h3], by omega⟩
      · rename_i k
        step as ⟨u, hu⟩
        step as ⟨j, hj⟩
        rw [if_neg (fun x => k (hb.2 x))] at h3
        exact ⟨by omega, by omega, by rw [hj, hu, ← h3]; omega, by omega⟩
    · rename_i c
      rw [List.drop_of_length_le (by simp; scalar_tac)] at h3
      simpa [lone] using h3
  · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩
theorem add_missing_spec (p : Slice Usize) (hp : Few p.val) (k : Usize) (out : alloc.vec.Vec (Usize × Usize)) (ho : out.val.length ≤ 2 ^ 20) :
    hash.add_missing p k out ⦃ r => pairsOf r.val = pairsOf out.val ++ (missing (nats p.val)).map (k.val, ·) ∧ r.val.length ≤ out.val.length + 64 ⦄ := by
  unfold hash.add_missing hash.add_missing_loop
  have := @usize_big
  have := hp.1
  apply loop.spec_decr_nat (fun x => p.val.length - x.2.val)
    (fun x => x.2.val ≤ p.val.length ∧ x.1.val.length ≤ out.val.length + x.2.val ∧
      pairsOf x.1.val ++ (missing ((nats p.val).drop x.2.val)).map (k.val, ·) = pairsOf out.val ++ (missing (nats p.val)).map (k.val, ·))
  · rintro ⟨v, i⟩ ⟨h1, h2, h3⟩
    dsimp only at *
    unfold hash.add_missing_loop.body
    dsimp only
    split
    · rename_i c
      have c : i.val < p.val.length := by scalar_tac
      step with siblings_few p hp i c as ⟨b, hb, hb'⟩
      rw [nats_drop _ c, missing_cons, List.tail_drop] at h3
      split
      · rename_i q
        have := hb' q
        step as ⟨j, hj⟩
        rw [if_pos (hb.1 q)] at h3
        exact ⟨by omega, by omega, by rw [hj, ← h3], by omega⟩
      · rename_i q
        step as ⟨u, hu⟩
        step as ⟨x, hx⟩
        step as ⟨v1, hv⟩
        step as ⟨j, hj⟩
        rw [if_neg (fun x => q (hb.2 x))] at h3
        have vx : x.val = p.val[i.val].val ^^^ 1 := by rw [hx, hu]; simp
        exact ⟨by omega, by simp [hv]; omega, by rw [hj, hv, ← h3]; simp [pairsOf, vx], by omega⟩
    · rename_i c
      rw [List.drop_of_length_le (by simp; scalar_tac)] at h3
      exact (spec_ok _).2 ⟨by simpa [missing] using h3, by omega⟩
  · exact ⟨Nat.zero_le _, le_rfl, rfl⟩

end Refine.GlazeJoined
