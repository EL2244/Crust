import Refine.RimeWider.Witness.Steps
/-! # The steps of the coordinator on the zero key -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first unpackAt Picked)
open Rime (Strings gaussianSample xorBytes)
open Rime.Live (fine)
open AllLive (coef)
attribute [local irreducible] gaussianSample Rime.cells AllLive.Row.choose w1Encode Common.sampleInBall fine

variable {ρ : Row}
def desk₀ (ρ : Row) (S : Parties) (stage : ℕ) (mu seeds : Bytes) (picks : List Picked) (passed : ℕ) : Desk :=
  ⟨zeros 64, ρ, stage, S, zeros (64 * ρ.T), zeros (group₀ ρ).sumLen, mu, seeds, picks, passed, 0⟩
theorem heard₀ {S : Parties} {b : Bytes} {fits : Bytes → Prop} (hb : b ≠ []) (hf : fits b) :
    heard S (List.replicate S.card b) fits = .ok () :=
  need_then (fun k => hb (List.eq_of_mem_replicate k).symm) (blame_ok fun j hj => by
    rw [valueOf, AllLive.Tie.replicate_get _ _ _ (idx_lt (mem_members.1 hj))]; exact hf)
theorem zeros_ne {n : ℕ} (h : 0 < n) : zeros n ≠ [] := fun e => by
  have := congrArg List.length e; rw [List.length_replicate] at this; exact h.ne' this
theorem flatten_zeros (t n : ℕ) : (List.replicate t (zeros n)).flatten = zeros (n * t) := by
  rw [List.flatten_replicate_replicate, Nat.mul_comm]
variable (h : Calm ρ) {S : Parties} (hS : ρ.Quorum S)
include h hS
omit h in
theorem committed₁ : Desk.committed (toy ρ) (group₀ ρ) S (List.replicate ρ.T (zeros (64 + (group₀ ρ).sumLen))) =
    .ok (desk₀ ρ S 1 (zeros 64) [] [] 0) := by
  refine need_then ⟨hS, List.length_replicate⟩ (ok_then (hS.1 ▸ heard₀ (zeros_ne (by omega)) List.length_replicate) ?_)
  show Except.ok _ = _
  rw [gid₀, packed_zero _ _ fun p => by simp [unpackAt_zeros], List.flatMap_replicate, List.take_replicate,
    Nat.min_eq_left (by omega), flatten_zeros]
  rw [show 32 * (group₀ ρ).ρ.bits * (6 * (group₀ ρ).ρ.K) = (group₀ ρ).sumLen by unfold Group.sumLen; ring]; rfl
omit h hS in
theorem reveal₁ : (desk₀ ρ S 1 (zeros 64) [] [] 0).reveal (toy ρ) (group₀ ρ) [] [] = .ok (ask₀ ρ S, desk₀ ρ S 2 mu₀ [] [] 0) :=
  need_then ⟨gid₀ _, rfl, rfl⟩ (ok_then (mu_empty _) rfl)
omit h in
theorem revealed₁ : (desk₀ ρ S 2 mu₀ [] [] 0).revealed (toy ρ) (group₀ ρ) (List.replicate ρ.T (zeros 48)) =
    .ok (zeros (48 * ρ.T), desk₀ ρ S 3 mu₀ (zeros (48 * ρ.T)) [] 0) := by
  have o := opens₀ (ρ := ρ) (group₀ ρ) (S := S) (List.replicate ρ.T (zeros 48)).flatten
  have v : heard S (List.replicate ρ.T (zeros 48)) (·.length = 48) = .ok () := hS.1 ▸ heard₀ (zeros_ne (by omega)) List.length_replicate
  rw [hS.1] at o
  refine need_then ⟨gid₀ _, rfl, List.length_replicate.trans hS.1.symm⟩ (ok_then v (ok_then o ?_))
  rw [flatten_zeros]; rfl
theorem flagged₁ : (desk₀ ρ S 3 mu₀ (zeros (48 * ρ.T)) [] 0).flagged (toy ρ) (group₀ ρ)
      (List.replicate ρ.T (bitBytes ρ.K fun _ => true)) =
    .ok (some ask₂, desk₀ ρ S 4 mu₀ (zeros (48 * ρ.T)) [pick₀ ρ, pick₀ ρ] ρ.K) := by
  have k := h.sizes.2.2.2
  have n : (bitBytes ρ.K fun _ => true) ≠ [] := fun e => by
    have := congrArg List.length e
    rw [bitBytes, AllLive.Tie.bitsBytes_length, List.length_nil] at this; omega
  have v : heard S (List.replicate ρ.T (bitBytes ρ.K fun _ => true)) (fun b => ∃ f, b = bitBytes ρ.K f) = .ok () :=
    hS.1 ▸ heard₀ n ⟨_, rfl⟩
  have all : (List.range ρ.K).filter (fun k => ∀ b ∈ List.replicate ρ.T (bitBytes ρ.K fun _ => true),
      (b.getD (k / 8) 0).val.testBit (k % 8)) = List.range ρ.K := List.filter_eq_self.2 fun k hk => decide_eq_true fun b hb => by
    rw [List.eq_of_mem_replicate hb]
    exact congrFun (AllLive.Tie.bitsOf_bitsBytes fun _ : Fin ρ.K => true) ⟨k, List.mem_range.1 hk⟩
  refine need_then ⟨gid₀ _, rfl, List.length_replicate.trans hS.1.symm⟩ (ok_then v ?_)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' k
  have asked : ((List.range ρ.K).filterMap fun k => ((group₀ ρ).steer (toy ρ) mu₀
      ((group₀ ρ).opened (toy ρ) S (zeros (group₀ ρ).sumLen) (zeros (48 * ρ.T)) k)).map (k, ·)).take 2 =
      [(0, pick₀ ρ), (1, pick₀ ρ)] := by
    simp only [steer₀ h hS.1, Option.map_some]
    rw [hm, List.range_succ_eq_map, List.range_succ_eq_map]; rfl
  dsimp only [desk₀]
  rw [show (group₀ ρ).ρ.K = ρ.K from rfl, all, asked, if_neg (List.cons_ne_nil _ _), List.length_range]
  rfl
theorem responded₁ : ∃ σ d, (desk₀ ρ S 4 mu₀ (zeros (48 * ρ.T)) [pick₀ ρ, pick₀ ρ] ρ.K).responded (toy ρ) (group₀ ρ)
    (List.replicate ρ.T (zeros (3680 * 2))) = .ok (some σ, d) := by
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (combine₀ h)
  have v : heard S (List.replicate ρ.T (zeros (3680 * 2))) (·.length = 3680 * 2) = .ok () :=
    hS.1 ▸ heard₀ (zeros_ne (by omega)) List.length_replicate
  have z (m) : Desk.summed (group₀ ρ) (List.replicate ρ.T (zeros (3680 * 2))) m (pick₀ ρ) = Rime.shiftOf (pick₀ ρ).C.shift := by
    simp only [Desk.summed, fraction₀ h.listed, Common.scale_zero, List.map_replicate, unpackQ_zeros, List.sum_replicate, smul_zero,
      add_zero, sub_zero]
  refine ⟨σ, { desk₀ ρ S 5 mu₀ (zeros (48 * ρ.T)) [pick₀ ρ, pick₀ ρ] ρ.K with tried := 1 }, need_then ⟨gid₀ _, rfl, List.length_replicate.trans hS.1.symm⟩ (ok_then v (ok_then (forM_ok fun m _ =>
    blame_ok fun j hj p _ => ?_) ?_))⟩
  · rw [valueOf, AllLive.Tie.replicate_get _ _ _ ((idx_lt (mem_members.1 hj)).trans_eq hS.1), unpackAt_zeros]; decide
  · simp only [desk₀, List.mapIdx_cons, z, hσ, List.findSome?_cons, id]
    rfl
end Refine.RimeWider.Witness
