import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.LinkFormGives
import Rust.MoulinMajorityFull.Funs.Batch
open Common _root_.Rust MoulinMajority
attribute [-step] Rust.extend_spec Rust.to_vec_spec
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext]

def seedHashes (S : List Bytes) (nonce : Bytes) (seat : ℕ) : Bytes :=
  (S.zipIdx.map fun y => (X.gOf "seed" [y.1, nonce, MoulinMajority.le 2 seat, MoulinMajority.le 2 y.2]).read 0 192).flatten

theorem seedHashes_take_succ (S : List Bytes) (nonce : Bytes) (seat c : ℕ) (hc : c < S.length) :
    seedHashes (S.take (c + 1)) nonce seat = seedHashes (S.take c) nonce seat ++
      (X.gOf "seed" [S[c], nonce, MoulinMajority.le 2 seat, MoulinMajority.le 2 c]).read 0 192 := by
  unfold seedHashes
  rw [List.take_succ_eq_append_getElem hc, List.zipIdx_append, List.map_append, List.flatten_append]
  simp [List.length_take, Nat.min_eq_left hc.le]

omit X in
theorem flatten_block {α : Type} (L : List (List α)) (hL : ∀ y ∈ L, y.length = 64) (c : ℕ) (hc : c < L.length) :
    (L.flatten.drop (64 * c)).take 64 = L[c] := by
  induction L generalizing c with
  | nil => simp at hc
  | cons a L ih =>
    have ha := hL a (by simp)
    rcases c with _ | c
    · simp [ha]
    · rw [List.flatten_cons, show 64 * (c + 1) = a.length + 64 * c by rw [ha]; ring, List.drop_append]
      simpa using ih (fun y hy => hL y (by simp [hy])) c (by simpa using hc)

theorem seedHashes_length (S : List Bytes) (nonce : Bytes) (seat : ℕ) :
    (seedHashes S nonce seat).length = 192 * S.length := by
  simp [seedHashes, List.length_flatten, Stream.read, Function.comp_def, mul_comm]

@[step] theorem seed_hashes_spec (seeds nonce : Slice U8) (seat : U16) (S : List Bytes) (hS : bytes seeds.val = S.flatten)
    (h64 : ∀ y ∈ S, y.length = 64) (hn : S.length < 2 ^ 16) :
    batch.seed_hashes seeds nonce seat ⦃ r => bytes r.val = seedHashes S (bytes nonce.val) seat.val ⦄ := by
  have hfl : ∀ L : List Bytes, (∀ y ∈ L, y.length = 64) → L.flatten.length = 64 * L.length := by
    intro L hL; induction L with
    | nil => rfl
    | cons a L ih => rw [List.flatten_cons, List.length_append, hL a (by simp), ih fun y hy => hL y (by simp [hy])]; simp; ring
  have hlen : seeds.val.length = 64 * S.length := by
    have := congrArg List.length hS
    simp only [bytes, List.length_map] at this
    rw [this, hfl S h64]
  have hrk : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have hblock : ∀ c (hc : c < S.length), bytes ((seeds.val.drop (64 * c)).take 64) = S[c] := by
    intro c hc
    rw [bytes, List.map_take, List.map_drop, show seeds.val.map _ = bytes seeds.val from rfl, hS]
    exact flatten_block S h64 c hc
  unfold batch.seed_hashes batch.seed_hashes_loop
  refine loop.spec_decr_nat (fun s => seeds.val.length - s.2.1.val)
    (fun s => s.2.1.val = 64 * s.2.2.val ∧ s.2.2.val ≤ S.length ∧ bytes s.1.val = seedHashes (S.take s.2.2.val) (bytes nonce.val) seat.val)
    _ _ _ ?_ ⟨by simp, by simp, by simp [seedHashes]⟩
  rintro ⟨hashes, at', c⟩ ⟨a1, a2, a3⟩
  unfold batch.seed_hashes_loop.body
  dsimp only at *
  by_cases hat : at'.val < seeds.val.length
  · have hc : c.val < S.length := by omega
    have hi : at' < Slice.len seeds := by scalar_tac
    rw [if_pos hi]
    step as ⟨i1, hi1⟩
    have hend : (if i1 < Slice.len seeds then at' + link.RUN_KEY else ok (Slice.len seeds)) ⦃ e => e.val = at'.val + 64 ⦄ := by
      split
      · step as ⟨e, he⟩; rw [he, hrk]
      · rename_i h; simp only [spec_ok]; scalar_tac
    refine spec_bind hend fun e he => ?_
    step*
    have hh : hashes.val.length = 192 * c.val := by
      have := congrArg List.length a3
      simp only [bytes, List.length_map] at this
      rw [this, seedHashes_length, List.length_take, Nat.min_eq_left a2]
    have hs1 : s1.val.length = 192 := by rw [s1_post]; simp
    have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have hbound : hashes.val.length + s1.val.length ≤ Usize.max := by rw [hh, hs1]; omega
    refine spec_bind (Code.extend_spec hashes s1 hbound) fun h2 hh2 => ?_
    step*
    have hsS : bytes s.val = S[c.val] := by
      rw [s_post, List.slice, he, a1, show 64 * c.val + 64 - 64 * c.val = 64 by omega]
      exact hblock c.val hc
    have hs1v : bytes s1.val = (X.gOf "seed" [S[c.val], bytes nonce.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 c.val]).read 0 192 := by
      rw [s1_post, ← hsS]; simpa using a_post
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [c1_post, seedHashes_take_succ S _ _ c.val hc, ← a3, ← hs1v, hh2]
    simp [bytes]
  · have hi : ¬ at' < Slice.len seeds := by scalar_tac
    rw [if_neg hi]
    simp only [spec_ok]
    have hcS : c.val = S.length := by omega
    rw [a3, hcS, List.take_length]

theorem octets_first_yields (S : List Bytes) (nonce : Bytes) (seat : ℕ) :
    Yields X.toTables (List.flatten <$> S.zipIdx.mapM fun (y : Bytes × ℕ) =>
      (·.read 0 192) <$> gAt "seed" (y.1 :: [nonce, MoulinMajority.le 2 seat, MoulinMajority.le 2 y.2])) (seedHashes S nonce seat) :=
  gives_map _ (gives_mapM _ _ fun _ _ => gives_map _ (gives_fn _ _) _) _

end Refine.MoulinMajorityFull.Batch
