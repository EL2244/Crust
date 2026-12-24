import Rime.BoundSessions.Proof.Sessions.ShareCount
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {Q α β : Type} {R : Q → Type} {c : Q → Bool}

section Signer
abbrev all : Ask (Gs ρ W) (Pt ρ W) → Bool := fun _ => true
theorem one_H (x : Pt ρ W) : Law.Calls all (Masked.H x) 1 := calls_one _
theorem one_own (u : Use) : Law.Calls all (Masked.own (ρ := ρ) (W := W) u) 1 := calls_one _
theorem one_fips (y : Bytes) : Law.Calls all (Masked.fips (ρ := ρ) (W := W) y) 1 := calls_one _
theorem calls_offer : Law.Calls all (Masked.offer (ρ := ρ) (W := W)) 1 := by
  unfold Masked.offer; exact calls_then (k := 0) (calls_sample _) (by omega) fun _ => one_H _
theorem calls_values (g a u salt) : Law.Calls all (Masked.values (ρ := ρ) (W := W) g a u salt) (1 + (ρ.K * 2 + 2)) := by
  unfold Masked.values
  exact calls_add (one_H _) fun _ => calls_add (calls_each fun _ => calls_add (one_H _) fun _ => Law.calls_map.2 (one_own _)) fun _ =>
    calls_then (one_own _) (by omega) fun _ => calls_then (one_H _) (by omega) fun _ => calls_pure _
theorem calls_masks (a S lab) : Law.Calls all (Masked.masks (ρ := ρ) (W := W) a S lab) ρ.n := by
  unfold Masked.masks
  exact calls_then (calls_each (n := 1) fun _ => calls_ite (Law.calls_map.2 (calls_one _)) (calls_pure _)) (by omega) fun _ => calls_pure _
theorem calls_share (a : Share (Gs ρ W)) (S : SignerSet (Gs ρ W)) (v : Masked.Values ρ) (X : Dig) (k : Fin ρ.K) (ch : Challenge) :
    Law.Calls all (Masked.share a S v X k ch) (3 + ρ.n) := by
  unfold Masked.share
  refine calls_then (one_H _) (by omega) fun _ => calls_then (one_own _) (by omega) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact calls_pure _
  · exact calls_then (one_H _) (by omega) fun _ => calls_then (calls_masks _ _ _) (by omega) fun _ => calls_pure _
theorem calls_signer (g a room x l) : Law.Calls all (Masked.step (ρ := ρ) (W := W) g a room x l) (work ρ) := by
  have w : ρ.K * 2 + 24 ≤ work ρ := by unfold work; nlinarith
  have wk : ρ.n * 1 + (ρ.K * 16 + (1 + (1 + (ρ.K * 2 + 2) + (ρ.K * (3 + ρ.n) + 0)))) ≤ work ρ := by unfold work; nlinarith
  cases x with
  | offer => rw [Masked.step]; exact calls_ite (calls_then calls_offer (by omega) fun _ => calls_pure _) (calls_pure _)
  | commit u salt =>
    rw [Masked.step]
    exact calls_ite (calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_then (one_H _) (by omega) fun _ =>
      calls_then (calls_values _ _ _ _) (by omega) fun _ => calls_ite (calls_pure _) (calls_pure _)) (calls_pure _)
  | reveal u S cms sealed hds ctx M =>
    rw [Masked.step]
    split
    · refine calls_ite (calls_then (calls_values _ _ _ _) (by omega) fun _ => calls_ite ?_ (calls_pure _)) (calls_pure _)
      exact calls_then (calls_digest one_fips _ _) (by omega) fun _ => calls_then (one_H _) (by omega) fun _ => calls_pure _
    · exact calls_pure _
  | sign u sd =>
    rw [Masked.step]
    split
    · refine calls_ite (Law.calls_mono ?_ wk) (calls_pure _)
      refine calls_add (calls_each fun _ => calls_ite (one_H _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_picks one_fips ..) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (one_H _) fun _ => calls_add (calls_values _ _ _ _) fun _ => calls_add (calls_each fun _ => ?_) fun _ => calls_pure _
      exact calls_elim (calls_pure _) fun _ => calls_share _ _ _ _ _ _
    · exact calls_pure _
end Signer

section Hash
variable {hash : Bytes → Prog Q R Out} {a : ℕ} (hh : ∀ y, Law.Calls c (hash y) a)
include hh
theorem calls_digest' (pk : PK) (msg : Bytes) : Law.Calls c (digest hash pk msg) (a + (a + 0)) := by
  unfold digest; exact calls_add (hh _) fun _ => calls_add (hh _) fun _ => calls_pure _
theorem calls_picks' (g : Group (Gs ρ W)) (x : Masked.Session ρ W) (pad : Wraps ρ) :
    Law.Calls c (Masked.picks g hash x pad) (ρ.K * (8 * a + (8 * a + 0))) := calls_each fun _ => by
  unfold steer
  exact calls_add (calls_each fun _ => Law.calls_map.2 (hh _)) fun _ => calls_add (calls_each fun _ => Law.calls_map.2 (hh _)) fun _ => calls_pure _
end Hash
theorem calls_reads {low : (z : Low ρ W) → Prog Q R z.Ans} {a : ℕ} (h : ∀ z, Law.Calls c (low z) a) (split cells x) :
    Law.Calls c (reads low split cells x) (a + a) := by
  cases x with
  | commit gid i sd => exact calls_elim (calls_add (h _) fun _ => calls_ite (Law.calls_map.2 (h _)) (calls_pure _)) fun _ => calls_pure _
  | _ => exact Law.calls_mono (h _) (by omega)
theorem calls_blank {low : (z : Low ρ W) → Prog Q R z.Ans} {a : ℕ} (h : ∀ z, Law.Calls c (low z) a) (n) :
    Law.Calls c (blank low n) a := by
  unfold blank
  exact calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_elim (calls_pure _) fun _ =>
    calls_then (h _) (by omega) fun _ => calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_pure _
theorem calls_request {c : Sums.Call ρ W ⊕ Low ρ W → Bool} {a b : ℕ} (hf : ∀ y, Law.Calls c (fips y) a)
    (hs : ∀ z, Law.Calls c (side z) a) (hb : ∀ x, ¬ x.isOra → Law.Calls c (box x) b) (g i k s room x l) :
    Law.Calls c (request g i k s room x l) (a * work ρ + 2 * b) := by
  have w : a * ρ.n + 24 * a ≤ a * work ρ := by unfold work; nlinarith [Nat.zero_le (a * ρ.n * ρ.K), Nat.zero_le (a * ρ.K)]
  have wk : ρ.n * (a + a) + (ρ.K * (8 * a + (8 * a + 0)) + (a + (ρ.K * a + (b + (ρ.K * (a + 0) + 0))))) ≤ a * work ρ + 2 * b := by
    unfold work; nlinarith [Nat.zero_le (a * ρ.n * ρ.K), Nat.zero_le (a * ρ.K)]
  have wr : a + (a + 0) + (a + (b + (ρ.n * a + (b + 0)))) ≤ a * work ρ + 2 * b := by nlinarith
  cases x with
  | offer =>
    rw [request]
    exact calls_ite (calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_then (hs _) (by omega) fun _ => calls_pure _) (calls_pure _)
  | commit u salt =>
    rw [request]
    exact calls_ite (calls_then (calls_blank hs _) (by omega) fun _ => calls_elim (calls_pure _) fun _ =>
      calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_then (hs _) (by omega) fun _ => calls_pure _) (calls_pure _)
  | reveal u S cms sealed hds ctx M =>
    rw [request]
    split
    · refine calls_ite (calls_ite (Law.calls_mono ?_ wr) (calls_pure _)) (calls_pure _)
      refine calls_add (calls_digest' hf _ _) fun _ => calls_add (hs _) fun _ => calls_ite ?_ (calls_pure _)
      extract_lets n jp
      have hj : ∀ s', Law.Calls c (jp s') (ρ.n * a + (b + 0)) := fun s' =>
        calls_add (calls_each fun _ => calls_ite (calls_ite (hs _) (calls_pure _)) (calls_pure _)) fun _ =>
          calls_add (hb _ (by simp [Sums.Call.isOra])) fun _ => calls_elim (calls_pure _) fun _ =>
            calls_then (k := 0) (calls_sample _) le_rfl fun _ => calls_pure _
      exact calls_ite (calls_le (n := 0) (calls_pure _) hj (by omega)) (calls_add (Law.calls_map.2 (hb _ (by simp [Sums.Call.isOra])))
        fun _ => calls_le (n := 0) (calls_pure _) hj (by omega))
    · exact calls_pure _
  | sign u sd =>
    rw [request]
    split
    · refine calls_ite (Law.calls_mono ?_ wk) (calls_pure _)
      refine calls_add (calls_each fun _ => calls_ite (calls_reads hs _ _ _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_picks' hf ..) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (hs _) fun _ => calls_add (calls_each fun _ => calls_elim (calls_pure _) fun _ => Law.calls_map.2 (hf _)) fun _ => ?_
      refine calls_add (hb _ (by simp [Sums.Call.isOra])) fun _ => calls_elim (calls_pure _) fun _ => ?_
      refine calls_add (calls_each fun _ => calls_ite (calls_add (hs _) fun _ => Law.calls_map.2 ?_) (calls_pure _)) fun _ => calls_pure _
      exact calls_elim (calls_sample _) fun _ => calls_pure _
    · exact calls_pure _
end Rime.BoundSessions.Share
