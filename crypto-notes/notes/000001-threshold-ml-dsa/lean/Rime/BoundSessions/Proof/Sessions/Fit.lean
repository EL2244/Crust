import Rime.BoundSessions.Proof.Sessions.ShareCount
import Rime.BoundSessions.Proof.Sessions.Spec
import Rime.Proof.Bound.Fit
open Common.Hop
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Shared.Games Common Rime.Keygen
open Rime.Bound (none_bind none_each none_map none_call none_elim none_steer none_digest row_sizes)
variable {ρ : Row} {W : World ρ.n} {Q α β : Type} {R : Q → Type} {c : Q → Bool}
namespace Masked
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem calls_tag {F : (u : Use) → Prog Q R u.Ans} {k : ℕ} (h : ∀ u, (∀ m l, u ≠ .id m l) → Law.Calls c (F u) k) (n : ℕ)
    (lab : Dig) : Law.Calls c (tag F n lab) (k + k) := by
  refine calls_add (h _ nofun) fun _ => ?_
  split_ifs
  · exact Law.calls_map.2 (h _ nofun)
  · exact Law.calls_map.2 (h _ nofun)
  · exact calls_pure _
theorem calls_tags {F : Fin ρ.n → (u : Use) → Prog Q R u.Ans} {k : ℕ} {i : Fin ρ.n} {S : SignerSet (setting ρ W)}
    (h : ∀ j ∈ S.1.erase i, ∀ u, (∀ m l, u ≠ .id m l) → Law.Calls c (F j u) k) (f : Fin ρ.n → ℕ) (lab : Dig) :
    Law.Calls c (tags F i S f lab) (ρ.n * (k + k)) :=
  calls_each fun j => by
    split_ifs with hj
    · exact calls_tag (h j hj) _ _
    · exact calls_pure _
theorem one_H (x : Point ρ W) : Law.Calls (fun _ => true) (H x) 1 := calls_one _
theorem one_own (u : Use) : Law.Calls (fun _ => true) (own (ρ := ρ) (W := W) u) 1 := calls_one _
theorem one_fips (y : Bytes) : Law.Calls (fun _ => true) (fips (ρ := ρ) (W := W) y) 1 := calls_one _
theorem one_pair (j : Fin ρ.n) (u : Use) : Law.Calls (fun _ => true) (pair (ρ := ρ) (W := W) j u) 1 := calls_one _
theorem calls_values (u salt) : Law.Calls (fun _ => true) (values g a u salt) (1 + (ρ.K * 2 + 2)) := by
  unfold values
  exact calls_add (one_H _) fun _ => calls_add (calls_each fun _ => calls_add (one_H _) fun _ => Law.calls_map.2 (one_own _)) fun _ =>
    Share.calls_then (one_own _) (by omega) fun _ => Share.calls_then (one_H _) (by omega) fun _ => calls_pure _
theorem calls_masks (S lab) : Law.Calls (fun _ => true) (masks a S lab) ρ.n := by
  unfold masks
  exact Share.calls_then (calls_each (n := 1) fun _ => calls_ite (Law.calls_map.2 (calls_one _)) (calls_pure _)) (by omega)
    fun _ => calls_pure _
theorem calls_share (S : SignerSet (setting ρ W)) (v : Values ρ) (X : Dig) (k : Fin ρ.K) (ch : Challenge) :
    Law.Calls (fun _ => true) (share a S v X k ch) (3 + ρ.n) := by
  unfold share
  refine Share.calls_then (one_H _) (by omega) fun _ => Share.calls_then (one_own _) (by omega) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact calls_pure _
  · exact Share.calls_then (one_H _) (by omega) fun _ => Share.calls_then (calls_masks _ _ _) (by omega) fun _ => calls_pure _
theorem calls_picks (c : Session ρ W) (pad : Wraps ρ) :
    Law.Calls (fun _ => true) (picks g (fips : Bytes → Z ρ W Out) c pad) (ρ.K * 16) :=
  calls_each fun _ => Share.calls_steer one_fips ..
theorem calls_step (hK : 1 ≤ ρ.K) (room x s) : Law.Calls (fun _ => true) (step g a room x s) (Share.work ρ) := by
  have w : ρ.K * 2 + 24 ≤ Share.work ρ := by unfold Share.work; nlinarith
  have wr : 2 + (1 + (ρ.n * (1 + 1) + ρ.n * (1 + 1))) ≤ Share.work ρ := by unfold Share.work; nlinarith
  have pairs : ∀ (S : SignerSet (setting ρ W)), ∀ j ∈ S.1.erase a.i, ∀ u, (∀ m l, u ≠ .id m l) →
      Law.Calls (fun _ => true) (pair (ρ := ρ) (W := W) j u) 1 := fun _ _ _ _ _ => one_pair _ _
  have wk : ρ.n * 1 + (ρ.n * (1 + 1) + (ρ.K * 16 + (1 + (ρ.K * (3 + ρ.n) + 0)))) ≤ Share.work ρ := by unfold Share.work; nlinarith
  cases x with
  | offer =>
    rw [step]; exact calls_ite (Share.calls_then (k := 1) (Share.calls_then (k := 0) (calls_sample _) (by omega) fun _ => one_H _)
      (by omega) fun _ => calls_pure _) (calls_pure _)
  | commit u salt S hds =>
    rw [step]
    refine calls_ite (Share.calls_then (k := 0) (calls_sample _) (by omega) fun _ => Share.calls_then (calls_values g a _ _) (by omega)
      fun _ => calls_ite (Share.calls_then (one_H _) (by omega) fun _ => calls_pure _) (calls_pure _)) (calls_pure _)
  | reveal u S cms sealed ctx M =>
    rw [step]
    split
    · refine calls_ite ?_ (calls_pure _)
      refine calls_ite (Law.calls_mono ?_ wr) (calls_pure _)
      refine Share.calls_then (Share.calls_digest one_fips _ _) (by omega) fun _ => Share.calls_then (one_H _) (by omega) fun _ =>
        calls_ite ?_ (calls_pure _)
      exact Share.calls_then (calls_tags (pairs S) _ _) (by omega) fun _ =>
        Share.calls_then (calls_tags (pairs S) _ _) (by omega) fun _ => calls_pure _
    · exact calls_pure _
  | sign u sd t =>
    rw [step]
    split
    · refine Law.calls_mono ?_ wk
      refine calls_add (calls_each fun _ => calls_ite (one_H _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_tags (pairs _) _ _) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_picks g _ _) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (one_H _) fun _ => calls_add (calls_each fun _ => ?_) fun _ => calls_pure _
      exact Share.calls_elim (calls_pure _) fun _ => calls_share a _ _ _ _ _
    · exact calls_pure _
theorem none_tags {i : Fin ρ.n} {S : SignerSet (setting ρ W)} {c : Ask (setting ρ W) (Point ρ W) → Bool}
    (h : ∀ j ∈ S.1.erase i, ∀ u, (∀ m l, u ≠ .id m l) → c (.pair j u) = false) (f : Fin ρ.n → ℕ) (lab : Dig) :
    Law.Calls c (tags pair i S f lab) 0 := by
  have := calls_tags (k := 0) (F := pair) (c := c) (i := i) (S := S) (fun j hj u hu => calls_call _ (by simp [h j hj u hu])) f lab
  simpa using this
theorem barred_offer : Law.Calls (Barred a.i) (offer (ρ := ρ) (W := W)) 0 := none_bind (calls_sample _) fun _ => none_call rfl
theorem barred_values (u s) : Law.Calls (Barred a.i) (values g a u s) 0 :=
  none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_bind (none_call rfl) fun _ => none_map (none_call rfl)) fun _ =>
    none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial
theorem barred_masks (S lab) : Law.Calls (Barred a.i) (masks a S lab) 0 := by
  refine none_bind (none_each fun j => ?_) fun _ => trivial
  split_ifs with h
  · exact none_map (none_call (by simp [Barred, (mem_erase.1 h).1]))
  · trivial
theorem barred_share (S v X k ch) : Law.Calls (Barred a.i) (share a S v X k ch) 0 := by
  unfold share
  refine none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · trivial
  · exact none_bind (none_call rfl) fun _ => none_bind (barred_masks a _ _) fun _ => trivial
theorem barred_tags (S : SignerSet (setting ρ W)) (f : Fin ρ.n → ℕ) (lab : Dig) : Law.Calls (Barred a.i) (tags pair a.i S f lab) 0 :=
  none_tags (fun j hj u hu => by
    cases u <;> first | exact absurd rfl (hu _ _) | simp [Barred, (mem_erase.1 hj).1]) f lab
theorem barred_step (room x s) : Law.Calls (Barred a.i) (step g a room x s) 0 := by
  cases x with
  | offer => rw [step]; exact calls_ite (none_bind (barred_offer a) fun _ => trivial) trivial
  | commit u salt S hds =>
    rw [step]
    exact calls_ite (none_bind (calls_sample _) fun _ => none_bind (barred_values g a _ _) fun _ =>
      calls_ite (none_bind (none_call rfl) fun _ => trivial) trivial) trivial
  | reveal u S cms sealed ctx M =>
    rw [step]; split
    · exact calls_ite (calls_ite (none_bind (none_digest (fun _ => none_call rfl) _ _) fun _ => none_bind (none_call rfl) fun _ =>
        calls_ite (none_bind (barred_tags a _ _ _) fun _ => none_bind (barred_tags a _ _ _) fun _ => trivial) trivial) trivial) trivial
    · trivial
  | sign u sd t =>
    rw [step]; split
    · exact none_bind (none_each fun _ => calls_ite (none_call rfl) trivial) fun _ => calls_ite
        (none_bind (barred_tags a _ _ _) fun _ => calls_ite (none_bind (none_each fun _ => none_steer (fun _ => none_call rfl) _ _ _ _ _)
          fun _ => calls_ite (none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_elim trivial fun _ =>
            barred_share a _ _ _ _ _) fun _ => trivial) trivial) trivial) trivial
    · trivial
end Masked
theorem fit {ρ : Row} (h : ρ ∈ allowed) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Bound.Fit C' ld) :
    Keygen.Fit (Sg ρ W) C' ld (Share.work ρ) :=
  ⟨(row_sizes ρ h).1, (row_sizes ρ h).2.1, f.honest, f.sub, f.lead, f.small, fun x => by cases x <;> infer_instance, f.sound,
    fun g a r x l => ⟨Masked.calls_step g a (row_sizes ρ h).2.2 r x l, Masked.barred_step g a r x l⟩⟩
end Rime.BoundSessions
