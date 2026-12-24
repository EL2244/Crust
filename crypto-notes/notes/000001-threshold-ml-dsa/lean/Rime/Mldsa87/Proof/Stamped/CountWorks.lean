import Rime.Mldsa87.Proof.Stamped.Count
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q α β : Type} {R : Q → Type} {c : Q → Bool}

section Signer
local notation "all" => fun _ : Ask (Gs ρ W) (Pt ρ W) => true
theorem one_H (x : Pt ρ W) : Law.Calls all (Stamped.H x) 1 := calls_one _
theorem one_own (u : Use) : Law.Calls all (own (ρ := ρ) (W := W) u) 1 := calls_one _
theorem one_fips (y : Bytes) : Law.Calls all (fips (ρ := ρ) (W := W) y) 1 := calls_one _
theorem calls_offer : Law.Calls all Stamped.offer 1 := by
  unfold Stamped.offer; exact calls_then (k := 0) (calls_sample _) (by omega) fun _ => one_H _
theorem calls_masks (a S lab) : Law.Calls all (masks a S lab) ρ.n := by
  unfold masks
  exact calls_then (calls_each (n := 1) fun _ => calls_ite (Law.calls_map.2 (calls_one _)) (calls_pure _)) (by omega) fun _ => calls_pure _
theorem calls_share (a : Share (Gs ρ W)) (b : Token ρ W) (X : Dig) (k : Fin ρ.K) (u : Digits ρ) (ch : Challenge) :
    Law.Calls all (Stamped.share a b X k u ch) (2 + (2 + ρ.n)) := by
  unfold Stamped.share
  refine calls_then (one_H _) (by omega) fun _ => calls_then (one_own _) (by omega) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact calls_pure _
  · exact calls_then (one_H _) (by omega) fun _ => calls_then (calls_masks _ _ _) (by omega) fun _ => calls_pure _
theorem calls_answers (g a b total D mu ct u) :
    Law.Calls all (Stamped.answers g a b total D mu ct u) (5 * ρ.K + 1 + ρ.K * (2 + ρ.n)) := by
  unfold Stamped.answers
  have e : ρ.K * (2 + (2 + ρ.n)) = 2 * ρ.K + ρ.K * (2 + ρ.n) := by ring
  refine calls_then (calls_each (n := 3) fun _ => calls_then (one_H _) (by omega) fun _ => calls_pick one_fips ..) (by omega) fun _ =>
    calls_then (one_H _) (by omega) fun _ => calls_then (calls_each (n := 2 + (2 + ρ.n)) fun _ => calls_elim (calls_pure _) fun _ => ?_)
      (by omega) fun _ => calls_pure _
  apply calls_share
theorem calls_signer (g a room x l) : Law.Calls all (Stamped.step g a room x l) (work ρ) := by
  have w := work_ge ρ
  have ws : ρ.slots * 2 + 28 ≤ work ρ := by unfold work; nlinarith
  cases x with
  | offer => rw [Stamped.step]; exact calls_ite (calls_then calls_offer (by omega) fun _ => calls_pure _) (calls_pure _)
  | commit u salt S =>
    rw [Stamped.step]
    refine calls_ite (calls_then (one_H _) (by omega) fun _ => calls_then
      (calls_each (n := 2) fun _ => calls_then (one_H _) (by omega) fun _ => Law.calls_map.2 (one_own _)) (by omega) fun v => ?_) (calls_pure _)
    split
    · exact calls_then (one_own _) (by omega) fun _ => calls_then (one_H _) (by omega) fun _ =>
        calls_then calls_offer (by omega) fun _ => calls_pure _
    · exact calls_pure _
  | bind u cms total => rw [Stamped.step]; exact calls_pure _
  | sign u sd ctr ctx M =>
    rw [Stamped.step]
    split
    · refine calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 1) fun _ => calls_ite (one_H _) (calls_pure _)) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (one_H _) (by omega) fun _ => calls_then (calls_muOf one_fips ..) (by omega) fun _ =>
        calls_then (one_H _) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 1) fun _ => one_H _) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (one_own _) (by omega) fun _ => calls_ite (calls_pure _) ?_
      exact calls_then (calls_answers ..) (by omega) fun _ => calls_pure _
    · exact calls_pure _
end Signer

section Layer
variable {c : Box.Call ρ W ⊕ Low ρ W → Bool}
theorem calls_below (z : Low ρ W) : Law.Calls c (below z) 1 := by cases z <;> exact calls_one _
theorem calls_shares {a : ℕ} (hs : ∀ z, Law.Calls c (below z) a) (i k s S ct X r) :
    Law.Calls c (shares (ρ := ρ) (W := W) i k s S ct X r) (ρ.K * a) :=
  calls_each fun _ => calls_ite (calls_then (hs _) le_rfl fun _ => Law.calls_map.2 (calls_elim (calls_sample _) fun _ => calls_pure _))
    (calls_pure _)
theorem calls_request (hb : ∀ x, ¬ x.isOra → Law.Calls c (box x) 0) (g i k s room x l) :
    Law.Calls c (request g i k s room x l) (work ρ) := by
  have w := work_ge ρ
  have hr := calls_reads (c := c) (calls_below (ρ := ρ) (W := W)) true true s.book
  have hf := calls_hashes (c := c) (calls_below (ρ := ρ) (W := W)) true true s.book
  have e : ρ.K * (2 + ρ.n) = 2 * ρ.K + ρ.K * ρ.n := by ring
  cases x with
  | offer =>
    rw [request]
    exact calls_ite (calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_then (calls_below _) (by omega) fun _ => calls_pure _)
      (calls_pure _)
  | commit u salt S =>
    rw [request]
    split_ifs
    · exact calls_then (hb _ (by simp [Box.Call.isOra])) (by omega) fun _ => calls_elim (calls_pure _) fun _ =>
        calls_then (calls_below _) (by omega) fun _ => calls_then (k := 0) (calls_sample _) (by omega) fun _ =>
          calls_then (calls_below _) (by omega) fun _ => calls_pure _
    · exact calls_pure _
  | bind u cms total =>
    rw [request]
    split
    · refine calls_ite (calls_ite ?_ (calls_pure _)) (calls_pure _)
      extract_lets jp
      have hj : ∀ b n, Law.Calls c (jp b) n := fun _ _ _ _ _ _ => trivial
      refine calls_ite ?_ (hj _ _)
      exact calls_then (hf _) (by omega) fun _ => calls_then (calls_slots calls_below ..) (by omega) fun _ =>
        calls_then (calls_below _) (by omega) fun _ => calls_then (Law.calls_map.2 (hb _ (by simp [Box.Call.isOra]))) (by omega) fun _ => hj _ _
    · exact calls_pure _
  | sign u sd ctr ctx M =>
    rw [request]
    split
    · refine calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 2) fun _ => calls_ite (hr _) (calls_pure _)) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (hr _) (by omega) fun _ => calls_then (calls_muOf hf ..) (by omega) fun _ =>
        calls_then (hr _) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 2) fun _ => hr _) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 2) fun _ => hr _) (by omega) fun _ => calls_then (calls_picks hf ..) (by omega) fun _ => ?_
      refine calls_then (k := 0) (calls_elim (Law.calls_map.2 (hb _ (by simp [Box.Call.isOra]))) fun _ => hb _ (by simp [Box.Call.isOra]))
        (by omega) fun _ => calls_elim (calls_pure _) fun _ => calls_elim (calls_pure _) fun _ => ?_
      exact calls_then (calls_below _) (by omega) fun _ => calls_then (calls_shares calls_below ..) (by omega) fun _ => calls_pure _
    · exact calls_pure _
abbrev told : Box.Call ρ W ⊕ Low ρ W → Bool := onBelow (!Box.Call.isOra ·)
theorem told_below (z : Low ρ W) : Law.Calls told (below z) 0 := by cases z <;> exact calls_call _ le_rfl
theorem calls_none {c' : Q → Bool} {low : (z : Low ρ W) → Prog Q R z.Ans} (h : ∀ z, Law.Calls c' (low z) 0) (b : Book ρ W) :
    (∀ x, Law.Calls c' (reads low true true b x) 0) ∧ (∀ y, Law.Calls c' (hashes low true true b y) 0) ∧
      ∀ gid i a cms, Law.Calls c' (slots low b gid i a cms) 0 := by
  refine ⟨fun x => ?_, fun y => calls_elim (h _) fun _ => calls_then (h _) le_rfl fun _ => Law.calls_map.2 (h _), fun gid i a cms => ?_⟩
  · cases x <;> simp only [reads] <;> try exact h _
    · exact calls_elim (calls_then (h _) le_rfl fun _ => Law.calls_map.2 (h _)) fun _ => calls_pure _
    · exact calls_elim (h _) fun _ => calls_pure _
    all_goals exact calls_elim (h _) fun _ => h _
  · refine calls_each (n := 0) fun j => ?_
    split_ifs; exacts [calls_pure _, calls_elim (Law.calls_map.2 (h _)) fun _ => calls_pure _, calls_pure _]
theorem told_request (g i k s room x l) : Law.Calls told (request (ρ := ρ) (W := W) g i k s room x l) 1 := by
  obtain ⟨hr, hf, hs⟩ := calls_none told_below s.book
  cases x with
  | offer =>
    rw [request]
    exact calls_ite (calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_then (told_below _) (by omega) fun _ => calls_pure _)
      (calls_pure _)
  | commit u salt S =>
    rw [request]
    split_ifs
    · exact calls_then (calls_one _) (by omega) fun _ => calls_elim (calls_pure _) fun _ =>
        calls_then (told_below _) (by omega) fun _ => calls_then (k := 0) (calls_sample _) (by omega) fun _ =>
          calls_then (told_below _) (by omega) fun _ => calls_pure _
    · exact calls_pure _
  | bind u cms total =>
    rw [request]
    split
    · refine calls_ite (calls_ite ?_ (calls_pure _)) (calls_pure _)
      extract_lets jp
      have hj : ∀ b n, Law.Calls told (jp b) n := fun _ _ _ _ _ _ => trivial
      refine calls_ite ?_ (hj _ _)
      exact calls_then (hf _) (by omega) fun _ => calls_then (hs ..) (by omega) fun _ =>
        calls_then (told_below _) (by omega) fun _ => calls_then (Law.calls_map.2 (calls_one _)) (by omega) fun _ => hj _ _
    · exact calls_pure _
  | sign u sd ctr ctx M =>
    rw [request]
    split
    · refine calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 0) fun _ => calls_ite (hr _) (calls_pure _)) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (hr _) (by omega) fun _ => calls_then (calls_muOf hf ..) (by omega) fun _ =>
        calls_then (hr _) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 0) fun _ => hr _) (by omega) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_then (calls_each (n := 0) fun _ => hr _) (by omega) fun _ => calls_then (calls_picks hf ..) (by omega) fun _ => ?_
      refine calls_then (k := 1) (calls_elim (Law.calls_map.2 (calls_one _)) fun _ => calls_one _)
        (by omega) fun _ => calls_elim (calls_pure _) fun _ => calls_elim (calls_pure _) fun _ => ?_
      exact calls_then (told_below _) (by omega) fun _ => calls_then (calls_shares told_below ..) (by omega) fun _ => calls_pure _
    · exact calls_pure _
end Layer
end Rime.Mldsa87.Share
