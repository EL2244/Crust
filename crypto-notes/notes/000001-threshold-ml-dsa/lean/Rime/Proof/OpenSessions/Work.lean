import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Proof.OpenSessions.Plan
open Common.Hop Rime.Open
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n}
local notation "Z'" => Open.Z ℓ W
abbrev all : Ask (setting ℓ W) (Open.Point ℓ W) → Bool := fun _ => true

theorem calls_H (x : Open.Point ℓ W) : Law.Calls all (Open.H x : Z' _) 1 := calls_one _
theorem calls_fips (y : Bytes) : Law.Calls all (Open.fips y : Z' Out) 1 := calls_one _
theorem calls_own (u : Use) : Law.Calls all (Open.own u : Z' u.Ans) 1 := calls_one _
theorem calls_seeds (g a) (f : Seed) : Law.Calls all (Open.seeds g a f : Z' _) 2 :=
  calls_add (calls_H _) fun _ => calls_add (m := 0) (calls_own _) fun _ => calls_pure _
theorem calls_opened (g a) (s : Index ℓ → Seed × Seed) : Law.Calls all (Open.opened g a s : Z' _) (2 * (ℓ.K + 4)) := by
  refine Law.calls_mono (calls_each (n := 2) fun k => calls_add (calls_H _) (fun _ => calls_add (m := 0) (calls_H _)
    fun _ => calls_pure _)) (le_of_eq (by ring))
theorem calls_offer (g a) : Law.Calls all (Open.offer g a : Z' _) (2 * (ℓ.K + 4) + 3) := by
  unfold Open.offer
  refine Law.calls_mono (calls_add (n := 0) (calls_sample _) fun f =>
    calls_add (calls_seeds g a f) fun s => calls_add (calls_opened g a s) fun c => Law.calls_map.2 (calls_H _)) (by omega)
theorem calls_values (g a) (k : Token ℓ W) : Law.Calls all (Open.values g a k : Z' _) (3 * (ℓ.K + 4) + 6) := by
  unfold Open.values
  refine Law.calls_mono (calls_add (calls_seeds g a _) fun s => calls_add (calls_opened g a s) fun c => calls_add (calls_H _)
    fun tau => calls_add (calls_each (n := 1) fun _ => calls_H _) fun m => calls_add (calls_own _) fun dv =>
      calls_add (calls_own _) fun sd => calls_add (m := 0) (calls_H _) fun _ => calls_pure _) (by ring_nf; omega)
theorem calls_steer {Q : Type} {R : Q → Type} {o : Q → Bool} (hash : Bytes → Prog Q R Out) (h : ∀ y, Law.Calls o (hash y) 1)
    (A t hidden mu W') : Law.Calls o (steer hash A t hidden mu W') 16 :=
   Law.calls_mono (calls_add (calls_each (n := 1) fun _ => Law.calls_map.2 (h _)) fun _ =>
    calls_add (m := 0) (calls_each (n := 1) fun _ => Law.calls_map.2 (h _)) fun _ => calls_pure _) (by norm_num)
theorem calls_picks {Q : Type} {R : Q → Type} {o : Q → Bool} (g : Group (setting ℓ W)) (hash : Bytes → Prog Q R Out)
    (h : ∀ y, Law.Calls o (hash y) 1) (c pad) : Law.Calls o (Open.picks g hash c pad) (16 * ℓ.K) := by
  unfold Open.picks
  exact Law.calls_mono (calls_each fun _ => calls_steer hash h _ _ _ _ _) (by omega)
theorem calls_digest (k : PK) (msg : Bytes) : Law.Calls all (digest Open.fips k msg : Z' Bytes) 2 := by
  unfold digest
  exact calls_add (calls_fips _) fun _ => calls_add (m := 0) (calls_fips _) fun _ => calls_pure _

theorem works : Works := by
  intro ℓ W g a room x s
  have hK : ∀ {α} {p : Open.Z ℓ W α} {m : ℕ}, Law.Calls all p m → m ≤ work ℓ → Law.Calls all p (work ℓ) :=
    fun h l => Law.calls_mono h l
  cases x with
  | offer =>
    simp only [Open.step]
    split_ifs
    · exact hK (m := 2 * (ℓ.K + 4) + 3 + 0) (calls_add (calls_offer g a) fun _ => calls_pure _) (by unfold work; omega)
    · exact calls_pure _
  | commit u salt S =>
    simp only [Open.step]
    rcases s with ⟨o, other⟩
    rcases o with _ | ⟨f, u'⟩
    · exact calls_pure _
    · simp only
      split_ifs
      · refine hK (m := 3 * (ℓ.K + 4) + 6 + (2 * (ℓ.K + 4) + 3 + 0)) (calls_add (calls_values g a _) fun v => ?_)
          (by unfold work; omega)
        split_ifs
        · exact calls_add (calls_offer g a) fun _ => calls_pure _
        · exact calls_pure _
      · exact calls_pure _
  | reveal u pick cms sealed ctx M =>
    simp only [Open.step]
    rcases s with ⟨o, other⟩
    rcases other with _ | ⟨k, _ | c⟩
    · exact calls_pure _
    · simp only
      split_ifs
      · refine hK (m := 3 * (ℓ.K + 4) + 6 + (2 + (1 + (1 + 0)))) (calls_add (calls_values g a k) fun v => ?_)
          (by unfold work; omega)
        split_ifs
        · refine calls_add (calls_digest _ _) fun mu => calls_add (calls_H _) fun ct => ?_
          split_ifs
          · exact calls_add (calls_own _) fun _ => calls_pure _
          · exact calls_pure _
        · exact calls_pure _
      · exact calls_pure _
    · exact calls_pure _
  | sign u sd sig =>
    simp only [Open.step]
    rcases s with ⟨o, other⟩
    rcases other with _ | ⟨k, _ | c⟩
    · exact calls_pure _
    · exact calls_pure _
    · simp only
      split_ifs
      · refine hK (m := ℓ.n * 1 + (16 * ℓ.K + (3 * (ℓ.K + 4) + 6 + (1 + (ℓ.K * 1 + 0)))))
          (calls_add (calls_each fun j => ?_) fun o => ?_) (by unfold work; ring_nf; omega)
        · split_ifs
          · exact calls_H _
          · exact calls_pure _
        · split_ifs
          · refine calls_add (calls_picks g _ calls_fips _ _) fun p => calls_add (calls_values g a k) fun v =>
              calls_add (calls_own _) fun R => calls_add (calls_each fun m => ?_) fun r => calls_pure _
            cases p m
            · exact calls_pure _
            · exact Law.calls_map.2 (calls_H _)
          · exact calls_pure _
      · exact calls_pure _
end Rime.Sess
