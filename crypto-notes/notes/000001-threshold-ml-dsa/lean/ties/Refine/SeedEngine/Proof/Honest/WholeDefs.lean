import Refine.SeedEngine.Statement.HonestRun
import Refine.SeedEngine.Proof.Honest.Round
import Refine.SeedEngine.Proof.Honest.Pads
import Refine.SeedEngine.Proof.Honest.Terms
import Refine.SeedEngine.Proof.Honest.Check
/-! # What holds of all targets in an honest run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable (P : Plan) (T : Table)

/-- τ comes from batch and l levels on the values v. -/
def Hist {R : Type} [CommRing R] (C : Checks R) (f : Folds) (v : Mem) (l : ℕ) (τ : Side R) : Prop :=
  ∃ (t : ℕ → Tape) (i j : ℕ → ℕ) (σ : ℕ → Side R), Side.batch C P f v (t 0) (i 0) = some (σ 0, j 0) ∧
    (∀ n < l, (σ n).fold C P f v n (t (n + 1)) (i (n + 1)) = some (some (σ (n + 1)), j (n + 1))) ∧ σ l = τ
/-- The claims σ are tracked after l levels, and Open has shown its value if its round is over. -/
def TrIn {R : Type} [CommRing R] (C : Checks R) (pt slot : ℕ → R) (f : Folds) (l done : ℕ) (σ : ℕ → Side R) : Prop :=
  ∃ τ, Tracks C pt slot P f (preparers P) l σ τ T.mem ∧ Hist P C f T.mem l τ ∧
    ∀ a ∈ f.last, (step P a.2.val).round.val ≤ done → shownAt P T.mem a.2.val = τ.left C T.mem
/-- The levels that are over after round done. -/
def level (f : Folds) (done : ℕ) : ℕ := min (done - P.weighed.val) f.blocks.val.length
def Tr (f : Folds) (done : ℕ) (cl : ℕ → Claimed) : Prop :=
  if f.ring = .K then ∃ σ, (∀ j ∈ members (preparers P), cl j = .k (σ j)) ∧
    TrIn P T checkK (pointE (deg P)) (slotE P.terms) f (level P f done) done σ
  else ∃ σ, (∀ j ∈ members (preparers P), cl j = .f (σ j)) ∧ TrIn P T checkF pointF slotF f (level P f done) done σ
def Tracked (x : ℕ → Party) (done : ℕ) : Prop := P.weighed.val ≤ done ∧ ∃ cl : ℕ → ℕ → Claimed,
  (∀ j ∈ members (preparers P), (x j).claims = (List.range P.folds.val.length).map (cl · j)) ∧
  ∀ i < P.folds.val.length, Tr P T P.folds.val[i]! done (cl i)
structure Inv (x : ℕ → Party) (c : Coordinator) (done : ℕ) : Prop where
  state : ∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).me = j ∧ (x j).done = done ∧ (x j).g = c.g
  next : c.next = some (done + 1)
  rid : ∃ id, ∀ j ∈ allTargets P, (x j).rid = id
  coins : ∃ o, ∀ j ∈ members (preparers P), (x j).coins = o
  weights : ∃ w, ∀ j ∈ members (preparers P), ∀ y ∈ (x j).link, y.weights = w
  claims : (∀ j ∈ members (preparers P), (x j).claims = []) ∨ Tracked P T x done
/-- What holder j has handed in for the claim cl before the message after round done. -/
def HandsIn (f : Folds) (done j : ℕ) (x : Mem) (cl : Claimed) : Prop :=
  let l := done - P.weighed.val
  GroupsThere P f x l ∧
  (l < f.levels.val.length → P.parties.wide.val.testBit j → x.handed (nats f.levels.val)[l]! = values P f x l cl) ∧
  ∀ a ∈ f.last, (step P a.2.val).round.val = done + 1 → Sends (step P a.2.val) j → x.handed a.2.val = left P x cl
def Hands (z : ℕ → Party) (done : ℕ) : Prop := ∀ j ∈ members (preparers P), ∀ i < P.folds.val.length, ∀ cl,
  (z j).claims[i]? = some cl → HandsIn P P.folds.val[i]! done j (z j).mem cl
/-- A round that has gone through, from the prepared states z to the memories y. -/
structure Through (aes : Cipher) (k : ℕ → keys.Keys) (done : ℕ) (g : Bytes) (z x' : ℕ → Party) (m reply : ℕ → Bytes) (y : ℕ → Mem) : Prop where
  sending : Sending aes P k (done + 1) g z x' m
  round : done + 1 ≤ rounds P
  answer : ∃ u c, coordinate P ⟨g, some (done + 1), u⟩ ((allTargets P).map m) = (.ok ((allTargets P).map reply), c)
  before : ∀ j ∈ allTargets P, T.Covers j (z j).mem
  after : ∀ j ∈ allTargets P, T.Covers j (y j) ∧ y j = (x' j).afterReply (reply j) ∧
    ∀ i < (places P (done + 1)).length, (x' j).openedAt (reply j) i ≠ none

theorem target_of {P : Plan} {j : ℕ} (h : j ∈ members (preparers P)) : j ∈ allTargets P := by
  rw [← listed_toFinset, List.mem_toFinset, mem_listed] at h
  exact mem_listed.2 ⟨h.1, by simp [Nat.testBit_or, h.2]⟩

end Refine.SeedEngine.Batch.Proof.Whole
