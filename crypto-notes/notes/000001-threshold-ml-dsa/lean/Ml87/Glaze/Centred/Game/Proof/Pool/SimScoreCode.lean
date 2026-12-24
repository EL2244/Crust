import Ml87.Glaze.Centred.Game.Proof.Pool.SimScoreTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimScoreCode` at the constants of ML-DSA-87.
/-! # The step Score as reads of oracles and one score for each attempt -/
noncomputable section
namespace Glaze.Game.Hybrid.Scoring
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (k : Public) (S : Finset (Party Γ.ρ)) (B : Order Γ) (id : B32) (b : ℕ) (v : View Γ) (seeds : Party Γ.ρ → B32)

abbrev Reads (Γ : Setting) := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)
def hashing (x : Bytes) : Reads Γ Out := call (R := Hashes Γ) (.inl x)
def reading (z : Ora Γ) : Reads Γ z.Ans := call (R := Hashes Γ) (.inr z)
/-- A call of an oracle as an operation. -/
def asOp : (y : Bytes ⊕ Ora Γ) → Code Γ (Hashes Γ y) | .inl x => op (.hash x) | .inr z => op (.ora z)
/-- The check of the seeds, and the digest of the message. -/
def first : Reads Γ (Option Bytes) := do
  let cms ← forMembers S 0 fun j => reading (.padCommit id j b (seeds j))
  if ∀ j ∈ S, cms j = v.cms j then some <$> digest hashing k.pk v.msg else pure none
/-- The challenge of one attempt. -/
def pick (mu : Bytes) (n : ℕ) : Reads Γ (Option Chal) := do
  let pads ← forMembers S 0 fun j => reading (.cellPad id j b (seeds j) n)
  let x := v.sums n - ∑ j ∈ S, trim B.rules.ten (pads j)
  let y ← each 64 fun j => hashing (mu ++ w1Encode (B.rules.high k x j))
  let c ← challenges (fun ct => hashing (List.ofFn ct)) y
  pure ((B.rules.pick k x c).map c)
def pass (mu : Bytes) (n : ℕ) : Code Γ (Option Chal × Score) := do
  let c ← (pick k S B id b v seeds mu n).via asOp
  (c, ·) <$> c.elim (pure 0) fun c => op (.score id S B (B.number b n) c)
def scoring : Code Γ (Option (Fin B.K → Option Chal × Score)) := do
  (← (first k S id b v seeds).via asOp).elim (pure none) fun mu => some <$> each B.K fun n => pass k S B id b v seeds mu n
/-- What the step says and keeps. -/
def closing (l : Ledger Γ) (p : Held Γ) (ct : Dig) {K : ℕ} (r : Option (Fin K → Option Chal × Score)) : Said Γ × Ledger Γ :=
  r.elim (.refused, l) fun r => 
    (.scores (padWith 0 fun n => (r n).2), l.staged id p b (.scored ct (padWith none fun n => (r n).1) (padWith 0 fun n => (r n).2)))

theorem sure_hashing (x : Bytes) : Sure (hashing (Γ := Γ) x) := ⟨fun _ => trivial⟩
theorem sure_members {α : Type} (d : α) (z : Party Γ.ρ → Reads Γ α) (h : ∀ j, Sure (z j)) : Sure (forMembers S d z) :=
  .each fun j => by split <;> [exact h j; exact .pure _]
theorem sure_first : Sure (first k S id b v seeds) := by
  refine .bind (sure_members S _ _ fun _ => ⟨fun _ => trivial⟩) fun _ => ?_
  split
  · exact .map _ (.bind (sure_hashing _) fun _ => .bind (sure_hashing _) fun _ => .pure _)
  · exact .pure _
theorem sure_pick (mu n) : Sure (pick k S B id b v seeds mu n) :=
  .bind (sure_members S _ _ fun _ => ⟨fun _ => trivial⟩) fun _ => .bind (.each fun _ => sure_hashing _) fun _ =>
    .bind (.each fun _ => .map _ (sure_hashing _)) fun _ => .pure _
theorem via_hashing (x : Bytes) : (hashing (Γ := Γ) x).via asOp = op (.hash x) := via_call ..
theorem via_members {α : Type} (d : α) (z : Party Γ.ρ → Reads Γ α) :
    (forMembers S d z).via asOp = forMembers S d fun j => (z j).via asOp := by
  simp only [forMembers, via_each, via_ite, via_pure]
variable {id b} (i : Party Γ.ρ) (run : ℕ) {l : Ledger Γ}
theorem control_bound {p : Held Γ} {v ct} (h : l.pools id = some p) (hb : p.stage b = .bound v ct) :
    control k i run (.inr (.score id b seeds)) l = closing id b l p ct <$> scoring k p.set p.order id b v seeds := by
  simp only [control, h, hb, scoring, first, via_bind, via_members, via_ite, via_map, via_digest', via_hashing, via_pure,
    map_bind, bind_assoc]
  refine congrArg _ (funext fun cms => ?_)
  split
  · simp only [bind_map_left, Option.elim_some, Functor.map_map]
    refine congrArg _ (funext fun mu => ?_)
    rw [← bind_pure_comp]
    congr 2
    funext n
    simp only [pass, pick, steer, challenges, via_bind, via_members, via_each, via_map, via_hashing, via_pure, bind_assoc]
    rfl
  · rfl
theorem control_idle (h : ∀ p ∈ l.pools id, ∀ v ct, p.stage b ≠ .bound v ct) :
    control k i run (.inr (.score id b seeds)) l = pure (.refused, l) := by
  simp only [control]
  split
  · rename_i p e
    split
    · rename_i v ct e'; exact absurd e' (h p e v ct)
    · rfl
  · rfl

end Glaze.Game.Hybrid.Scoring
