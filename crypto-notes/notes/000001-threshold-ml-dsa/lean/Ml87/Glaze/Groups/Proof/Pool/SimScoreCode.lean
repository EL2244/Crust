import Ml87.Glaze.Groups.Proof.Pool.SimFrameStep
import Ml87.Glaze.Groups.Proof.Pool.SimFrameTill
import Ml87.Glaze.Groups.Proof.Pool.SimAnswerSums
import Ml87.Glaze.Centred.Game.Proof.Pool.SimScoreHosts
import Ml87.Glaze.Centred.Game.Proof.Pool.SimCommit
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimScoreCode` for keys on small groups.
/-! # The steps of a block as reads of oracles and work on secrets -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
export Glaze.Game.Hybrid.Scoring (grows_trans ro_grows replay Sure Sure.pure Sure.bind Sure.map Sure.each coupled_self coupled_loop given_map law_cell)
export Glaze.Game.Hybrid (coupled_each_with)
variable {Γ : Setting} (k : Public) (S : Finset (Party Γ.ρ)) (B : Order Γ) (id : Sid) (b : ℕ)

abbrev Reads (Γ : Setting) := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)
def hashing (x : Bytes) : Reads Γ Out := call (R := Hashes Γ) (.inl x)
def reading (z : Ora Γ) : Reads Γ z.Ans := call (R := Hashes Γ) (.inr z)
/-- A call of an oracle as an operation. -/
def asOp : (y : Bytes ⊕ Ora Γ) → Code Γ (Hashes Γ y) | .inl x => op (.hash x) | .inr z => op (.ora z)
theorem sure_hashing (x : Bytes) : Sure (hashing (Γ := Γ) x) := ⟨fun _ => trivial⟩
theorem sure_reading (z : Ora Γ) : Sure (reading z) := ⟨fun _ => trivial⟩
theorem sure_members {α : Type} (d : α) (z : Party Γ.ρ → Reads Γ α) (h : ∀ j, Sure (z j)) : Sure (forMembers S d z) :=
  .each fun j => by split <;> [exact h j; exact .pure _]
theorem via_hashing (x : Bytes) : (hashing (Γ := Γ) x).via asOp = op (.hash x) := via_call ..
theorem via_reading (z : Ora Γ) : (reading z).via (α := no_index _) asOp = op (.ora z) := via_call ..
theorem via_members {α : Type} (d : α) (z : Party Γ.ρ → Reads Γ α) :
    (forMembers S d z).via asOp = forMembers S d fun j => (z j).via asOp := by
  simp only [forMembers, via_each, via_ite, via_pure]
theorem sure_climb : ∀ d p x s, Sure (HashTree.climb (fun l r => reading (Γ := Γ) (.sumTree l r)) d p x s)
  | 0, _, _, _ | _ + 1, _, _, [] => .pure _
  | d + 1, p, x, y :: s => .bind (sure_climb d _ x s) fun z => by
    cases z
    · exact .pure _
    · exact .map _ (by split <;> exact sure_reading _)
theorem via_climb : ∀ d p x s, (HashTree.climb (fun l r => reading (Γ := Γ) (.sumTree l r)) d p x s).via asOp =
    HashTree.climb (fun l r => op (.ora (.sumTree l r))) d p x s
  | 0, _, _, _ | _ + 1, _, _, [] => rfl
  | d + 1, p, x, y :: s => by
    simp only [HashTree.climb, via_bind, via_climb d]
    refine congrArg _ (funext fun z => ?_)
    cases z
    · rfl
    · simp only [Option.elim_some, via_map, via_ite, via_reading]

/-! ## Reveal -/
def binding (tag : Dig) (M : Bytes) (e : Dig) : Reads Γ (Bytes × Dig) := do
  let mu ← digest hashing k.pk M; (mu, ·) <$> reading (.content id tag b S mu e)
theorem sure_binding (tag M e) : Sure (binding k S id b tag M e) :=
  .bind (.bind (sure_hashing _) fun _ => .bind (sure_hashing _) fun _ => .pure _) fun _ => .map _ (sure_reading _)

/-! ## Score -/
/-- The challenge of one attempt, and its score. -/
def pick (x : Dig) : Reads Γ Chal := sampleInBall <$> hashing (List.ofFn x)
def pass (picks : Block Γ Dig) (n : ℕ) : Code Γ (Option (Dig × Chal) × Score) := do
  let c ← (pick (picks n)).via asOp
  if Fit c then (some (picks n, c), ·) <$> op (.score id S B (B.number b n) c) else pure (none, 0)
/-- What the step says and keeps. -/
def closing (l : Ledger Γ) (p : Held Γ) (v : View) {K : ℕ} (r : Fin K → Option (Dig × Chal) × Score) : Said Γ × Ledger Γ :=
  (.scores (padWith 0 fun n => (r n).2), l.staged id p b (.scored v (padWith none fun n => (r n).1) (padWith 0 fun n => (r n).2)))

/-! ## Prove -/
/-- The digest that the opening gives, and the pick. -/
def opening (mu : Bytes) (n : ℕ) (sum : Pad 11) (path : List Dig) (seeds : Party Γ.ρ → B32) : Reads Γ (Option Dig × Option Dig) := do
  let cms ← forMembers S 0 fun j => reading (.padCommit id j b (seeds j))
  let list ← reading (.padsListed (onSet S cms))
  let root ← HashTree.climb (fun l r => reading (.sumTree l r)) B.depth n (← reading (.sumLeaf id b n sum)) path
  let e ← root.elim (pure none) fun root => some <$> reading (.bound list root)
  let pads ← forMembers S 0 fun j => reading (.cellPad id j b (seeds j) n)
  let x := sum - ∑ j ∈ S, pads j
  let y ← each 1024 fun j => hashing (mu ++ w1Encode (B.rules.high k x j))
  let c ← challenges (fun ct => hashing (List.ofFn ct)) y
  pure (e, (B.rules.pick k x c).map fun j => seedOf (y j))
theorem sure_opening (mu n sum path seeds) : Sure (opening k S B id b mu n sum path seeds) :=
  .bind (sure_members S _ _ fun _ => sure_reading _) fun _ => .bind (sure_reading _) fun _ => .bind (sure_reading _) fun _ =>
    .bind (sure_climb ..) fun r => .bind (by cases r <;> [exact .pure _; exact .map _ (sure_reading _)]) fun _ =>
    .bind (sure_members S _ _ fun _ => sure_reading _) fun _ => .bind (.each fun _ => sure_hashing _) fun _ =>
    .bind (.each fun _ => .map _ (sure_hashing _)) fun _ => .pure _

variable {S B id b} (i : Party Γ.ρ) (run : ℕ) {l : Ledger Γ} {p : Held Γ}
theorem control_reveal {M} (e) (h : l.pools id = some p) (hM : l.approved run = some M) (hb : p.stage b = .committed) :
    control k i run (.inr (.reveal id b e)) l = (binding k p.set id b (p.tag.getD 0) M e).via asOp >>= fun r =>
      (fun sd => (.seed sd, l.staged id p b (.bound ⟨M, r.1, e, r.2, sd⟩))) <$> op (.open id b M e) := by
  simp only [control, h, hM, hb, if_true, binding, via_bind, via_map, via_digest', via_hashing, via_reading, bind_assoc, bind_map_left, bind_pure_comp]
theorem control_bound {v} (picks) (h : l.pools id = some p) (hb : p.stage b = .bound v) :
    control k i run (.inr (.score id b picks)) l = closing id b l p v <$> each p.order.K fun n => pass p.set p.order id b picks n := by
  simp only [control, h, hb, pass, pick, via_map, via_hashing, bind_map_left, bind_pure_comp]
  rfl
theorem control_idle (picks) (h : ∀ p ∈ l.pools id, ∀ v, p.stage b ≠ .bound v) :
    control k i run (.inr (.score id b picks)) l = pure (.refused, l) := by
  simp only [control]
  split
  · rename_i p e
    split
    · rename_i v e'; exact absurd e' (h p e v)
    · rfl
  · rfl
theorem control_scored {v kept o n} (sum path seeds os) (h : l.pools id = some p) (hb : p.stage b = .scored v kept o) (hn : n < p.order.K) :
    control k i run (.inr (.prove id b n sum path seeds os)) l = (opening k p.set p.order id b v.mu n sum path seeds).via asOp >>= fun r =>
      (kept n).elim (pure (.refused, l.staged id p b .used)) fun x =>
        if r.1 = some v.e ∧ seeds i = v.seed ∧ os i = o n ∧ p.order.line.InWindow (∑ j ∈ p.set, os j) ∧ r.2 = some x.1 then
          (·.elim (.refused, l.staged id p b .used) fun ℓ => (.proved ℓ, l.staged id p b (.proved v.ct n x os ℓ))) <$>
            op (.prove id (p.order.number b n) v.ct x (o n))
        else pure (.refused, l.staged id p b .used) := by
  simp only [control, h, hb, if_pos hn, opening, rebound, steer, challenges, via_bind, via_members, via_each, via_map, via_hashing, via_reading, via_climb,
    via_pure, bind_assoc, pure_bind]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun r => ?_))))
  cases r <;> simp only [Option.elim_none, Option.elim_some, via_pure, via_map, via_reading]

end Glaze.Game.Joined.Hybrid
