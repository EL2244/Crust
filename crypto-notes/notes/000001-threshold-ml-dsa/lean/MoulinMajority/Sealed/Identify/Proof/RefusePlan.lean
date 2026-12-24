import MoulinMajority.Sealed.Identify.Refusals
import MoulinMajority.Sealed.Identify.Proof.BatchPlan
/-! # The steps of the bound on refusals -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V α : Type} {D : Form G V}

/-- The word that holds the public parts of the commitments. -/
def wordOf (d : Transcript G) : Vals := (d.reply (if d.task.slots = 0 then 4 else 7)).word
/-- The public part of the commitment of attempt τ. -/
def imageBy (t : Task G) (word : Vals) (told : ℕ → Option (ℕ → Fp)) (τ : ℕ) (A : Mat) : Vec 6 Fq :=
  fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t ((told τ).getD 0) 0) k
/-- On the values x and the public part W, attempt τ has no pick or is refused. -/
def refuseCode (t : Task G) (key : KeyInfo) (x : OutputShares) (W : Mat → Vec 6 Fq) (τ : ℕ) (m : Bytes) : X Prop := do
  let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) m
  let y := both (fun k => (x (.nonce τ) k).2) + ((0, W A) : Both Fq)
  let some p ← pickOffset t.row hash A mu (enc' 14 (A.app y.1 + y.2)) | pure True
  pure ¬ (∑ j ∈ range 120 with Admitted t.row (testShare t (masked x) p.c τ x) j, (x (.noise τ) (1 + j)).1) = 1
def AllRefuse (g : Oracles) (z : GameState G) (tag : Dig → Dig → Prop) (m : Bytes) (k : ℕ) : Prop :=
  k ≤ #{I ∈ (z.1.runs.filterMap (·.transcript.sid)).toFinset | Tagged tag z.1 I} ∧ ∀ I, Tagged tag z.1 I → ∃ d h o S key K τ, d.sid = some I ∧ SitsAt z d h o ∧
    d.task = .batch S key K ∧ (∃ j, (j, key) ∈ z.2.reports) ∧ (List.range 32).find? (toldOf d · ≠ none) = some τ ∧
    fixed g (refuseCode d.task key (secretOf d.task.signers d.task.f o) (imageBy d.task (wordOf d) (toldOf d) τ) τ m) = .pure True
def RefuseBelow : Prop := ∀ (G : Setup) (α : Type) (last : α → GameState G → X Bool) (A : Adversary G α) (tag : ℕ → Dig → Dig → Prop) m n k j N r, G.Ok → j ≤ k →
  Law.Calls (fun _ => true) (A ()) N → Law.Calls startsKey (A ()) r →
  (∀ g a z, fixed g (last a z) true ≠ 0 → ∃ I ∈ powersetCard k (range n), ∀ J ∈ powersetCard j I, AllRefuse g z (fun rid s => ∃ i ∈ J, tag i rid s) m j) →
  (gameOn last).chance A ≤ refuseBound G n k j N r
/-- The word in the transcript of the least honest signer. -/
def wordAt (q : Party G → Desk G V) (t : Task G) (c : Party G → ℕ) : Vals :=
  ((honest t.signers).head?.bind (early' q c)).elim 0 fun b => wordOf b.transcript
def Outcome.spurns (q : Party G → Desk G V) (m : Bytes) : Outcome G → X Prop
  | .load .. => pure False
  | .phase t c p .. => (firstLive q t c).elim (pure False) fun τ => refuseCode t p.key (whole q t c) (imageBy t (wordAt q t c) (toldAt q t c) τ) τ m
def Outcome.Marks (pub : List KeyInfo) (q : Party G → Desk G V) (u : Task G) (rid salt : Dig) : Outcome G → Prop
  | .load .. => False
  | .phase t c p .. => t = u ∧ (∃ S K, t = .batch S p.key K) ∧ Stands pub q t c ∧
      ∀ j ∈ t.signers \ G.corrupt, ∀ a ∈ (q j).procs (c j), a.rid = rid ∧ (a.past.getLastD {}).sid = salt
def spurned {n : ℕ} (s : Salts n) (m : Bytes) (k : ℕ) : Goal (layered D) (Logged G × Asked) := fun y g => let q (i : Party G) := (g.state i).2
  (fun l : List (Outcome G × Prop) => Budget g.log ∧ (y.2.map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (u : ℕ → Task G) (rid : ℕ → Dig),
    Set.InjOn (fun i => (u i, rid i)) I ∧ ∀ i ∈ I, (i, rid i) ∈ y.2 ∧ ∃ x ∈ l, x.2 ∧ Outcome.Marks g.log.pub.1 q (u i) (rid i) (s.at i (rid i)) x.1) <$>
  (y.1.1.2.mapM fun e : Outcome G => (e, ·) <$> Outcome.spurns q m e).via fun z => .ask (.inl z) .ret
def Spurns : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n s m k M (v : Gains), G.Ok → Reads D dec → Grows v →
  v.Bounds Threshold.Move.isOracle (B.salted dec n s) → Common.Sends Threshold.Move.isOracle (B.salted dec n s) M →
  advOf (fun y => refusals m k y.1) (B.salted dec n s) ≤ advOf (spurned s m k) (B.salted dec n s) + (v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512))
def CarriesRefuse : Prop := RefuseBelow → ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n s m k j q n₀ M₀ S₀ r M, G.Ok → j ≤ k →
  Room D.driver n₀ M₀ S₀ M → Law.Calls startsKey D.driver r → Reported D →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.salted dec n s z) q) → Common.Sends Threshold.Move.isOracle (B.salted dec n s) M → let c := n₀ + own G M
  advOf (spurned s m k) (B.salted dec n s) ≤ refuseBound G (n - 1) k j (q + c + moves M₀ M) r + strays dec B n s + addedTerm (.counted q) G c M
end MoulinMajority.Sealed.Identify
