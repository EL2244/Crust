import Refine.Seed.Witness.Rounds
import Refine.Seed.Proof.BatchTop

/-! # An adversary that delivers, in the game of the keys

The adversary hands each party the code's replies of the round before, ten times, and then asks the chain to fix the root
of keys that the last replies sign. This file holds the adversary, the batch that a draw gives in closed form, and what
must not fail. -/

noncomputable section
namespace Refine.Seed.Witness.PlayBatch

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Member Step Post Part parts)
open Session (parties)
open SessionTop (Block)
open Goes (stepAt)

variable {st : setup.Setup} {G : BatchTop.Given st}

/-! ## The adversary -/

/-- Bytes as a slice, if they fit in memory. -/
def sliceOf (l : List ℕ) : Slice U8 :=
  if h : l.length ≤ Usize.max then .from (Rust.unbytes (l.map (Fin.ofNat 256))) (by simpa using h) else .from [] (by simp)
/-- The bytes of a reply, or nothing. -/
def bytesIn : Option Answer → List ℕ
  | some (.inl b) => if ∀ x ∈ b, x < 256 then b else []
  | _ => []
variable (G) in
/-- Each party in l takes its delivery of the replies bs. -/
def turn (bs : List (List ℕ)) : List F → Adversary G (List (List ℕ))
  | [] => pure []
  | j :: l => do
    let o : Option Answer ← call (R := CCall.Reply) (CCall.round (G := G) j (sliceOf (Log.delivered bs j.val)))
    let r ← turn bs l
    pure (bytesIn o :: r)
variable (G) in
/-- The replies after k rounds. -/
def turns : ℕ → Adversary G (List (List ℕ))
  | 0 => pure []
  | k + 1 => turns k >>= fun bs => turn G bs (parties st)
variable (st) in
/-- The signatures in the replies of the parties 1 to T. -/
def proofIn (bs : List (List ℕ)) : List ℕ :=
  (List.range st.t.val).flatMap fun i => (i + 1) :: ((bs.getD i []).drop 58).take 3309
variable (G) in
/-- A root of keys that gives the root in party 1's reply, picked by choice. The call fix reads it through rootOf alone
(fix_root), and the root of the batch's keys, which follows from the replies, is one. -/
def rootIn (bs : List (List ℕ)) : Dig := epsilon fun k => rootOf G k = Session.digIn (bs.getD 0 []) 6
variable (G) in
/-- Ten rounds, and then the call fix. The output is the last replies. -/
def deliverer : Adversary G (List (List ℕ)) := turns G 10 >>= fun bs => (fun _ => bs) <$>
  call (R := CCall.Reply) (CCall.fix (G := G) (rootIn G bs) (sliceOf (proofIn st bs)))

/-! ## The batch of a draw -/

def goesOn (y : Y G) (J : F → Option (Block 1568)) : Goes F (τ G) :=
  ⟨(host y).plan, (host y).tables (0, G.first) J, 0, G.first, (host y).env, G.tail, (host y).plan.slice⟩
/-- The first batch, when each post reaches each member. -/
def goes (y : Y G) : Goes F (τ G) := goesOn y ((goesOn y fun _ => none).on (goesOn y fun _ => none).ek)
/-- What the bytes of a post read of the state after k rounds. -/
def σ (y : Y G) (k : ℕ) : Member F (τ G) :=
  { out := G.first, last := if k = 0 then none else some (stepAt (k - 1))
    squares := if 6 ≤ k then some (goes y).y else none, went := 7 ≤ k }
/-- The part that i deals to l. -/
def dealt (y : Y G) (i l : F) : Option (Part F (τ G)) := ((goes y).postAt 1 i).2.2.1 l
/-- Two parts of the dealings with one ciphertext are one part. -/
def Distinct (y : Y G) : Prop := ∀ i ∈ committee st, ∀ i' ∈ committee st, ∀ l l', ∀ p ∈ dealt y i l, ∀ p' ∈ dealt y i' l',
  p.1 = p'.1 → p = p'
/-- What may fail by chance does not: ML-DSA makes the keys for the phase and the 10n signatures, ML-KEM decapsulates each
ciphertext of the dealings and gives no ciphertext twice, and some view gets a key. -/
structure Lucky (z : CDraws G) : Prop where
  keyed : Keyed G (keysOf G z.2.1)
  signs : ∀ k < 10, ∀ j ∈ committee st, (signWith G z.2.1
    (toSign z.1.2.2.1 z.2.2.1 z.2.2.2 [] (σ z.1 k) j (σ z.1 (k + 1)) ((goes z.1).postAt k j))).isSome
  exact : (goes z.1).Exact
  distinct : Distinct z.1
  some : ranks (st := st) (goes z.1).y ≠ []
variable (G) in
/-- Each signature passes under its signer's key, and those of lasting keys have 3,309 bytes. -/
def Passes : Prop :=
  (∀ s c m r, ∀ x ∈ G.base.S.sign (G.lasting s).1 c m r, x.length = 3309 ∧ G.base.S.verify (G.lasting s).2 c m x) ∧
  ∀ s, ∀ a ∈ G.base.S.phasePair s, ∃ v ∈ G.base.S.phaseKey a.2, ∀ c m r, ∀ x ∈ G.base.S.sign a.1 c m r,
    G.base.S.verify v c m x
/-- The keys are out: their root is final with at most f parties left out or corrupt, the game holds the batch's values
for its challenger, some view has a key, each last reply holds its party's signature on the root, and each member of the
code holds the keys of the batch. -/
def Out (bs : List (List ℕ)) (z : CDraws G) (W : World G) : Prop :=
  ((goes z.1).root, true) ∈ W.ghost.σ.fixed ∧ W.ghost.σ.secret = some (some ((goes z.1).values 0)) ∧
  ranks (st := st) (goes z.1).y ≠ [] ∧
  (∀ a < st.n.val, Log.signedBy (testing G z.2.2.1).S.toCalls (lastingRing st (keysOf G z.2.1)) (a + 1) Log.context
    (Log.bytesOf (Log.idOf (testing G z.2.2.1).S.toCalls (dig st.sid) (a + 1) 27 (Log.bytesOf (goes z.1).root) []))
    (((bs.getD a []).drop 58).take 3309)) ∧
  ∀ j ∈ committee st, ∃ r ∈ W.code j, r.last = some .Show ∧ ∃ k ∈ r.keys, KeysAre G.base st (ground G)
    { out := ∅, squares := some (goes z.1).y, digits := some (goes z.1).ω, opened := some (goes z.1).opened } k

end Refine.Seed.Witness.PlayBatch
