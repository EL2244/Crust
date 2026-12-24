import Refine.Glaze.Statement.Calls
import Glaze.Statement.Verifiers
/-! # What the calls give to the lemmas of Glaze

The lemmas on masks and totals take rules of the protocol as premises on abstract scenes. The claims here show these rules
of the translated signer: single use, the checks before a response, and the form of the response. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)
open _root_.Glaze (Scene padOf Masks Fits)

/-- A call and its outcome. -/
abbrev Event := Call × Except Abort Bytes
/-- The signer after these events, oldest first, from Signer::new. -/
inductive After [Ext] (g : session.Group) (K : session.Key) : List Event → session.Signer → Prop
  | new {s} : session.Signer.new ⟨g⟩ K = .ok s → After g K [] s
  | step {h s a r s'} : After g K h s → a.Ok → Ask.run s a = .ok (r, s') → After g K (h ++ [(a.call, r)]) s'

/-- The block that a request names. -/
def blockIn (msg : Bytes) : ℕ := number ((msg.drop 32).take 2)
/-- The step and the block that an event served, if it gave a reply. -/
def served : Event → Option (ℕ × ℕ)
  | (.echo _, .ok _) => some (2, 0)
  | (.toss _, .ok _) => some (3, 0)
  | (.link _, .ok _) => some (4, 0)
  | (.check _ _, .ok _) => some (5, 0)
  | (.settle _, .ok _) => some (6, 0)
  | (.ready _, .ok _) => some (7, 0)
  | (.commit m _, .ok _) => some (8, blockIn m)
  | (.reveal m _, .ok _) => some (9, blockIn m)
  | (.score m _, .ok _) => some (10, blockIn m)
  | (.prove m _, .ok _) => some (11, blockIn m)
  | (.answer m, .ok _) => some (12, blockIn m)
  | _ => none
def Started : Event → Prop | (.start _ _, .ok _) => True | _ => False
def Coined : Event → Prop | (.takeCoins _, _) => True | _ => False
/-- The pool id that an event started. -/
def poolIn : Event → Option Bytes | (.start m _, .ok _) => some (m.take 32) | _ => none
/-- Step i on block b may follow these served steps: the steps of the pool in turn, then those of the block in turn. -/
def InTurn (before : List (ℕ × ℕ)) (x : ℕ × ℕ) : Prop :=
  x ∉ before ∧ ∀ i, 2 ≤ i → i < x.1 → (i, if i ≤ 7 then 0 else x.2) ∈ before

/-- **Single use.** After a pool starts and until the next one does, each step of the pool, and each step of a block, gives
at most one reply, and only after all steps before it have replied. No step replies before a pool has started. One delivery
of coins starts at most one pool, which holds just these coins, for the pool id, set and party that they name. That id
differs from the id of the pool before. An older id can return if the host delivers coins for it again. -/
def Once : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ h s, After g K h s →
  (∀ h₁ h₂ e h₃, h = h₁ ++ h₂ ++ e :: h₃ → (h₁ = [] ∨ ∃ x ∈ h₁.getLast?, Started x) → (∀ x ∈ h₂, ¬ Started x) →
    ∀ x ∈ served e, h₁ ≠ [] ∧ InTurn (h₂.filterMap served) x) ∧
  (∀ h₁ e, h = h₁ ++ [e] → Started e → ∃ h₀ c r h₂, h₁ = h₀ ++ (.takeCoins c, r) :: h₂ ∧ (∀ x ∈ h₂, ¬ Started x ∧ ¬ Coined x) ∧
    ∃ p ∈ (signerOf s).pool, p.coins = c.shares ∧ p.id = c.pool ∧ p.set = c.set ∧ c.party = (keyOf K).id ∧
      poolIn e = some c.pool ∧ (h₁.filterMap poolIn).getLast? ≠ some c.pool)

/-- A run of calls from a signer on, oldest first. -/
inductive Goes [Ext] : session.Signer → List Event → session.Signer → Prop
  | done {s} : Goes s [] s
  | step {s a r s₁ h s₂} : a.Ok → Ask.run s a = .ok (r, s₁) → Goes s₁ h s₂ → Goes s ((a.call, r) :: h) s₂
/-- The event uses block b up: Prove past its first tests, refused, Answer on a proved block with any outcome, or retire. -/
def Uses (Γ : Setting) (σ : Signer) (b : ℕ) : Event → Prop
  | (.prove m _, .error _) => ∃ p ∈ σ.pool, ∃ x, p.called Γ m = .ok (b, x)
  | (.answer m, _) => ∃ p ∈ σ.pool, 34 ≤ m.length ∧ m.take 32 = p.id ∧ blockIn m = b ∧ b < p.blocks ∧
      ∃ y l bd k sent, p.state[b]! = .proved y l bd k sent
  | (.retire b', .ok _) => b' = b
  | _ => False
/-- **Refusals count too.** Until the next pool starts, a block that was used up gives no reply, and after a failed MAC check
no step replies. -/
def Spent : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ s e h s', Reached g K s → Goes s (e :: h) s' → (∀ x ∈ h, ¬ Started x) →
  (∀ b, Uses (setting g) (signerOf s) b e → ∀ x ∈ h, ∀ i, 8 ≤ i → served x ≠ some (i, b)) ∧
  ∀ m, e = (.ready m, .error .nobody) → ∀ x ∈ h, served x = none

/-- The pool is for the set of the key, which has the row's number of signers in order, with the party at its place. -/
def Pool.Seated (Γ : Setting) (κ : Key) (p : Pool) : Prop :=
  p.set = κ.set ∧ p.set.length = Γ.signers ∧ p.set.Pairwise (· < ·) ∧ p.place < p.set.length ∧ p.set[p.place]! = κ.id

/-- What a signer holds when it is asked to answer: the pool, its toss, the proved block and the replies of the others. -/
structure Asked where
  p : Pool
  t : Toss
  (b k : ℕ)
  y : List R
  links : Four
  bd : Bound
  sent : List F
  pick : Pick
  replies : List Bytes

namespace Asked
variable (O : Outside) (Γ : Setting) (κ : Key) (A : Asked)
/-- The number of the attempt in the pool. -/
def attempt : ℕ := A.b * Γ.perBlock + A.k
/-- A is read off the state σ and the request msg. -/
def At (σ : Signer) (msg : Bytes) : Prop :=
  σ.pool = some A.p ∧ A.p.toss = some A.t ∧ A.b = blockIn msg ∧ A.p.state[A.b]! = .proved A.y A.links A.bd A.k A.sent ∧
  A.bd.picks[A.k]! = some A.pick ∧ A.p.replies.all (msg.drop 34) = .ok A.replies
/-- The request names the pool, which is seated. -/
def Seated (msg : Bytes) : Prop := msg.take 32 = A.p.id ∧ A.p.Seated Γ κ
/-- The reply at place l, read. -/
def proved (l : ℕ) : Option Pool.Proved :=
  ((Pool.readProved Γ (depth (A.p.blocks + A.p.blocks * Γ.perBlock))).all A.replies[l]!).toOption
/-- The share of the link at place l: the own one, or the one in the reply. -/
def share (l : ℕ) : Four := if l = A.p.place then A.links else ((A.proved Γ l).map (·.links)).getD 0
/-- The reply at place l shows the signer's own view, its leaf and block commitment lead to the root at place l in the
request of Pool2, and the verifier accepts its proof on the listed score and the share of the link. -/
def Accepts (l : ℕ) : Prop := ∃ r ∈ A.proved Γ l,
  A.replies[l]!.take 72 = Pool.view (Pool.head O Γ A.bd.content A.pick) A.k A.sent[l]! ∧
  Leads O.H A.p.roots[l]! (O.leafDigest (context A.p.id A.p.set[l]! A.b) A.k r.values r.salt) (A.p.blocks + A.attempt Γ) r.path ∧
  Leads O.H A.p.roots[l]! r.block A.b r.blockPath ∧
  ∃ st ∈ A.p.statement O Γ A.t A.p.set[l]! A.b A.k A.pick.c A.bd.content A.sent[l]! r.links r.block r.values,
    O.verify st r.proof = some true
/-- Member i of the scene s sees what A holds. -/
structure Sees {n : ℕ} [NeZero n] {P C K L : Type} (s : Scene n F P C K L) (i : ZMod n) : Prop where
  size : n = A.p.set.length
  place : i.val = A.p.place
  list : ∀ j, (s.view i).list j = (A.sent[j.val]!, A.share Γ j.val)
  sent : s.sent i = (A.bd.scores[A.k]!, A.links)
  toss : s.tossAt i = A.t.lambda
  link : s.linkAt i = A.t.links[A.attempt Γ]!
  window : ∀ v, InWindow Γ [v] → v ∈ s.window
  accepts : ∀ j, A.Accepts O Γ j.val → s.accepts i j
/-- The response as a vector over Z_q. -/
def vector (f : ℕ → Fq) : Fin (Γ.l * 256) → Fq := fun x => f x
/-- The mask that the signer shares with party j, under the label of the content and the attempt. -/
def maskWith (j : ℕ) : Fin (Γ.l * 256) → Fq := vector Γ (mask O.H κ.pairs[j]! A.bd.content (A.attempt Γ))
/-- The response with the masks of the pairs outside the honest set S alone. -/
def value (S : Finset (Fin Γ.n)) : Fin (Γ.l * 256) → Fq :=
  vector Γ (Pool.bare κ A.pick.c A.y) + ((A.p.set.filter fun j => ∀ i ∈ S, i.val ≠ j).map fun j =>
    if κ.id < j then A.maskWith O Γ κ j else -A.maskWith O Γ κ j).sum
end Asked

/-- **A response leaves only after the checks of the model, in the form of the model.** Let a reached signer reply to
Answer. Then in each scene whose member i sees what the signer holds, i passes the rules with all n - 1 other proofs checked.
So by OneView its total is true, under that lemma's premises. The reply packs the value plus padOf, the protocol's answer in
Masked, for each set S of members that holds the signer and each table m with its masks. A mask is 80 bits modulo q, where
the model's is uniform. The exponential, the entries and the scores of a scene are free. -/
def Releases : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ s, Reached g K s → ∀ (msg : Slice U8) out s',
  msg.length < 2 ^ 32 → Ask.run s (.answer msg) = .ok (.ok out, s') →
  let Γ := setting g; let κ := keyOf K
  ∃ A : Asked, A.At (signerOf s) (bytes msg.val) ∧ A.Seated Γ κ (bytes msg.val) ∧
    (∀ (n : ℕ) [NeZero n] (P C K L : Type) (sc : Scene n F P C K L) (i : ZMod n), A.Sees O Γ sc i →
      sc.Passes (n - 1) i ∧ (i ∉ sc.cheaters → sc.Honest → sc.Sound → sc.OwnPairs i →
        sc.linkAt i = (sc.entriesAt i).link (sc.tossAt i) → ¬ Fits (sc.entriesAt i).off (sc.tossAt i) → sc.TotalAt i)) ∧
    ∀ (L : Type) (ℓ : L) (S : L → Finset (Fin Γ.n)) (m : Masks Γ.n L (Fin (Γ.l * 256) → Fq)) (i : Fin Γ.n),
      i.val = κ.id → i ∈ S ℓ → (∀ j ∈ S ℓ, j.val ∈ A.p.set ∧ (i < j → m ℓ i j = A.maskWith O Γ κ j) ∧
        (j < i → m ℓ j i = A.maskWith O Γ κ j)) →
      out = pack 23 (List.ofFn fun x => ((A.value O Γ κ (S ℓ) + padOf S m ℓ i) x).val)

end Refine.Glaze
