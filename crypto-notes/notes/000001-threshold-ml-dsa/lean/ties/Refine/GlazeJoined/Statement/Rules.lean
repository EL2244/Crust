import Refine.GlazeJoined.Statement.Calls
/-! # What stands behind a response

Rules of the translated signer over its history. A pool that is taken starts all blocks anew, and a signer refuses only the name of its last pool.
That no pool is taken twice rests on the type Ready, which has no copy, and on the count of the caller. Neither is a claim here. An approval is
an argument of the caller. -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (intProduct)
open Glaze (F Four cshake digest two pack unpack four)
open Glaze.Steering (challenge Admits)

/-- A run of calls from a signer on, oldest first. -/
inductive Goes [Ext] (Γ : Setting) : sign.Signer → List Event → sign.Signer → Prop
  | done {s} : Goes Γ s [] s
  | step {s a r s₁ h s₂} : a.Ok Γ → Ask.run s a = .ok (r, s₁) → Goes Γ s₁ h s₂ → Goes Γ s ((a.call, r) :: h) s₂
/-- The event uses block b up: Score refused for want of room, Prove refused past its first tests, Answer on a proved block with any outcome, or retire. -/
def Uses (Γ : Setting) (σ : Signer) (b : ℕ) : Event → Prop
  | (.score m u, .error .nobody) => ∃ p ∈ σ.pool, p.blockOn m u = .ok b
  | (.prove m u, .error _) => ∃ p ∈ σ.pool, p.blockOn m u = .ok b ∧ (∃ c ∈ Pool.readCall Γ m, c.1 < Γ.per) ∧ ∃ x y z w, p.state[b]! = .scored x y z w
  | (.answer m, _) => ∃ p ∈ σ.pool, p.block m = .ok b ∧ ∃ c, p.state[b]! = .proved c
  | (.retire b', .ok _) => b' = b
  | _ => False
/-- **Refusals count too.** Until the next pool is taken, a block that was used up gives no reply. -/
def Spent : Prop := ∀ [Ext] g A Φ K, Premises g A Φ K → let Γ := setting g A Φ
  ∀ h₀ s e h s', After g Γ K h₀ s → Goes Γ s (e :: h) s' → (∀ x ∈ h, ¬ x.Takes) →
    ∀ b, Uses Γ (signerOf s) b e → ∀ x ∈ h, ∀ i, x.reply ≠ some (i, b)

/-- The requests and replies of one block: the replies to Commit, Reveal and Score, the approved message, the requests for Reveal, Score, Prove
and Answer, and the response. -/
structure Trace where (committed seed scored M reveal score prove answer response : Bytes)
/-- The history holds these calls on block b. -/
def Trace.In (t : Trace) (κ : Key) (b : ℕ) (h : List Event) : Prop := ∃ m u u' u'' π,
  [(.commit m u, .ok t.committed), (.reveal t.reveal κ.group κ.set t.M, .ok t.seed), (.score t.score u', .ok t.scored),
    (.prove t.prove u'', .ok π), (.answer t.answer, .ok t.response)].Sublist h ∧
  ∀ x ∈ [m, t.reveal, t.score, t.prove, t.answer], x.take 12 = head (x.take 8) b
/-- The gates, on the pool r as it was taken. The call opens the digest that Reveal bound and holds the own seed and score. The scores lie in the window.
The challenge of the call is admissible, was scored, and is the pick of steering on the opened sum for the approved message. The links add up, and
the proofs of the T - 1 members before hold for the approved message, their listed scores, links and ties, and the nodes that they listed. The response is that of
an output of the sampler whose padded cells Commit sent for this attempt. Signs fixes which. -/
def Trace.Gated (t : Trace) (Γ : Setting) (κ : Key) (r : Ready) (b : ℕ) : Prop :=
  let p : Pool := ⟨r, r.set.idxOf κ.id, []⟩; let n := r.set.length; let e := t.reveal.drop 12
  ∃ k sum path seeds scores, Pool.readCall Γ t.prove = some (k, sum, path, seeds, scores) ∧ k < Γ.per ∧
  let each := cut Γ.secret n seeds; let ct := (cut Γ.hb Γ.per (t.score.drop 12))[k]! ++ zeros (64 - Γ.hb); let g := (b * Γ.per + k) / 4
  let content := digest cshake "glaze-joined/content" [r.last, r.toss, le 4 b, r.set.flatMap two, Γ.mu t.M, e]
  bound cshake ((r.set.zip each).map fun (i, s) => padCommit cshake (p.ctx i b) s) (climb (sumNode cshake) (sumLeaf cshake r.sid b k sum) k path) = e ∧
  each[p.place]! = t.seed ∧ (∃ own ∈ unpackF Γ.per t.scored, scores[p.place]! = own[k]!) ∧ InWindow Γ scores ∧ Admits Γ.S (challenge Γ.S ct) ∧
  (∃ cells ∈ openSum cshake Γ.cells Γ.secret r.sid r.set b k sum seeds, ∃ y ∈ steer Γ.S Γ.file (Γ.mu t.M) cells Γ.signers, y.ct = ct) ∧
  let sent := (t.answer.drop 12).take (22 * n); let places := verified p.place n Γ.T
  ∃ links ∈ (cut 22 n sent).mapM fun x => (unpackF 4 x).map four, ∃ replies ∈ Pool.framed places.length (t.answer.drop (12 + 22 * n)),
  links[p.place]! = r.own[g]! ∧ links.sum = r.links[g]! ∧ ∃ z f i, ∃ y ∈ κ.nonce z f i,
    (∀ x ∈ places.zip replies, (p.holds cshake Γ b ⟨y.1.y.take Γ.l, content, k, ct, scores, seeds⟩ x.1 links[x.1]! x.2).run = some (.ok ())) ∧
    (cut Γ.cb Γ.per (t.committed.drop 64))[k]! =
      pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11) y.1.cells (cellPad cshake (p.ctx κ.id b) t.seed k Γ.cells)) ∧
    t.response = Pool.respond cshake Γ κ (digest cshake "glaze-joined/label" [content, two k, packF scores, sent]) (challenge Γ.S ct) (y.1.y.take Γ.l)
/-- **No response without the gates.** Each response after the pool r was taken has its four calls before it, on one block, and all gates hold. -/
def Gates : Prop := ∀ [Ext] g A Φ K, Premises g A Φ K → let Γ := setting g A Φ; let κ := keyOf g A K
  ∀ h₀ r x h s, After g Γ K (h₀ ++ (.take r, .ok x) :: h) s → (∀ e ∈ h, ¬ Event.Takes e) → ∀ m z, (.answer m, .ok z) ∈ h →
    ∃ (t : Trace) (b : ℕ), t.answer = m ∧ t.response = z ∧ b < r.blocks ∧ m.take 8 = r.sid.take 8 ∧ t.In κ b h ∧ t.Gated Γ κ r b
/-- **The masks cancel.** If the members of a set hold the same key for each pair and answer under one label and challenge, their responses add up to
the sum of the nonces plus c times the sum of the shares over the scale, modulo the prime. -/
def Adds : Prop := ∀ H (Γ : Setting) (set : List ℕ) (κ : ℕ → Key) (y : ℕ → List R) label c (D : ℤ), set.Nodup →
  (∀ i ∈ set, (κ i).id = i ∧ (κ i).set = set ∧ (κ i).scale = D ∧ ∀ j ∈ set, (κ i).pairs[j]! = (κ j).pairs[i]!) →
  ∃ v ∈ (set.map fun i => Pool.respond H Γ (κ i) label c (y i)).mapM (unpack 20 (Γ.l * 256)), ∀ x < Γ.l * 256,
    (((v.map (·[x]!)).sum : ℕ) : Residue) = ((set.map fun i => ((y i)[x / 256]!)[x % 256]!).sum : ℤ) +
      ((set.map fun i => (intProduct (κ i).share[x / 256]! c)[x % 256]!).sum : ℤ) * (D : Residue)⁻¹

end Refine.GlazeJoined
