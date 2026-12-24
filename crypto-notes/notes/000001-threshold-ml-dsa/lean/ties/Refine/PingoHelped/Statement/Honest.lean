import Refine.PingoHelped.Statement.Desk
import Refine.PingoHelped.Statement.Pieces
/-! # Honest replies pass

The texts of the signers (Statement.Steps) and of the coordinator (Statement.Desk), joined for signers that share kid, tr, layout, one list
of set seeds and one key for each pair. Each claim takes one or two steps from states that it names, where names, coins, message, rotation,
hash and scores agree by premise. The replies of Roots and Prove, the window and the coordinator's asks and proved are premises, its scored
has no claim, and Score is not shown to end or to pick. No claim joins the steps to one run or leads from key generation or Load to a crew,
says that the engine passes, that draws are honest or that a sum gives a signature, and none runs the translated code. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Pingo.Signer (pooling leafOf)
open List (range finRange ofFn)
variable {Γ : Family}

/-- The public values and set seeds of K, a key for each pair of holders, and the parts of each place. -/
structure Crew (Γ : Family) where
  K : Signer Γ
  key : ℕ → ℕ → Bytes
  symm : ∀ i l, key i l = key l i
  part : Place Γ → ℕ → Option (Common.Vec 5 Fq × (Fin 128 → ℤ))
namespace Crew
variable (C : Crew Γ)
/-- The signer at place p. -/
def «at» (p : Place Γ) : Signer Γ :=
  { C.K with j := p, pair := fun q => C.key (C.K.party p) (C.K.party q), link := fun i => C.key (C.K.party p) i, part := C.part p }
/-- The keys of holder i toward the keepers that the coordinator names, as Approve gives them. -/
def outside (mu : Bytes) (b i : ℕ) : Bytes := (members (number (C.K.keepers b))).flatMap fun p => approvalKey (C.key i p) C.K.kid mu i p
/-- The replies to Reveal by party: r from the signers, keys from approvers outside, and nothing from other holders. -/
def gathered (r : Place Γ → Bytes) (s : Asked) : List Bytes := ofFn fun i : Party Γ => match (finRange _).find? fun p => C.K.S p = i with
  | some p => r p
  | none => if s.V.testBit i then C.outside s.mu s.block.b i else []
end Crew
/-- The attempts of Commit, each with the cells of its image. -/
def Signer.tries (K : Signer Γ) (O : Outside) (pid tr : Bytes) (b : ℕ) (fresh seed : Bytes) : Option (List (Attempt × List ℕ)) := do
  let fixed ← K.fixes O pid b seed
  let f := K.draws pid b 5 fresh
  let y ← fixed.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
    let w ← O.twist tr b z.2 (K.party K.j)
    let l ← O.latent z.1.1 w f y.2
    let n ← O.nonce (K.turn b) l.1 f l.2
    pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, l.1, n.1.1⟩, n.1.2)], n.2)) ([], 48)
  pure y.1

/-- Name replies at each place on the coordinator's request, and the tests of Start pass on the list of replies, with the coordinator's pid. -/
def NamesPass : Prop := ∀ (Γ : Family) (C : Crew Γ) (O : Place Γ → Outside) D most (fresh : Place Γ → Bytes), let K := C.K; let q := K.request K.blocks K.size
  Γ.row ∈ rows → K.online → K.blocks < 2 ^ 16 → K.size < 2 ^ 16 → 0 < K.blocks * K.size → K.blocks * K.size ≤ 2 ^ 16 →
  K.blocks ≤ most.1 → K.size ≤ most.2 → ∃ (x : Place Γ → Bytes) (list : Bytes) (D' : Desk),
    (∀ p, ((C.at p).opens most (fresh p) q).run = some (.ok ((x p, (K.blocks, K.size), .named q (x p)), []))) ∧
    (K.listed (ofFn x)).run.run D = (.ok list, D') ∧ ∀ p, pooling ((C.at p).start (O p)) list (.named q (x p)) =
      ((O p).start D'.pid K.blocks K.size).map fun e => (.ok e.2, .coins D'.pid e.1)

/-- If Roots has replied at each place on the coordinator's pid, coins and digest, then Toss and Ready pass at each place, with the
coordinator's lst and tr and one list of roots. -/
def TossPasses : Prop := ∀ (Γ : Family) (C : Crew Γ) (O : Place Γ → Outside) (D : Desk) (fresh out : Place Γ → Bytes) (x : Place Γ → Pool)
    (t : Place Γ → Bytes),
  Γ.row ∈ rows → Counts Γ.places → D.coins.length = C.K.blocks * C.K.size →
  (∀ p, ((C.at p).plant (O p) D.pid (D.coins, D.digest) (fresh p) []).run = some (.ok ((out p, .rooted (x p) (out p)), t p))) →
  ∃ (q : List Bytes) (D₁ D₂ : Desk) (y : Place Γ → F) (m : List Roots) (c : Bytes), (C.K.rooted (ofFn out)).run.run D = (.ok q, D₁) ∧
    (∀ p, pooling (C.at p).toss q[p.val]! (.rooted (x p) (out p)) = some (.ok (putF (y p)), .tossed (x p) D₁.lst (y p) m)) ∧
    (Signer.tossed Γ (ofFn fun p => putF (y p))).run.run D₁ = (.ok c, D₂) ∧
    ∀ p, pooling (C.at p).ready c (.tossed (x p) D₁.lst (y p) m) = some (.ok [], .ready (x p) D₂.tr m)

/-- If the draws of each active signer end with 1,536 cells for each attempt, Commit replies, the coordinator takes the replies, lists each
cm at its slot, and its padded sum opens under the sd to the sum of the cells modulo 1,024. -/
def CommitsOpen : Prop := ∀ (Γ : Family) (C : Crew Γ) (O : Place Γ → Outside) (D : Desk) b (x : Slot Γ → Pool) (fresh seed : Slot Γ → Bytes)
    (leaves : Slot Γ → List Dig) (t : Slot Γ → List (Attempt × List ℕ)), let K := C.K; let at' (a : Slot Γ) := C.at (K.seat b a); let cells (a : Slot Γ) := (t a).flatMap (·.2)
  Γ.row ∈ rows → b < K.blocks → D.coins.length = K.blocks * K.size → (∀ a, (x a).pid = D.pid ∧ ((at' a).part (K.turn b)).isSome ∧
    (at' a).tries (O (K.seat b a)) D.pid D.tr b (fresh a) (seed a) = some (t a) ∧ (cells a).length = K.size * 1536) →
  ∃ (r sd cm : Slot Γ → Bytes) (X : Summed), (∀ a, (sd a).length = 48 ∧ (X.cms.drop (64 * a)).take 64 = cm a ∧
      ((at' a).commit (O (K.seat b a)) (x a) D.tr b (fresh a) (.rooted (seed a) (leaves a)) []).run =
        some (.ok ((r a, .committed (leaves a) ((t a).map (·.1)) (sd a) (cm a)), []))) ∧
    K.committed (ofFn r) D b = .ok X ∧ opened D.pid b (K.parties b) X.cms X.padded (ofFn sd) =
      .ok ((range (K.size * 1536)).map fun i => (∑ a, (cells a)[i]!) % 1024)

/-- On the requests of Reveal each signer replies in its role and binds the coordinator's content. With the keys of approvers outside,
which follow the slots if the active signers rise, the coordinator gets each sd back. -/
def RevealsPass : Prop := ∀ (Γ : Family) (C : Crew Γ) (D : Desk) (X : Summed) V ctx msg s q (x : Place Γ → Pool) (m : Place Γ → List Roots)
    (leaves : Slot Γ → List Dig) (tries : Slot Γ → List Attempt) (sd : Slot Γ → Bytes), let K := C.K; let b := X.b
  Γ.row ∈ rows → K.blocks < 2 ^ 16 → X.cms.length = 64 * Γ.row.active → X.padded.length = K.size * 1920 → K.asks D X V ctx msg = .ok (s, q) →
  ((∃ i, V.testBit i ∧ i ∉ K.signers) → (K.parties b).Pairwise (· < ·)) → (∀ p, (x p).pid = D.pid ∧ (x p).blocks.length = K.blocks) →
  (∀ p, ¬ K.Active b p → (x p).blocks[b]! = .idle) → (∀ a, (sd a).length = 48 ∧
    (x (K.seat b a)).blocks[b]! = .committed (leaves a) (tries a) (sd a) ((X.cms.drop (64 * a)).take 64)) →
  ∃ (r : Place Γ → Bytes) (y : Place Γ → Block), (∀ p, (if V.testBit (K.party p) then (C.at p).approve K.kid K.signers (K.party p) ctx msg
      else (C.at p).help) q[p.val]! (.ready (x p) D.tr (m p)) = some (.ok (r p), .ready { x p with blocks := (x p).blocks.set b (y p) } D.tr (m p))) ∧
    (∀ p, ¬ K.Active b p → y p = .approved s.ct) ∧ (∀ a, y (K.seat b a) = .bound (leaves a) (tries a) s.ct s.mu X.cms X.padded) ∧
    (K.revealed (C.gathered r s) D).run.run s = (.ok (two b ++ (ofFn sd).flatten), { s with sds := ofFn sd })
/-- If these sd open their cm, the coordinator's test passes, and Score on its request, past the number of the block, refuses only if a pad has no room. -/
def Unpads : Prop := ∀ (Γ : Family) (C : Crew Γ) O (D : Desk) (s : Asked) (sd : Slot Γ → Bytes) x a leaves tries fresh, let K := C.K; let b := s.block.b
  Γ.row ∈ rows → K.Owns D s.block → s.sds = ofFn sd → s.block.padded.length = K.size * 1920 → (∀ a, (sd a).length = 48 ∧
    commitment (input D.pid [b, K.party (K.seat b a)]) (sd a) = (s.block.cms.drop (64 * a)).take 64) →
  K.Opened D s ∧ (x.pid = D.pid → (C.part (K.seat b a) (K.turn b)).isSome → ∀ e, ((C.at (K.seat b a)).score O x b fresh
    (.bound leaves tries s.ct s.mu s.block.cms s.block.padded) s.sds.flatten).run = some (.error e) → e = .Own)

/-- Let the roots m hold the masked kappa and the root of the signer in slot a, let leaf k be that of its fixed values, the rotation one
public value that is not void, the challenge that of its hash, and its secrets honest. If Prove replies on attempt k, the tests on the proof
pass at each place, and the points of its check value share zero. -/
def ProofsPass : Prop := ∀ (Γ : Family) (C : Crew Γ) (O : Place Γ → Outside) pid tr b (a : Slot Γ) (x : Place Γ → Pool) (m : List Roots) leaves tries ct
    picks sent request out (π : Proved) t part (c : Refine.Pingo.Pick) n (z : Attempt),
  let p := C.K.seat b a; let K := C.at p; let nm := input pid [b, K.party p]; let r := Relation.masks p (K.masks pid b ct π.k a)
  let y (i : Fin 256) := (c.c.val[i.val]!).val
  Γ.row ∈ rows → (∀ q, (x q).pid = pid) → (K.prove (O p) (x p) tr b (.scored leaves tries ct picks sent) request).run = some (.ok ((out, .proved π), t)) →
  K.part (K.turn b) = some part → picks[π.k]! = some (c, n) → tries[π.k]? = some z → z.salt.length = 32 →
  (∀ q, (O q).twist tr b π.k (K.party p) = some π.twist ∧ (O q).void π.twist = false ∧ (O q).matrix π.twist = (O p).matrix π.twist) →
  y = Common.sampleInBall (fun i => Fips204.real.H π.hash i.val) → (m[p.val]!).1[K.turn b]! = ofFn (fun t => part.2 t + r.kappa t) →
  (m[p.val]!).2[b]! = ofFn (K.root nm leaves) →
  leaves.getD π.k 0 = fix 64 (leafName nm π.k z.salt ((order (Sum.elim (fun e => leafOf z.fixed e - e.centre + r.leaf e) 0)).take 258)) →
  (⟨part.2, fun t => leafOf z.fixed (.dir t), leafOf z.fixed .u, z.latent.rho.val, n, r.sums⟩ : Squares.Secrets).Honest Γ.row
    (Refine.Pingo.Signer.publicOf (O p) y π.twist π.sent) →
  ∃ Δ : Place Γ → F, Γ.places.Shares Finset.univ Γ.row.f Δ 0 ∧ ∀ q own, (q = p → own = some π) →
    ((C.at q).check (O q) (x q) tr m b own ct π.k π.hash π.sent a π.proof []).run = some (.ok (Δ q, []))

/-- On the requests of Answer, let the window and the tests on all proofs pass at each place, and let the points of each check value share
zero. Then all places reply (no premise ties the pick c to the hash), masks and locks cancel, and the coordinator gets the sum of nonces and of
the challenge of the hash times the shares. -/
def Unlocks : Prop := ∀ (Γ : Family) (C : Crew Γ) (O : Place Γ → Outside) (D : Desk) (s s' : Asked) c k hash (o : Slot Γ → ℕ) (π : Slot Γ → Proved) q
    (x : Place Γ → Pool) (m : Place Γ → List Roots) (Δ : Place Γ → Slot Γ → F) (share : Slot Γ → Common.Vec 5 Fq × (Fin 128 → ℤ)),
  let K := C.K; let b := s.block.b; let own (p : Place Γ) := ((C.at p).slot b).map π
  Γ.row ∈ rows → K.blocks < 2 ^ 16 → k < K.size → K.size < 2 ^ 16 → hash.length = 48 → s.call = some (c, two k ++ hash ++ (ofFn o).flatMap two) →
  (K.proved (ofFn fun a => (π a).proof) D).run.run s = (.ok q, s') →
  (∀ a, o a < 2 ^ 13 ∧ (π a).ct = s.ct ∧ (π a).k = k ∧ (π a).hash = hash ∧ (π a).sent = o a ∧ C.part (K.seat b a) (K.turn b) = some (share a)) →
  (∀ p, (x p).blocks.length = K.blocks ∧ (x p).blocks[b]! = (own p).elim (.approved s.ct) .proved ∧ K.Window (x p) b k (ofFn o) ∧
    ∀ a, ((C.at p).check (O p) (x p) D.tr (m p) b (own p) s.ct k hash (o a) a (π a).proof []).run = some (.ok (Δ p a, []))) →
  (∀ a, Γ.places.Shares Finset.univ Γ.row.f (Δ · a) 0) →
  ∃ r : Place Γ → Bytes, (∀ p, blocking (fun y tr u b => (C.at p).answer (O p) y tr u b) q[p.val]! (.ready (x p) D.tr (m p)) =
      some (.ok (r p), .ready { x p with blocks := (x p).blocks.set b .used } D.tr (m p))) ∧
    (K.unlocked (ofFn r) b s'.view []).run = some (.ok (∑ a, ((π a).nonce +
      Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) (share a).1), []))

/-- The signers of one list of seeds, on any plan, form a crew, and Approve, where it replies, gives the keys that the crew names. -/
def Crewed : Prop := ∀ (Γ : Family) (k : Keyed) tr (S : Place Γ ↪ Party Γ) blocks size, Γ.row ∈ rows → ∃ C : Crew Γ,
  (∀ p, C.at p = { signerOf { k with i := S p } tr S p with blocks, size }) ∧ ∀ i b ctx msg out t,
    (({ k with i } : Keyed).approve tr k.kid i ctx msg (C.K.keepers b)).run = some (.ok (out, t)) → ∃ mu ∈ muOf tr ctx msg, out = C.outside mu b i
/-- On an open key of the row for helpers online and a context of at most 255 bytes, Approve replies outside the signer set. The active
signers rise if a rising named set takes the first places. -/
def OutsideReplies : Prop := ∀ (Γ : Family) (K : Signer Γ) b, Γ.row ∈ rows →
  (∀ (k : Keyed) tr ctx msg i, k.x.row = Γ.row → k.x.IsOpen → k.x.forms = 0 → ctx.length ≤ 255 → i ∉ K.signers →
    ∃ out, (({ k with i } : Keyed).approve tr k.kid i ctx msg (K.keepers b)).run = some (.ok (out, []))) ∧
  ∀ set active, K.named → ofFn K.party = placed set active → active.Pairwise (· < ·) → active.length = Γ.row.active → (K.parties b).Pairwise (· < ·)
/-- A key for the signer of a store with the names of a list and its own seeds of it is a key for the signer of the list. -/
def OnList : Prop := ∀ (Γ : Family) (k k' : Keyed) tr (S : Place Γ ↪ Party Γ) p key, k'.x = k.x → k'.i = S p → k'.sid = k.sid → k'.salt = k.salt →
  k'.kid = k.kid → (∀ H ∈ k'.held, k'.seed H = k.seed H) → IsKey key (signerOf k' tr S p) → IsKey key (signerOf { k with i := S p } tr S p)

end Refine.PingoHelped
