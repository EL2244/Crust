import Refine.Pingo.Statement.LateSteps
import Refine.Pingo.Statement.BoundKeys
/-! # What one step of a bound form hands to the next

These claims speak of the texts of Statement.Bound, LateSteps and BoundKeys alone, in one pool. No clause reads the bytes of a response. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)
namespace Bound
variable {Γ : Family}

/-- A sealed block keeps content, called attempt, hash, score and nonce of a scored block. -/
def Seals (y z : Held) (s : Bytes) : Prop := ∃ l a ct picks sent p masked, y = .scored l a ct picks sent ∧ z = .sealed p masked l[p.k]! ∧
  p.ct = ct ∧ p.k = number (s.take 2) ∧ p.sent = sent[p.k]! ∧ (∃ c ∈ picks[p.k]!, p.hash = (bytes c.1.c_tilde.val).take 48) ∧ ∃ t ∈ a[p.k]?, p.nonce = t.nonce
/-- At an active signer, the request s of Answer on a sealed block names its attempt and its hash. -/
def Names (K : Signer Γ) (b : ℕ) (y : Held) (s : Bytes) : Prop := ∀ p v leaf, y = .sealed p v leaf → b < 2 ^ 16 → (∃ a, Γ.seat K.j b a = K.j) →
  let q := ((two b ++ s).take (s.length - 30)).drop 2
  number (q.take 2) = p.k ∧ (q.drop 2).take 48 = p.hash
/-- A foreign approval changes nothing. Commit keeps the leaves, Reveal binds the block to a content that hashes mu of the approved message, Score
keeps content, leaves and attempts, Prove seals them, and Answer takes the sealed attempt and hash alone. -/
def Chained : Prop := ∀ (Γ : Family) (K : Signer Γ) O,
  (∀ own did kid set party ctx msg request s, ¬ (did = own ∧ K.For kid set party) →
    described own did (revealFor K kid set party ctx msg request) s = some (.error .Refused, s)) ∧
  ∀ x tr m b u v y s r, ((commit K O x tr b u y s).run = some (.ok r) → ∃ l a sd cm, y = .rooted l ∧ r.1.2 = .committed l a sd cm) ∧
    ((reveal K x tr b u v y s).run = some (.ok r) → let mu := Fips204.real.h (K.tr ++ format (u, v)) 64
      (y = .idle ∧ ∃ cms sum, r.1.2 = .approved (content tr b mu cms sum)) ∨
        ∃ l a sd cm cms padded, y = .committed l a sd cm ∧ r.1.2 = .bound l a (content tr b mu cms (sumName x.pid b padded)) mu cms padded) ∧
    ((score K O x tr b y s).run = some (.ok r) → ∃ l a ct mu cms padded picks sent, y = .bound l a ct mu cms padded ∧ r.1.2 = .scored l a ct picks sent) ∧
    ((prove K O x tr b y s).run = some (.ok r) → (∃ ct, y = .approved ct) ∨ Seals y r.1.2 s) ∧
    ((answer K O x tr m b y s).run = some (.ok r) → Names K b y s)
end Bound

namespace Late
open Refine.Pingo.Bound (State others)
def steps {Γ : Family} (K : Signer Γ) (O : Outside) (D : Draws) (u v : Bytes) : List (Pool → Bytes → List Roots → ℕ → Bound.Held → P (Bytes × Bound.Held)) :=
  [fun y tr _ b => commit K O D y tr b u, fun y tr _ b => Bound.reveal K y tr b u v, fun y tr _ b => Bound.score K O y tr b,
    fun y tr _ b => prove K O y tr b, answer K O]
/-- The frame of Bound.Rules holds for the steps of form 3, and Commit, Prove and Answer hand on as in Bound.Chained, with the entries
of the leaf on the direction that the block keeps and the radii that Radii gives. Ready sends the tags on the tr that waits. On a ready or ended stage each step of the pool ends it, and so does echo where no stage waits. -/
def Once : Prop := ∀ (Γ : Family) (K : Signer Γ) O D,
  (∀ u v x tr m, ∀ i : ℕ, ∀ f ∈ (steps K O D u v)[i]?, ∀ request h r s, let b := number (request.take 2)
    Bound.blocking f request (.ready x tr m, h) = some (r, s) → s = (.ready x tr m, h) ∧ (request.length < 2 ∨ x.blocks.length ≤ b) ∧ ¬ r.isOk ∨
      ∃ y z, s = (.ready { x with blocks := x.blocks.set b z } tr m, h.set b y) ∧ if r.isOk then (h[b]!).rank ≤ i ∧ i < y.rank else y = .used) ∧
  (∀ x tr m b u y s r, ((commit K O D x tr b u y s).run = some (.ok r) → ∃ l a sd cm, y = .rooted l ∧ r.1.2 = .committed l a sd cm) ∧
    ((prove K O x tr b y s).run = some (.ok r) → (∃ ct k, y = .approved ct ∧ k < K.size ∧ r.1.2 = .passed ct k) ∨ Bound.Seals y r.1.2 s ∧
      ∀ l a ct picks sent p v lf, y = .scored l a ct picks sent → r.1.2 = .sealed p (some v) lf →
        ∃ z ∈ a[p.k]?, ∃ F ∈ fixes K O x.pid b, ∃ f ∈ F[p.k]?, v = leaf K x.pid b z.fixed f.2.1) ∧
    ((answer K O x tr m b y s).run = some (.ok r) → Bound.Names K b y s)) ∧
  (∀ q s out y, ready K q s = some (.ok out, y) →
    ∃ x tr m, y = ((.ended, s.2), some (.ready x tr m)) ∧ out = (others K).flatMap fun p => tag K p tr K.j p) ∧
  ∀ q (s : State), (s.1 = .ended ∨ ∃ x tr m, s.1 = .ready x tr m) → let e : Option (Except Abort Bytes × Waits) := some (.error .Refused, (.ended, []), none)
    drops (Bound.plain (K.start O) q s) = e ∧ drops (Bound.plain (Signer.coins O) q s) = e ∧ drops (roots K O q s) = e ∧
      drops (Bound.plain K.toss q s) = e ∧ ready K q s = e ∧ echo K q (s, none) = (.error .Refused, (.ended, []), none)
end Late

/-- On one signer set with equal pair keys, the gate, pass and tag that p sends toward j are those that j expects from p. -/
def Meeting : Prop := ∀ (Γ : Family) (K : Place Γ → Signer Γ), (∀ p q, (K p).j = p ∧ (K p).S = (K q).S ∧ (K p).pair q = (K q).pair p) →
  ∀ (p j : Place Γ) ct tr k, (K p).gate j ct (K p).j j = (K j).gate p ct p (K j).j ∧
    Bound.pass (K p) j ct k (K p).j j = Bound.pass (K j) p ct k p (K j).j ∧ Late.tag (K p) j tr (K p).j j = Late.tag (K j) p tr p (K j).j
/-- The plain text refuses a description of a bound form, and the bound text one of the plain form. Each radius in its shell is near its centre. -/
def Forms : Prop := (∀ (C : Crypto) (d : Bytes) s r, d.head? = some 2 ∨ d.head? = some 3 → (setup C d s).run ≠ some (.ok r)) ∧
  (∀ (C : Crypto) (d : Bytes) r, (BoundKeys.setup C (1 :: d) []).run ≠ some (.ok r)) ∧
  ∀ l < 16, |Squares.least l - Late.centre l| < 2 ^ (Late.size l + 1) ∧ |Scores.ends l - Late.centre l| < 2 ^ (Late.size l + 1)

end Refine.Pingo
