import Refine.Glaze.Statement.Check
import Refine.Glaze.Statement.Combine
/-! # An honest run

All members of a set follow the steps, and the coordinator builds each request from the replies before it. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq)
open Mldsa (read intProduct used assembleOn ballLoop centre1)

/-- A session on one pool, its block b and the attempt k. Members go by their numbers, and rounds from 0 (Pool1) to 11
(Answer). The state of a round is the one before its call. Each member has its own sampler of nonces. -/
structure Session where
  (id M : Bytes)
  set : List ℕ
  (blocks b k : ℕ)
  key : ℕ → Key
  coins : ℕ → Coins
  nonce : ℕ → List ℤ → Flow → ℕ → Option (Nonce × ℕ)
  seed : ℕ → ℕ → Bytes
  result : ℕ → ℕ → Except Abort Bytes
  state : ℕ → ℕ → Signer

namespace Session
variable (O : Outside) (Γ : Setting) (S : Session)

def outside (i : ℕ) : Outside := { O with nonce := S.nonce i }
/-- The reply of member i in round n, and all replies of a round. -/
def out (n i : ℕ) : Bytes := (S.result n i).toOption.getD []
def all (n : ℕ) : List Bytes := S.set.map (S.out n)
def head : Bytes := S.id ++ two S.b
/-- The padded sums, and the sent score of member i at the named attempt. -/
def sums : Bytes := (sumCells Γ ((S.all 7).map (·.drop 64))).getD []
def sent (i : ℕ) : Bytes := ((S.out 9 i).drop (6 * S.k)).take 6
/-- The call on member i in round n. -/
def call (i : ℕ) : ℕ → Call
  | 0 => .start (S.id ++ two S.set.length ++ (S.set.map two).flatten ++ two S.blocks) (S.seed 0 i)
  | 1 => .echo (S.all 0).flatten
  | 2 => .toss (S.all 1).flatten
  | 3 => .link ((sumLinks (S.blocks * Γ.perBlock) (S.all 2)).getD [])
  | 4 => .check (S.all 3).flatten (S.seed 4 i)
  | 5 => .settle (S.all 4).flatten
  | 6 => .ready (S.all 5).flatten
  | 7 => .commit S.head (S.seed 7 i)
  | 8 => .reveal (S.head ++ le 4 S.M.length ++ S.M ++ ((S.all 7).map (·.take 64)).flatten ++ S.sums Γ) S.M
  | 9 => .score (S.head ++ (S.all 8).flatten) (S.seed 9 i)
  | 10 => .prove (S.head ++ two S.k ++ S.set.flatMap S.sent) (S.seed 10 i)
  | _ => .answer (S.head ++ S.set.flatMap fun j => if j = i then [] else le 4 (S.out 10 j).length ++ S.out 10 j)

/-- The calls of round n end, with the results and states of S. -/
def Played (n : ℕ) : Prop := ∀ i ∈ S.set,
  (S.state n i).step (S.outside O i) Γ (S.key i) (S.call Γ i n) = some (S.result n i, S.state (n + 1) i)
def Replied (n : ℕ) : Prop := ∀ i ∈ S.set, ∃ x, S.result n i = .ok x
/-- The opened sums, as the coordinator computes them. -/
def opened : Option (List (List ℕ)) := openSums O.H Γ S.id S.set S.b (S.sums Γ) (S.all 8)
/-- The named attempt has this pick, and its sent scores lie in the window. -/
def Names (pick : Pick) : Prop :=
  (∃ x ∈ S.opened O Γ, O.steer (read (O.shake (Γ.tr ++ [0, 0] ++ S.M)) 0 64) x[S.k]! S.set.length = some pick) ∧
  InWindow Γ (S.set.map fun i => (number (S.sent i) : F))
/-- In Pool1, the prover refuses a block or a leaf of member i, on the values that the member drew. -/
def Unlisted (i : ℕ) : Prop :=
  let f := stream O.H "glaze/pool" [S.seed 0 i, S.id, two i]
  ∃ x ∈ draws (O.fix f) (S.blocks * Γ.perBlock) 0, ∃ b < S.blocks, let seed := read f (x.2 + 32 * b) 32
    O.blockCommit (context S.id i b) seed ((S.key i).kappa.toList.take 128) = some none ∨
    ∃ k < S.blocks * Γ.perBlock, k / Γ.perBlock = b ∧
      O.leaf (context S.id i b) seed ((S.key i).before x.1[k]! (S.coins i).shares[k]!) = some none
/-- At some pick of the block, kappa c of member i is longer than b. -/
def Unpadded (i : ℕ) : Prop := ∃ x ∈ S.opened O Γ, ∃ k < Γ.perBlock,
  ∃ pick ∈ O.steer (read (O.shake (Γ.tr ++ [0, 0] ++ S.M)) 0 64) x[k]! S.set.length,
    Γ.b ^ 2 < ((intProduct (S.key i).kappa pick.c).toList.map (· ^ 2)).sum
/-- In Prove, the prover refuses the statement of member i, on its own values and radius. -/
def Unproved (i : ℕ) : Prop := ∃ p ∈ (S.state 10 i).pool, ∃ t ∈ p.toss, ∃ drawn bd, p.state[S.b]! = .bound drawn bd ∧
  let k := S.b * Γ.perBlock + S.k
  let x := (S.key i).before p.fixed[k]! p.coins[k]!
  ∃ pick ∈ bd.picks[S.k]!, ∃ values ∈ (O.leaf (context S.id i S.b) p.seeds[S.b]! x).join,
    ∃ st ∈ p.statement O Γ t i S.b S.k pick.c bd.content bd.scores[S.k]! (p.coins[k]!.link t.lambda) p.digests[S.b]! values,
      O.prove st x (((drawn[S.k]!.1.rho + 2 ^ 53) / 2 ^ 54) % 2 ^ 32).toNat p.seeds[S.b]! (S.seed 10 i) = some none
/-- The three refusals that an honest run can meet. -/
def Excused (n i : ℕ) : Prop := S.result n i = .error .nobody ∧
  ((n = 0 ∧ S.Unlisted O Γ i) ∨ (n = 9 ∧ S.Unpadded O Γ i) ∨ (n = 10 ∧ S.Unproved O Γ i))

/-- Keys and coins fit the group and the pool, keys have the row's scale and the mark apart, each member holds its coins,
digests have 64 bytes, and the verifier does not refuse a proof of the prover on a statement whose links are true. In the text
the mark is free. For a key of the code, keyOf sets it from the pair keys. -/
structure Prepared (ρ : Ranges) : Prop where
  sizes : S.id.length = 32 ∧ S.M.length < 2 ^ 32 ∧ S.b < S.blocks ∧ S.blocks < 2 ^ 16 ∧ S.k < Γ.perBlock ∧
    Γ.perBlock ≤ 2 ^ 16 ∧ Γ.salt < 2 ^ 10
  set : S.set.length = Γ.signers ∧ S.set.length < 2 ^ 16 ∧ S.set.Pairwise (· < ·) ∧ ∀ j ∈ S.set, j < Γ.n ∧ j < 2 ^ 16
  keys : ∀ i ∈ S.set, (S.key i).id = i ∧ (S.key i).set = S.set ∧ (S.key i).Fits O Γ ∧ (S.key i).Sound Γ
  pairs : Shared (fun i => (S.key i).pairs) S.set.toFinset
  coins : ∀ i ∈ S.set, ∃ shares, S.coins i = ⟨S.id, S.set, i, (S.key i).group, Γ.chain, Γ.far, Γ.tag, shares⟩ ∧
    shares.length = S.blocks * Γ.perBlock
  held : ∀ i ∈ S.set, (S.state 0 i).coins = some (S.coins i) ∧ (S.state 0 i).last ≠ some S.id
  shaped : ∀ i ∈ S.set, Shaped (S.outside O i) Γ ρ
  wide : (∀ c s x, ∀ y ∈ (O.blockCommit c s x).join, y.length = 64) ∧ ∀ c k x s, (O.leafDigest c k x s).length = 64
  complete : ∀ (st : Input) (x : Before) r s s', (∀ j < 4, st.links[j]! = x.mu[j]! + st.lambda[j]! * x.e) →
    ∀ π ∈ (O.prove st x r s s').join, O.verify st π ≠ some false
/-- The MACs of the coins are true as well. -/
structure Dealt (ρ : Ranges) : Prop extends S.Prepared O Γ ρ where
  macs : ∀ k < S.blocks * Γ.perBlock, let coin i := (S.coins i).shares[k]!
    ∃ Δ, Macs S.set.toFinset coin (∑ i ∈ S.set.toFinset, (coin i).e) (∑ i ∈ S.set.toFinset, (coin i).mu) Δ

variable (played : ℕ → Prop)
/-- No member refuses in round n but for an excuse, if the rounds up to n were played and those before it gave replies. -/
def GoesOn : Prop := ∀ n ≤ 11, (∀ m ≤ n, played m) → (∀ m < n, S.Replied m) → (10 ≤ n → ∃ pick, S.Names O Γ pick) →
  ∀ i ∈ S.set, (∃ x, S.result n i = .ok x) ∨ S.Excused O Γ n i
/-- After twelve rounds of replies, the opened sums are those of the cells that the members drew at Commit. The masks have
cancelled: combine assembles on the offset plus the sum of y + c share / scale, less c u_0. -/
def Adds : Prop := (∀ m ≤ 11, played m ∧ S.Replied m) → ∃ drawn : ℕ → List (Latent × Nonce),
  (∀ i ∈ S.set, ∃ p ∈ (S.state 8 i).pool, ∃ seed cm, p.state[S.b]! = .committed (drawn i) seed cm) ∧
  S.opened O Γ = some ((List.range Γ.perBlock).map fun k => (List.range Γ.cells).map fun x =>
    (S.set.map fun i => (drawn i)[k]!.2.cells[x]!).sum % 2 ^ Γ.bits) ∧
  ∀ pick, S.Names O Γ pick → ∀ (P : Fips204.Params) A pk centre, P.l = Γ.l →
    let ct := pick.ct.take (P.lambda / 4)
    combine P A pk centre pick (S.all 11) = assembleOn P A (centre1 (toRq (ballLoop real used P.tau ct).1)) pk ct
      (.ofFn fun j => .ofFn fun x => (pick.shift j x : Fq) +
        (S.set.map fun i => Pool.bare (S.key i) pick.c (drawn i)[S.k]!.2.y (j.val * 256 + x.val)).sum -
        (centre.elim 0 fun u : List R => (intProduct u[j.val]! pick.c)[x] : ℤ))
      (.ofFn fun r => pick.w1[r.val]!)
end Session

/-- **An honest run of the steps completes**, up to its excuses. No signature is claimed: the prover may always refuse, and
nothing ties the shares to the public key. -/
def Completes : Prop := ∀ O Γ ρ (S : Session), S.Dealt O Γ ρ → S.GoesOn O Γ (S.Played O Γ) ∧ S.Adds O Γ (S.Played O Γ)

/-- The translated signers s play round n of S, with the calls a. -/
def Session.Runs [Ext] (S : Session) (g : session.Group) (s : ℕ → ℕ → session.Signer) (a : ℕ → ℕ → Ask) (n : ℕ) : Prop :=
  ∀ i ∈ S.set, (a n i).Ok ∧ (a n i).call = S.call (setting g) i n ∧ (a n i).run (s n i) = .ok (S.result n i, s (n + 1) i)
/-- **An honest run of the code completes**, from signers that calls have reached. A round is played if its calls return. -/
def CodeCompletes : Prop := ∀ [Ext] g O ρ (S : Session) (K : ℕ → session.Key) (s : ℕ → ℕ → session.Signer) a,
  let Γ := setting g
  S.Dealt O Γ ρ → (∀ i ∈ S.set, Premises g (K i) (S.outside O i) ρ ∧ keyOf (K i) = S.key i ∧ Reached g (K i) (s 0 i)) →
  (∀ n i, S.state n i = signerOf (s n i)) → S.GoesOn O Γ (S.Runs g s a) ∧ S.Adds O Γ (S.Runs g s a)

/-! ## Witnesses -/
/-- Some dealt session of two members plays all twelve rounds with replies, and names an attempt. -/
def WholeRun : Prop := ∃ O Γ ρ, ∃ S : Session, S.Dealt O Γ ρ ∧ S.set.length = 2 ∧ (∀ m ≤ 11, S.Played O Γ m ∧ S.Replied m) ∧
  ∃ pick, S.Names O Γ pick
/-- The premises of CodeCompletes hold together for some group, prover and five signers or more. No round need be played. -/
def CodeMet : Prop := Words64 → ∃ (_ : Ext) (g : session.Group) (O : Outside) (ρ : Ranges) (S : Session) (K : ℕ → session.Key)
  (s : ℕ → ℕ → session.Signer), 5 ≤ S.set.length ∧ S.Dealt O (setting g) ρ ∧
    (∀ i ∈ S.set, Premises g (K i) (S.outside O i) ρ ∧ keyOf (K i) = S.key i ∧ Reached g (K i) (s 0 i)) ∧
    ∀ n i, S.state n i = signerOf (s n i)
/-- Control: with all premises but the one on MACs, a session replies up to Pool6 and each member refuses in Pool7. -/
def FalseMac : Prop := ∃ O Γ ρ, ∃ S : Session, S.Prepared O Γ ρ ∧ S.set.length = 2 ∧ (∀ m ≤ 6, S.Played O Γ m) ∧
  (∀ m < 6, S.Replied m) ∧ ∀ i ∈ S.set, S.result 6 i = .error .nobody

end Refine.Glaze
