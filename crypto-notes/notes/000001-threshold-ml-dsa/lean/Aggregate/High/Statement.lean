import Aggregate.High.Statement.Outer
import Aggregate.Statement.Tail
import Aggregate.Statement.Threshold
open Aggregate.Lazy

/-!
# Two-layer Moraine near category 3: its bounds

The bounds end at three assumptions. Ring-LWE is the digest's own instance: degree 4,096, modulus 8380417 * 8257537, a
secret from CBD_1, errors from CBD_6 and one sample for each of 2^64 addresses, or for each read on demand. EUF-CMA is the
game of hedged `Sign_internal` and `Verify_internal` of ML-DSA-65 on all strings, and the forgers put out strings of up to
207 bytes. The inner game on the fixed inner hash has no reduction. That hash is a sponge on Keccak-p[1600, 12], the last
12 rounds of the permutation of SHAKE, with a capacity of 512 bits, digests of 448 bits and a salt of 443 bits. The bound
`b` limits the loops of honest parties, and the verifier's loops have none.

Registration is trusted. It computes the identifier from the true table and draws the salt after the list. Nobody can test
that draw, a salt that a proposer picks voids the proof, and this form takes no hashed salt.

The digest stands in the statement, so a forger does not read the extracted witness (`Unread`). A tester and a player run
the list decoder once (`Decoded`). The calls of honest provers count among the adversary's. Roots, keys and matrices are
free here, and at other matrices than the circuit's the inner game may be easy. That honest aggregates pass is not proved.
-/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Reader Aggregate.Form Digest.Family
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes)
open Fips204 (real)

/-- The scheme with its outer proof. -/
abbrev scheme (F : Fixed) (b : Fips204.Bound) := form F (engine F) b

/-- **The digest decodes,** but for 2^-276 over the trapdoor, for each set of at most 1,024 signers. -/
def Decodes : Prop := digest.Binds (Streams.narrow source) ∧ digest.wide (Streams.narrow source) ≤ 1 / 2 ^ 276

/-- **The bound for classical adversaries** against `U` honest keys, with `n` calls of the outer hash. The extraction error
is paid once. It is 2^-78 at n = 2^128 and 2^-1 at n = 2^192. These figures price that term alone. At the price of `IdealHash`
the inner games add `U n 2^-218`, so these two sum to 2^-70 at n = 2^128 and U = 2^20, with as many
inner as outer calls and beside `U` times the terms of ring-LWE and EUF-CMA. Each reduction draws 2^64 streams, and
`OnDemand` has the form with counted reads. -/
def Headline : Prop := ∀ F b U n (A : (scheme F b).Adversary U), Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ error n + ∑ u, (Streams.lweOf source (_root_.Aggregate.Form.tester A.machine (aim u) (· = u) (Relation F)) +
    (mldsa65 real b).euf .closed (_root_.Aggregate.Form.forger A.machine (aim u) (· = u) u) + _root_.Aggregate.Form.inner (_root_.Aggregate.Form.player A.machine (aim u) (· = u)))

/-- **The bound for quantum adversaries,** with `q` calls of the outer hash in superposition in `d` layers and `n` classical
calls. The forgers run the adversary beside a random function. The testers and players run it beside a compressed
oracle, and ring-LWE is read with quantum random access to its samples. The terms here are classical runs and are not shown to be quantum programs;
`Readers` states the bound at quantum programs, for adversaries that read the table by calls. At the best
`a` and `e` the extraction error is about 2^-13 at `q = d = 2^96`, 2^-69 at `q = 2^96` and `d = 2^40`, and 2^-77 at
`q = d = 2^64`, with at most 2^96 classical calls. These figures price that term alone. Testers and players take about
`(3 d + n) (3 q + 5 n)` comparisons, 2^195 at q = n = 2^96, and the three assumptions are read at that size. So EUF-CMA at
category 3 is a heuristic at all three settings, and no total is priced. -/
def HeadlineQuantum : Prop := ∀ F b U W [Fintype W] K [Fintype (scheme F b).proof.In] [AddCommGroup (scheme F b).proof.Out]
    (A : Quantum.Adversary (scheme F b) U W K) q d n (a e : ℝ), 0 < a → 0 < e → A.Meets q d n →
  let M := A.machine ((core F).keyed Flat3.cv).extract
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.shadow.machine ≤ quantumError a e q d n + ∑ u, (Streams.lweOf source (_root_.Aggregate.Form.tester M (aim u) (· = u) (Relation F)) +
    (mldsa65 real b).euf .closed (_root_.Aggregate.Form.forger A.shadow.machine (aim u) (· = u) u) + _root_.Aggregate.Form.inner (_root_.Aggregate.Form.player M (aim u) (· = u)))

/-- The addresses of the listed keys, and that of the empty key, which stands for an index outside the list. -/
def named (o : Sub) : List Addr := addr [] :: (keys o.list).map addr
open Aggregate.Lazy in
/-- **The classical bound with reductions that make only the entries that are read.** With `t` reads and lists of at most
`L - 1` keys, each tester reads `t + L` entries and its reduction asks for as many samples. -/
def OnDemand : Prop := ∀ F b U n (B : Reader (scheme F b) U), Hashes B.whole n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let P := Streams.pointwise source Addr
  let solver (u : Fin U) := Lazy.mix (shown 1024) 0 (Streams.written source (_root_.Aggregate.Lazy.tester P named B (aim u) (· = u) (Relation F)))
  (advantage B.whole.machine ≤ error n + ∑ u, (Lazy.lwe _ (solver u) +
    (mldsa65 real b).euf .closed (_root_.Aggregate.Lazy.forger P named B (aim u) (· = u) u) + _root_.Aggregate.Form.inner (_root_.Aggregate.Lazy.player named B (aim u) (· = u)))) ∧
  ∀ t L u, B.Reads named t L → (solver u).Calls (fun _ => true) (t + L)

/-- The threshold reading. The members and their weights are those of the list that names the identifier. The check adds
the weights at all set bits, as it reads them from the commitment that it is shown. -/
def tally (F b) (threshold : Sub → ℕ) : Silent.Tally (scheme F b) where
  members o := (keys o.list).toFinset
  weight o (k : Bytes) := (o.list.getD ((keys o.list).idxOf k) ([], 0)).2
  counted o := ∑ j ∈ o.seen.signers, weightOf o.shown j
  threshold := threshold
  message := Sub.msg
/-- **Weights are bound.** A total that meets the threshold, with too little willing or corrupt weight in the list, costs
the extraction term and a forgery of the aggregate. -/
def Weighted : Prop := ∀ F b t U (M : (scheme F b).Machine U), (tally F b t).forged M ≤ unextracted M + advantage M

end Aggregate.High
