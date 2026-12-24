import Aggregate.Trees.Statement.Form
open Aggregate.Lazy

/-!
# Tree Moraine: reductions on demand, weights, and the places of the statement
-/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Reader Aggregate.Form Digest.Family Aggregate.Tree.Rec
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes)
open Fips204 (real)

/-- The addresses of the listed keys, and that of the empty key, which stands for an index outside the list. -/
def named (o : Sub) : List Addr := addr [] :: (keys o.list).map addr
/-- The planted table, entry by entry. -/
def pointwise : Lazy.Pointwise digest :=
  let P := Streams.pointwise source Addr
  { Secret := P.Secret, Coins := P.Coins, trapdoor := P.trapdoor, make := P.make, bump := P.bump }
open Aggregate.Lazy in
/-- **The classical bound with reductions that make only the entries that are read.** With `t` reads and lists of at most
`L - 1` keys, the reduction to ring-LWE asks for at most `t + L` samples. It has content at `onRequest`. -/
def OnDemand : Prop := ∀ F J f b U n (B : Reader (scheme F J f b) U), Hashes B.whole n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let solver (u : Fin U) :=
    Lazy.mix treeRing 0 (Streams.written source (_root_.Aggregate.Lazy.tester pointwise named B (aim u) (· = u) (Relation (fixed F f) J)))
  (advantage B.whole.machine ≤ error n + ∑ u, (Lazy.lwe _ (solver u) +
    (mldsa65 real b).euf .closed (_root_.Aggregate.Lazy.forger pointwise named B (aim u) (· = u) u) + _root_.Aggregate.Form.inner (_root_.Aggregate.Lazy.player named B (aim u) (· = u)))) ∧
  ∀ t L u, B.Reads named t L → (solver u).Calls (fun _ => true) (t + L)

/-- The threshold reading. The members and their weights are those of the list that names the identifier. The check adds
the weights at all set bits, as it reads them from the commitment that it is shown. A list whose weights add to 2^64 or
more is refused at registration, and counts nothing here. -/
def tally (F J f b) (threshold : Sub → ℕ) : Silent.Tally (scheme F J f b) where
  members o := (keys o.list).toFinset
  weight o (k : Bytes) := (o.list.getD ((keys o.list).idxOf k) ([], 0)).2
  counted o := if (o.list.map Prod.snd).sum < 2 ^ 64 then ∑ j ∈ o.seen.signers, weightOf o.shown j else 0
  threshold := threshold
  message := Sub.msg
/-- **Weights are bound.** A total that meets the threshold, with too little willing or corrupt weight in the list, costs
the extraction term and a forgery of the aggregate. -/
def Weighted : Prop := ∀ F J f b t U (M : (scheme F J f b).Machine U),
  (tally F J f b t).forged M ≤ unextracted M + advantage M

/-- **The statement has the places that the circuit reads.** The last clause gives these places for
the system byte 173 at depth 3. -/
def Places : Prop := ∀ F J (x : Claim), x.Fits F J → let c := sizeOf (KeyLists.listSize x.shown); let st := x.statement F
  st.length = length x.cls ∧ (st.drop 32).take 184 = x.words.take 184 ∧
    setAt (fun i => (st.getD i 0).val) 216 c.words = x.signers ∧
    (st.drop c.message).take 27 = (MessageClaim.selWords x.msg).map BitVec.toFin ∧
    (st.drop c.lowerKey).take 7 = List.ofFn (F.middleKey c) ∧ (st.getD c.bound 0).val = 64 + 2 * x.depth ∧
    (x.cls = 173 → x.depth = 3 → c.message = 232 ∧ c.lowerKey = 259 ∧ c.bound = 266 ∧ st.getD 266 0 = 70)

end Aggregate.Tree
