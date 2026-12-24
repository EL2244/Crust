import Refine.Freshet.Statement.Holds
import Refine.Nilas.Statement.Bodies
/-!
# What the receivers of votes achieve

Claims on the specification alone. The decoder bears its number of false values, a lock opens beside f false ballots and only to
its true polynomial, gathered votes pass the tests of their readers, and T true shares give a signature. The premises on tags,
checks and mixing weights hold except with small chances, which these claims do not bound.
-/
noncomputable section
namespace Refine.Freshet
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut inner pack subVals)

/-- **Decoding.** The decoder finds a polynomial that misses at most half of the points to spare. -/
def Decodes : Prop := ∀ (x : List ℕ) (y : Vals) (d : ℕ) (p : Fq[X]), x.Nodup → (∀ i ∈ x, 1 ≤ i ∧ i ≤ 128) → y.length = x.length →
  p.natDegree ≤ d → 2 * ((List.range x.length).filter fun k => p.eval ((x[k]! : ℕ) : Fq) ≠ y[k]!).length + d + 1 ≤ x.length →
  nearest x y d = some p

variable [Lock] (O : Oracles) (s : Setting)
/-- A polynomial of degree below T in the first variable and at most f in the second, at two numbers. -/
def lockAt (c : Fin s.t → Fin (s.f + 1) → F) (a b : ℕ) : F := ∑ l, ∑ e, c l e * (a : F) ^ l.val * (b : F) ^ e.val
/-- The row of party j in the tally is that of c. -/
def TrueRow (x : Tally) (c : Fin s.t → Fin (s.f + 1) → F) (j : ℕ) : Prop :=
  ∃ b ∈ x.ballot j, b.row = .ofFn fun e => ∑ l, c l e * (j : F) ^ l.val
/-- Party i cast the ballot that c gives it. -/
def Casts (x : Tally) (c : Fin s.t → Fin (s.f + 1) → F) (i : ℕ) : Prop :=
  TrueRow s x c i ∧ ∃ b ∈ x.ballot i, b.check = check O x.dig x.lock i (lockAt s c 0 i) ∧
    ∀ j ∈ s.parties, cut b.tags (10 * (j - 1)) 10 = tag O x.dig x.lock b.spice i j (lockAt s c j i)
/-- **A party casts the ballot of its lock.** From its row of c and its column of c at the base, it writes a ballot that a tally on the
same lock and digest takes, and that c gives it. -/
def BallotsCast : Prop := ∀ (h : Holding) (T : Table) (c : Fin T.s.t → Fin (T.s.f + 1) → F) (x : Tally) (rest : Bytes), T.s.Ok → T.Ok →
  h.me ∈ T.s.parties → x.lock ≤ 1 → x.ballots.length = T.s.n → ¬ x.Has h.me →
  ∃ y, x.add T.s h.me (h.ballot O T x.lock x.dig (.ofFn fun e => ∑ l, c l e * (h.me : F) ^ l.val)
    (T.base.map fun b => lockAt T.s c b h.me) ++ rest) = .ok y ∧ Casts O T.s y c h.me
/-- **A lock opens beside false ballots.** Let all voters but f cast their ballots, and T of them do so. Let no false row fit the
tags of more than T - f/2 - 1 honest voters, and let no set that the call may test make an honest check pass at a false value. Then the
call opens the polynomial at zero, within f/2 + 2 tests, rounded up. -/
def Opens : Prop := ∀ (x : Tally) (c : Fin s.t → Fin (s.f + 1) → F) (corrupt order : List ℕ), s.Ok → x.opened = [] →
  let honest := (x.present s).filter (· ∉ corrupt)
  corrupt.length ≤ s.f → s.t ≤ honest.length → (∀ i ∈ honest, Casts O s x c i) →
  (∀ j ∈ x.present s, ¬ TrueRow s x c j → (honest.filter fun i => ¬ x.Refuses O i j).length + (s.f / 2 + 1) ≤ s.t) →
  (∀ J ∈ firstOf x.Has s.t order :: x.plan O s, ∀ i ∈ honest, x.Passes O i (x.guess s J) →
    valueAt (x.guess s J) i = lockAt s c 0 i) →
  x.ballots.length = s.n → (∀ j, ∀ b ∈ x.ballot j, b.row.length = s.f + 1) →
  let y := x.open O s order
  y.opened.length = s.f + 1 ∧ (∀ i, valueAt y.opened i = lockAt s c 0 i) ∧ y.tests ≤ x.tests + (s.f + 1) / 2 + 2
/-- **A lock opens to its true polynomial alone**, however few honest parties vote, if a check outside the corrupt set passes only
at its true value. -/
def OpensTrue : Prop := ∀ (x : Tally) (c : Fin s.t → Fin (s.f + 1) → F) (corrupt order : List ℕ), s.Ok → x.opened = [] →
  let y := x.open O s order
  corrupt.length ≤ s.f → y.opened ≠ [] → (∀ i ∉ corrupt, y.Fits O i → valueAt y.opened i = lockAt s c 0 i) →
  s.t ≤ (s.parties.filter (y.Fits O)).length ∧ ∀ i, valueAt y.opened i = lockAt s c 0 i
/-- **Named rows are false.** If all voters but f cast their ballots, no true row is named. -/
def NamesFalse : Prop := ∀ (x : Tally) (c : Fin s.t → Fin (s.f + 1) → F) (corrupt : List ℕ), s.Ok → corrupt.length ≤ s.f → x.compared.Nodup →
  (∀ i ∈ x.compared, i ∉ corrupt → Casts O s x c i) → ∀ j ∈ x.falseRows O s, ¬ TrueRow s x c j
/-- The tally is closed, or its polynomial has f + 1 coefficients and fits T checks, as after each call. -/
def Settled (x : Tally) : Prop := x.opened = [] ∨ x.opened.length = s.f + 1 ∧ s.t ≤ (s.parties.filter (x.Fits O)).length
/-- **Other paths meet the same tests.** A caller that reads a head and tests the signatures of T rising members on its bodies, or reads
a card and tests more than f vouches, holds what check gives on the list of these signatures. The crate's check also refuses members that do not fit the
setting, which these paths do not test. -/
def Paths : Prop := ∀ (m : Members) (x : Bytes) (who : List ℕ) (σ : ℕ → Bytes), s.Ok → s.Rising who → (∀ i ∈ who, (σ i).length = 3309) →
  (∀ M, ∀ c ∈ (readClaim O s M x).toOption, who.length = s.t → (∀ i ∈ who, m.Signed O i (c.body O i) (σ i)) →
    checkClaim O s m M (x ++ listHead s who ++ who.flatMap σ) = .ok c.accept) ∧
  ∀ c ∈ (readCard s x).toOption, s.f < who.length → (∀ i ∈ who, m.Signed O i (vouchBody m c.1.tab c.1.terms) (σ i)) →
    checkCard O s m who.length (x.take c.2 ++ listHead s who ++ who.flatMap σ) = .ok c.1
/-- **Gathered notarize votes pass.** The head and the signatures of the named voters on their checks make a notarization. -/
def Notarizes : Prop := ∀ (x : Rows) (m : Members) (M head : Bytes) (order who : List ℕ) (σ : ℕ → Bytes), s.Ok →
  x.tab.length = 64 → x.tally.lock = 0 → x.tally.dig = digest O x.tab M → Settled O s x.tally → (x.open O s order).1 = some (head, who) →
  (∀ i ∈ who, (σ i).length = 3309 ∧ ∀ b ∈ x.tally.ballot i, m.Signed O i (statement x.tab b.check M) (σ i)) →
  checkClaim O s m M (head ++ listHead s who ++ who.flatMap σ) =
    .ok ⟨x.tab, x.tally.dig, salt O x.tally.dig (x.tally.open O s order).opened, M⟩
/-- **A finalization verifies.** With the standards' hashes and ML-DSA (loops cut at the bounds of the crate mldsa), what assemble gives passes the test under the terms of the table. -/
def Verifies : Prop := ∀ (x : Shares) (T : Table) (o : Opened) coins order fin liars, Refine.Nilas.IsReal O.toRange.toOracles →
  T.Ok → o.salt.length = 48 → (x.assemble O T o coins order).1 = some (fin, liars) →
  (⟨T.tab, T.terms⟩ : Carded).Takes Stock o.message fin
/-- **A finalize vote carries its share.** Shares on the same digest take the vote, and under the true polynomial of the lock c the share
in clear is the share of the nonce plus the challenge times the share of the key. -/
def SharesClear : Prop := ∀ (h h' : Holding) (T : Table) (c : Fin T.s.t → Fin (T.s.f + 1) → F) (x : Shares) M o ch vote row, T.s.Ok → T.Ok →
  h.me ∈ T.s.parties → h.finalize O T M o = .ok (vote, h') → o.challenge O T = .ok ch →
  h.parts T ch.place 3 1 = .ok (row, T.base.map fun b => lockAt T.s c b h.me) → x.dig = o.dig → x.tally.ballots.length = T.s.n →
  x.values.length = T.s.n → x.tally.lock = 1 → ¬ x.tally.Has h.me → ∃ y, x.add T.s h.me vote = .ok y ∧ ∀ z : Shares, z.dig = x.dig →
    z.values = y.values → z.clear[h.me - 1]! = false → valueAt z.tally.opened h.me = lockAt T.s c 0 h.me →
    (z.uncover O T.s h.me).values[h.me - 1]! = .ofFn (h.nonceShare T ch.place + scale ch.c (h.keyShare T ch.place))
/-- **T true shares give a finalization.** Let the call open the lock or find it open, and let y hold the shares of the voters P in clear. The
true shares lie on polynomials p of degree e with the response z at the slots, and z gives a signature. Let each set that failed before
hold a false share, and let the weights of the first or of the second mix part each false share from the true one. Then the call gives a
finalization, unless it has searched at this number of shares before. -/
def Finds : Prop := ∀ (x₀ : Shares) (T : Table) (o : Opened) coins order ch (p : ℕ → Fq[X]) (z : Vec 5 Fq), T.s.Ok →
  let s := T.s; let x : Shares := { x₀ with tally := x₀.tally.open O s order }
  let P := x.ranked O s order; let y := P.foldl (Shares.uncover O s) x
  let right (i : ℕ) : Vals := (List.range s.width).map fun k => (p k).eval (i : Fq)
  let d (round : ℕ) := valsG O "freshet/private"
    (coins ++ x.dig ++ le 1 round ++ (y.inClear s).flatMap fun i => le 1 i ++ pack y.values[i - 1]!) 0 (s.width + P.length)
  o.dig = x.dig → o.tab = T.tab → x.tally.opened ≠ [] → o.challenge O T = .ok ch → P.length ≠ x.spent →
  x.tally.ballots.length = s.n → x.values.length = s.n → x.clear.length = s.n → (∀ i ∈ x.inClear s, i ∈ P) →
  (∀ k, (p k).natDegree ≤ s.degree) →
  (∀ i : Fin (5 * 256), (p (256 * (i.divNat / s.slots) + i.modNat)).eval (slot (i.divNat % s.slots)) = z i) →
  (signed (T.terms.keyFor ch.place) ch (z + shiftOf ch.entry.shift)).isSome →
  s.t ≤ (P.filter fun i => y.values[i - 1]! = right i).length →
  (∀ J ∈ x.failed, ∃ i ∈ J, y.values[i - 1]! ≠ right i) →
  (∃ round < 2, ∀ i ∈ P, y.values[i - 1]! ≠ right i → inner y.values[i - 1]! (d round) ≠ inner (right i) (d round)) →
  (x₀.assemble O T o coins order).1.isSome
/-- **The work of a call is bounded**, and each set that it notes as failed gave no signature. -/
def Bounded : Prop := ∀ (x : Shares) (T : Table) (o : Opened) coins order, T.s.Ok → Settled O T.s x.tally →
  x.tally.ballots.length = T.s.n → let y := (x.assemble O T o coins order).2
  y.decodings ≤ x.decodings + 2 * 3877 ∧ y.tally.tests ≤ x.tally.tests + (T.s.f + 1) / 2 + 2 ∧
    ∀ J ∈ y.failed, J ∉ x.failed → ∃ ch ∈ (o.challenge O T).toOption, J.length = T.s.degree + 1 ∧ y.sign ⟨T, o.salt, ch, coins⟩ J = none

end Refine.Freshet
