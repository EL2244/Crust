import Refine.Freshet.Statement.Votes
/-!
# Freshet on bytes: gathering votes, decoding and steering

A receiver gathers the rows of a lock until T checks fit one polynomial, and the shares of a response until they give a
signature. All data are public but for the receiver's coins.
-/
noncomputable section
namespace Refine.Freshet.Spec
open Common Rust Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut pack unpack lagrange points blend inner subVals shuffled)
open Refine.QuorumLock (turns trim)

/-! ## Decoding by the extended Euclidean algorithm -/

/-- Steps of Euclid's algorithm on (high, low), with the factors of the second start value, while twice the degree of low
is above b, for a given number of steps at most. The decoder gives one step for each point, which is enough, since low starts with a degree below the number of
points and each step lowers it. -/
def euclid (b : ℕ) : ℕ → Fq[X] → Fq[X] → Fq[X] → Fq[X] → Fq[X] × Fq[X]
  | 0, _, low, _, factor => (low, factor)
  | k + 1, high, low, earlier, factor =>
    if b < 2 * low.natDegree then euclid b k low (high % low) factor (earlier - high / low * factor) else (low, factor)
/-- The decoder of Gao for the values y at the parties x and the degree d. -/
def nearest (x : List ℕ) (y : Vals) (d : ℕ) : Option Fq[X] :=
  let r := euclid (x.length + d) x.length (x.map fun a : ℕ => X - C (a : Fq)).prod
    (Lagrange.interpolate (Finset.range x.length) (fun k => (x[k]! : Fq)) fun k => y[k]!) 0 1
  if r.1 % r.2 = 0 ∧ (r.1 / r.2).natDegree ≤ d then some (r.1 / r.2) else none

/-! ## The rows of one lock -/
variable [Lock] (O : Oracles) (s : Setting)

structure Ballot where (check spice : Bytes) (row : List F) (tags : Bytes)
/-- Check, spice, row and tags from the head of a vote. -/
def readBallot (lock : ℕ) (vote : Bytes) : Except Abort Ballot := do
  let a := if lock = 0 then 32 else 24
  let row ← readElems vote (a + 16) (s.f + 1)
  pure ⟨vote.take a, cut vote a 16, row, cut vote (a + 16 + s.rowLen) (10 * s.n)⟩
/-- The ballots on one digest, the parties that the last search compared, the opened polynomial or nothing, and the count of
tests. -/
structure Tally where
  (lock : ℕ) (dig : Bytes) (ballots : List (Option Ballot)) (compared : List ℕ) (opened : List F) (tests : ℕ)
/-- The distinct entries of a list that meet p, in order, up to n of them. -/
def firstOf (p : ℕ → Prop) (n : ℕ) (order : List ℕ) : List ℕ :=
  order.foldl (fun found i => if found.length < n ∧ p i ∧ i ∉ found then found ++ [i] else found) []
namespace Tally
def new (lock : ℕ) (dig : Bytes) : Tally := ⟨lock, dig, .replicate s.n none, [], [], 0⟩
variable (x : Tally)
def ballot (i : ℕ) : Option Ballot := if i = 0 then none else x.ballots[i - 1]!
def Has (i : ℕ) : Prop := (x.ballot i).isSome
/-- Takes the first ballot of party i. -/
def add (i : ℕ) (vote : Bytes) : Except Abort Tally :=
  if i = 0 ∨ s.n < i then .error .Malformed
  else if x.Has i then .error .Voted
  else do pure { x with ballots := x.ballots.set (i - 1) (some (← readBallot s x.lock vote)) }
def present : List ℕ := s.parties.filter x.Has
/-- The check of party i fits the polynomial p. -/
def Passes (i : ℕ) (p : List F) : Prop := ∃ b ∈ x.ballot i, b.check = check O x.dig x.lock i (valueAt p i)
def Fits (i : ℕ) : Prop := x.opened ≠ [] ∧ x.Passes O i x.opened
/-- Voter i rejects the row of j. -/
def Refuses (i j : ℕ) : Prop := ∃ b ∈ x.ballot i, ∃ c ∈ x.ballot j,
  cut b.tags (10 * (j - 1)) 10 ≠ tag O x.dig x.lock b.spice i j (valueAt c.row i)
/-- The rows of the parties J, interpolated at 0. -/
def guess (J : List ℕ) : List F := (List.range (s.f + 1)).map fun e =>
  carry (J.map fun j => ((x.ballot j).map (·.row[e]!)).getD 0) (lagrange (points J) 0)
/-- T checks fit the polynomial that the rows of J give. -/
def Keeps (J : List ℕ) : Prop := s.t ≤ (s.parties.filter (x.Passes O · (x.guess s J))).length
/-- The sets that the search of the quorum lock tests, each in rising order. -/
def plan : List (List ℕ) :=
  let R (i j : Fin s.n) := x.Refuses O (i + 1) (j + 1)
  (turns R s.t (s.f / 2 + 1) s.n (trim R s.t s.n (Finset.univ.filter fun i => x.Has (i + 1)))).map fun J =>
    s.parties.filter fun i => ∃ j ∈ J, j.val + 1 = i
/-- The tally after the search, which tests the sets of the plan up to the first that is kept. -/
def search : Tally :=
  let k := (x.plan O s).findIdx (x.Keeps O s)
  { x with compared := x.present s, opened := ((x.plan O s)[k]?.map (x.guess s)).getD [],
           tests := x.tests + min (k + 1) (x.plan O s).length }
/-- The tally after a call to open. The first T parties of the order are tried first, unless a search has run. -/
def «open» (order : List ℕ) : Tally :=
  let J := firstOf x.Has s.t order
  if x.opened ≠ [] ∨ (x.present s).length < s.t then x
  else if J.length = s.t ∧ x.compared = [] then
    if x.Keeps O s J then { x with opened := x.guess s J, tests := x.tests + 1 } else { x with tests := x.tests + 1 }.search O s
  else x.search O s
/-- The parties whose row more than f voters rejected in a search. -/
def falseRows : List ℕ :=
  s.parties.filter fun j => s.f < (x.compared.filter fun i => j ∈ x.compared ∧ x.Refuses O i j).length
end Tally

/-! ## Notarize votes -/

structure Rows where (tab : Bytes) (tally : Tally)
def Rows.new (tab M : Bytes) : Rows := ⟨tab, .new s 0 (digest O tab M)⟩
def Rows.add (x : Rows) (i : ℕ) (vote : Bytes) : Except Abort Rows :=
  if vote.length ≠ s.firstLen then .error .Malformed else do pure { x with tally := ← x.tally.add s i vote }
/-- The head of the notarization and the T lowest voters whose check passes. -/
def Rows.open (x : Rows) (order : List ℕ) : Option (Bytes × List ℕ) × Rows :=
  let y := x.tally.open O s order
  (if y.opened = [] then none else some (x.tab ++ encs y.opened, (s.parties.filter (y.Fits O)).take s.t), { x with tally := y })

/-! ## Finalize votes -/

/-- X^g, for g below 512. -/
def power (g : ℕ) (k : Fin 256) : Fq := if k.val = g % 256 then (if 256 ≤ g then -1 else 1) else 0
/-- The shift (X^a, X^b, 0, 0, 0) for the number a + 512 b. -/
def shiftOf (shift : ℕ) : Vec 5 Fq := fun i =>
  if i.divNat = 0 then power (shift % 512) i.modNat else if i.divNat = 1 then power (shift / 512) i.modNat else 0
/-- The signature on the response z, if the hints fit and FIPS 204's verifier takes it, with the standard's hashes and loops cut at the bounds of the crate mldsa. -/
def signed (pk : Bytes) (ch : Challenge) (z : Vec 5 Fq) : Option Bytes := open Fips204 Refine.Mldsa in do
  let A ← expandA ml65 real used (pkDecode ml65 pk).1
  let σ ← assembleOn ml65 A (Vector.ofFn ch.c) pk (ch.ct.take 48) (ofVec z) (ofVec fun i => ((ch.entry.w1 i).val : ℤ))
  if verifyMu ml65 real used pk ch.mu σ = some true then some σ else none
/-- All rising choices of g numbers from a to below m, in lexicographic order. -/
def choices : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | g + 1, a, m => (List.range' a (m - a)).flatMap fun c => (choices g (c + 1) m).map (c :: ·)
/-- The points without the chosen members of group r, or none if the group is too small. Member c of group r stands at
place r + c groups. -/
def without (P choice : List ℕ) (r groups : ℕ) : List ℕ :=
  if ∀ c ∈ choice, r + groups * c < P.length then
    ((List.range P.length).filter fun k => ∀ c ∈ choice, k ≠ r + groups * c).map (P[·]!) else []

/-- The rows, the values of each party under their pad or in clear, the sets of voters that gave no signature, how often a
polynomial has met T voters, the number of shares at which all guesses have failed, and the count of decodings. -/
structure Shares where
  (dig : Bytes) (tally : Tally) (values : List Vals) (clear : List Bool) (failed : List (List ℕ)) (met spent decodings : ℕ)
/-- What one call to assemble holds fixed. -/
structure Task where (T : Table) (salt : Bytes) (ch : Challenge) (coins : Bytes)
/-- A step of the search: the signature if one is made, the voters on the last polynomial, and the state. -/
structure Try where (made : Option Bytes) (fit : List ℕ) (x : Shares)
namespace Shares
def new (tab M : Bytes) : Shares :=
  ⟨digest O tab M, .new s 1 (digest O tab M), .replicate s.n [], .replicate s.n false, [], 0, 0, 0⟩
variable (x : Shares)
def add (i : ℕ) (vote : Bytes) : Except Abort Shares :=
  if vote.length ≠ s.secondLen then .error .Malformed else
  match unpack (vote.drop (vote.length - s.shareLen)) s.width with
  | .error _ => .error .Malformed
  | .ok v => do pure { x with tally := ← x.tally.add s i vote, values := x.values.set (i - 1) v }
/-- Takes the pad off the share of voter i, unless it is in clear. -/
def uncover (i : ℕ) : Shares :=
  if x.clear[i - 1]! then x else { x with
    values := x.values.set (i - 1) (subVals x.values[i - 1]! (pad O x.dig i (valueAt x.tally.opened i) s.width))
    clear := x.clear.set (i - 1) true }
/-- The voters whose check passes, those of the order first. -/
def ranked (order : List ℕ) : List ℕ :=
  let P := firstOf (x.tally.Fits O) s.n order
  P ++ s.parties.filter fun i => x.tally.Fits O i ∧ i ∉ P
/-- The response that the shares of the first e + 1 points give at the slots. -/
def response (P : List ℕ) : Vec 5 Fq := fun i =>
  let J := P.take (s.degree + 1)
  (blend (J.map (x.values[· - 1]!)) (lagrange (points J) (slot (i.divNat % s.slots))) (256 * (i.divNat / s.slots)) 256)[i.modNat.val]!
/-- The finalization that these shares give: the salt and the signature. -/
def sign (k : Task) (P : List ℕ) : Option Bytes :=
  (signed (k.T.terms.keyFor k.ch.place) k.ch (x.response k.T.s P + shiftOf k.ch.entry.shift)).map (k.salt ++ ·)
def inClear : List ℕ := s.parties.filter (x.clear[· - 1]!)
/-- The voters in clear whose mixed value y lies on the polynomial that the kept points give. -/
def decode (kept : List ℕ) (y : ℕ → Fq) : List ℕ :=
  if kept = [] then [] else match nearest kept (kept.map y) s.degree with
    | some p => (x.inClear s).filter fun i => p.eval (i : Fq) = y i
    | none => []
/-- Decodes the kept points, and signs from T or more voters on one polynomial, unless they hold a set that has failed. -/
def attempt (k : Task) (kept : List ℕ) (y : ℕ → Fq) : Try :=
  let fit := x.decode k.T.s kept y
  let x := { x with decodings := x.decodings + if kept = [] then 0 else 1 }
  if fit.length < k.T.s.t then ⟨none, fit, x⟩ else
  let x := { x with met := x.met + 1 }
  if ∃ J ∈ x.failed, J ⊆ fit then ⟨none, fit, x⟩ else
  match x.sign k fit with
  | some σ => ⟨some σ, fit, x⟩
  | none => ⟨none, fit, { x with failed := x.failed ++ [fit.take (k.T.s.degree + 1)] }⟩
/-- One mix of the shares. It erases g points and decodes the rest: first the last points, then each choice of g members of
one group of the shuffled points. It stops at a signature, or at a polynomial that misses too few points for another one to
fit T. -/
def guess (k : Task) (round : ℕ) (P : List ℕ) : Try :=
  let s := k.T.s; let all := P.length; let g := all + s.degree + 1 - 2 * s.t
  let d := valsG O "freshet/private"
    (k.coins ++ x.dig ++ le 1 round ++ (x.inClear s).flatMap fun i => le 1 i ++ pack x.values[i - 1]!) 0 (s.width + all)
  let y (i : ℕ) := inner x.values[i - 1]! d
  let groups := if g < 2 then all else (all - s.t - 1) / (g - 1)
  let within := choices g 0 ((all + groups - 1) / groups)
  let order := shuffled P (fun j => d[s.width + j]!.val) all
  (List.range (groups * within.length)).foldl (fun r j =>
      if 0 < g ∧ r.made = none ∧ r.fit.length + s.t ≤ all + s.degree then
        r.x.attempt k (without order within[j / groups * 10007 % within.length]! (j % groups) groups) y else r)
    (x.attempt k (P.take (all - g)) y)
/-- The finalization, and the voters whose share missed the decoded polynomial. -/
def assemble (T : Table) (o : Opened) (coins : Bytes) (order : List ℕ) : Option (Bytes × List ℕ) × Shares :=
  let s := T.s
  if o.dig ≠ x.dig ∨ o.tab ≠ T.tab then (none, x) else
  let x := { x with tally := x.tally.open O s order }
  if x.tally.opened = [] then (none, x) else
  match o.challenge O T with
  | .error _ => (none, x)
  | .ok ch =>
    let k : Task := ⟨T, o.salt, ch, coins⟩; let P := x.ranked O s order
    if P.length = x.spent then (none, x) else
    let x := (P.take (s.degree + 1)).foldl (uncover O s) x
    match x.sign k P with
    | some σ => (some (σ, []), x)
    | none =>
      let x := P.foldl (uncover O s) x
      let r := x.guess O k 0 P
      let r := if r.made = none ∧ x.met < r.x.met then r.x.guess O k 1 P else r
      match r.made with
      | some σ => (some (σ, (r.x.inClear s).filter (· ∉ r.fit)), r.x)
      | none => (none, { r.x with spent := P.length })
end Shares

/-! ## Steering -/

/-- Column c of the matrix. -/
def column (A : Mat) (c : Fin 5) : Vec 6 Fq := fun i => A i.divNat c i.modNat
/-- The place of x in its cell, in units of 2^-16 cells. -/
def phase (x : Fq) : ℕ := x.val * 2 ^ 20 / (q - 1) % 2 ^ 16
def phases (w : Vec 6 Fq) (i : Fin 6) : List ℕ := List.ofFn fun j : Fin 256 => phase (w (finProdFinEquiv (i, j)))
/-- The places of a polynomial, their negatives, and the places again. -/
def unrolled (p : List ℕ) : List ℕ := p ++ p.map (fun y => (2 ^ 16 - y) % 2 ^ 16) ++ p
/-- The first of the candidates (score, value) with the least score below 2^32 - 1, or the value 0. -/
def least (l : List (ℕ × ℕ)) : ℕ × ℕ := l.foldl (fun b c => if c.1 < b.1 then c else b) (2 ^ 32 - 1, 0)
/-- The least score among the 512 rotations of the first column, and its exponent. -/
def best (A : Mat) (w : Vec 6 Fq) : ℕ × ℕ := least ((List.range 512).map fun a =>
  ((∑ i, O.score (phases w i) (cut (unrolled (phases (column A 0) i)) (512 - a) 256)) % 2 ^ 32, a))
/-- The entry for the commitment w of this nonce, under the best of 512 times count shifts. -/
def steer (A : Mat) (nonce : ℕ) (w : Vec 6 Fq) (count : ℕ) : Entry :=
  let shift := (least ((List.range count).map fun b : ℕ =>
    let r := best O A (w + rot b (column A 1)); (r.1, 512 * b + r.2))).2
  ⟨nonce, shift, highBits (w + rot (shift % 512 : ℕ) (column A 0) + rot (shift / 512 : ℕ) (column A 1))⟩

end Refine.Freshet.Spec
