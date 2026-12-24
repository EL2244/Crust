import Adaptive.Records.Statement.Signing

/-! # Robust Pingo: pair disputes (Lemma D of proofs/pingo-robust.md)

A *question* is a value `a = a₀ + Σ a_ℓ` that both ends of a pair compute from public bytes and from *leaves* under the root of the pair. The owner sent `a`, and the
other end found another value. Each signs a claim on the digest `D` of the question, and goes on only with the claim of the far end (the *gate*). A referee then halves the list
of terms down to one leaf, which the ends open against the root in the record.

* With an honest coordinator as the referee: `NoFrame` is part (b), `Named` is part (c), and `Rounds` gives the last column of Table 1.
* Against any coordinator: `Gates` is the first sentence of part (a), and `Certificates` is the rest of part (b). Each costs one term of EUF-CMA for each party and a clash of the hash, and `Signatures` counts the signatures.

**Model.** The hash is any fixed family of functions, and a *clash* is a pair of inputs with one digest that the run exhibits. No named problem and no number stand for its chance. An honest
end reads only the leaves that its store holds under the root of this pair, so all that it sends past a gate is a function of these and of public values. No claim says more on secrecy. Cuts
follow section 8 of specs/pingo-robust.md. In the game the adversary names the record once, at any time after it has seen the keys for claims: the name `sid` in
the labels, all roots and all stores.
An honest party signs a claim on each question on which the second computation of step 1 passes. The protocol also asks that it has sent or tested this question, which only removes moves.

**Premises.** Two honest ends hold the same leaves (K1). At the referee an honest end has passed its second computation, so its root is the one in the record ((A3)) and an owner's value is the true
one (Lemma O (c) or 1 (a), not joined here), and its claim was signed and verifies. That each leaf under a root belongs to a group with both ends, or is their row, is how stores are formed, and is not
stated. A question holds the name of the key and is its own code. One list of keys serves one record. In proofs/pingo-robust.md the keys for claims last over
`R` key generations, and `Statement/Many`
has many records. Corruption is static, the game draws the keys for claims, the scheme is any one, and rejected tries of its signer are not in view.
**Left out:** links and single use of states, the questions of Table 1 as formulas, faults of a store, names that rest on the coordinator's own tests, and the steps P1
to P3 on a failed pool. The queue of Theorem 2 (d) is `RobustTables.Events`. -/
noncomputable section
namespace Pingo.Robust.Pair
open Finset Function Classical Common
open Adaptive.Records (Scheme)

/-! ## Trees -/
/-- The inputs of the hash in the tree of a pair: a leaf at its place, or a node at its height and place. -/
inductive Input (Leaf Dg : Type) | leaf (k : ℕ) (x : Leaf) | node (d k : ℕ) (x y : Dg)
section Trees
variable {Leaf Dg : Type} (h : Input Leaf Dg → Dg) (own : ℕ → Leaf)
/-- The input at height `d` and place `k` of the tree over the leaves `own`. -/
def built : (d k : ℕ) → Input Leaf Dg
  | 0, k => .leaf k (own k)
  | d + 1, k => .node d k (h (built d (2 * k))) (h (built d (2 * k + 1)))
/-- The siblings of place `k`, from the leaves up. -/
def path (depth k : ℕ) : List Dg := (List.range depth).map fun d => h (built h own d (k / 2 ^ d ^^^ 1))
/-- The inputs that the test of a path hashes, from the input `x` at height `d` and place `k` up to the root. -/
def climb : (d k : ℕ) → Input Leaf Dg → List Dg → List (Input Leaf Dg)
  | _, _, x, [] => [x]
  | d, k, x, y :: l => x :: climb (d + 1) (k / 2) (if k % 2 = 0 then .node d (k / 2) (h x) y else .node d (k / 2) y (h x)) l
/-- The leaf and its path give the root. -/
def Opens (depth : ℕ) (root : Dg) (k : ℕ) (o : Leaf × List Dg) : Prop :=
  k < 2 ^ depth ∧ o.2.length = depth ∧ ∃ x ∈ (climb h 0 k (.leaf k o.1) o.2).getLast?, h x = root
/-- An input of this test and another input of the tree over `own` have one digest. -/
def Clash (depth k : ℕ) (o : Leaf × List Dg) : Prop :=
  ∃ x ∈ climb h 0 k (.leaf k o.1) o.2, ∃ d ≤ depth, ∃ p < 2 ^ (depth - d), x ≠ built h own d p ∧ h x = h (built h own d p)
end Trees

/-! ## Questions, ends and the referee -/
/-- Questions with their ends, number of leaves, places in the tree, public part, owner's value and terms, and the record of roots. -/
structure Setting (N : ℕ) where
  (Question Leaf Dg Val : Type) [group : AddCommGroup Val]
  (owner other : Question → Fin N) (count : Question → ℕ) (place : Question → ℕ → ℕ) (base value : Question → Val)
  term : Question → ℕ → Leaf → Val
  (depth : ℕ) (hash : Sym2 (Fin N) → Input Leaf Dg → Dg) (root : Sym2 (Fin N) → Dg) (digest : Question → Dg)
attribute [instance] Setting.group
/-- The number of rounds for `n` leaves, and the number of parts in a round. -/
def rounds (n : ℕ) : ℕ := Nat.clog 81 n
def width (n : ℕ) : ℕ := sInf {w | n ≤ w ^ rounds n}

namespace Setting
variable {N : ℕ} (S : Setting N) (q : S.Question)
/-- The end in a role: `false` for the owner and `true` for the other end. -/
def party (role : Bool) : Fin N := if role then S.other q else S.owner q
def pair : Sym2 (Fin N) := s(S.owner q, S.other q)
/-- The ends differ, and the leaves are places of the tree. -/
def Valid : Prop := S.owner q ≠ S.other q ∧ 0 < S.count q ∧ ∀ k < S.count q, S.place q k < 2 ^ S.depth
variable (own : ℕ → S.Leaf)
/-- The sum of the terms from number `a` on, for at most `len` leaves. -/
def sum (a len : ℕ) : S.Val := ∑ k ∈ Ico a (min (a + len) (S.count q)), S.term q k (own (S.place q k))
/-- The second computation before a claim: the own leaves give the root, and the terms give `a` at the owner and another value at the other end. -/
def Retests (role : Bool) : Prop := S.hash (S.pair q) (built (S.hash (S.pair q)) own S.depth 0) = S.root (S.pair q) ∧
  (S.base q + S.sum q own 0 (S.count q) = S.value q ↔ role = false)
/-- The sums of the parts, when `r` more rounds follow and the range begins at `a`. -/
def parts (r a : ℕ) : Fin (width (S.count q)) → S.Val := fun i => S.sum q own (a + i * width (S.count q) ^ r) (width (S.count q) ^ r)
/-- The own leaf with the number `k`, and its path. -/
def opening (k : ℕ) : S.Leaf × List S.Dg := (own (S.place q k), path (S.hash (S.pair q)) own S.depth (S.place q k))
/-- What an end replies, or nothing: whether its claim verifies, its value, its sums on each request, and its opening. Parts past the last leaf count as empty sums. -/
structure Replies where
  (claim : Option Prop) (value : Option S.Val) (sums : ℕ → ℕ → Option (Fin (width (S.count q)) → S.Val)) (opens : ℕ → Option (S.Leaf × List S.Dg))
/-- The replies of an honest end. -/
def honest : S.Replies q :=
  ⟨some True, some (S.base q + S.sum q own 0 (S.count q)), fun r a => some (S.parts q own r a), fun k => some (S.opening q own k)⟩
/-- The roles that are named, and those that are late. -/
structure Verdict where (named late : Bool → Prop)
variable {q} (E : Bool → S.Replies q)
/-- Halving and opening, with `r` rounds left, the range from `a` on and the last claims `c`. A part past the last leaf must be zero. -/
def halve : (r a : ℕ) → (Bool → S.Val) → Verdict
  | 0, a, c => let ok o := Opens (S.hash (S.pair q)) S.depth (S.root (S.pair q)) (S.place q a) o
    ⟨fun e => (∃ o ∈ (E e).opens a, ¬ ok o) ∨ ∃ e', ∃ o ∈ (E e').opens a, ok o ∧ S.term q a o.1 ≠ c e, fun e => (E e).opens a = none⟩
  | r + 1, a, c => let s e := ((E e).sums r a).getD 0
    let bad e := ∑ i, s e i ≠ c e ∨ ∃ i, S.count q ≤ a + i.val * width (S.count q) ^ r ∧ s e i ≠ 0
    if h : (∀ e, (E e).sums r a ≠ none ∧ ¬ bad e) ∧ ∃ i, s false i ≠ s true i then
      let i := Fin.find _ h.2; halve r (a + i * width (S.count q) ^ r) (s · i)
    else ⟨fun e => (E e).sums r a ≠ none ∧ bad e, fun e => (E e).sums r a = none⟩
/-- The referee. A complaint that fails makes its sender late, and a claim of the owner that fails names it. -/
def referee : Verdict :=
  if (E true).claim ≠ some True then ⟨fun _ => False, (· = true)⟩
  else if (E false).claim ≠ some True then ⟨fun e => e = false ∧ (E e).claim ≠ none, fun e => e = false ∧ (E e).claim = none⟩
  else (E true).value.elim ⟨fun _ => False, (· = true)⟩ fun v => if v = S.value q then ⟨(· = true), fun _ => False⟩
    else S.halve E (rounds (S.count q)) 0 fun e => (if e then v else S.value q) - S.base q
end Setting

/-- **Lemma D (b), at the referee.** An honest end that has passed its second computation and answers is neither named nor late, whatever the far end replies, unless an opening of the far end clashes with the own tree. -/
def NoFrame : Prop := ∀ (N : ℕ) (S : Setting N) (q : S.Question) (own : ℕ → S.Leaf) (E : Bool → S.Replies q) (e : Bool), S.Valid q →
  E e = S.honest q own → S.Retests q own e →
  (¬ (S.referee E).named e ∧ ¬ (S.referee E).late e) ∨
    ∃ k < S.count q, ∃ o ∈ (E !e).opens k, Clash (S.hash (S.pair q)) own S.depth (S.place q k) o

/-- **Lemma D (c).** Each dispute ends with an end that is named or late. By `NoFrame` it is not honest but for a clash, and two ends with the same leaves never both pass the second computation. -/
def Named : Prop := ∀ (N : ℕ) (S : Setting N) (q : S.Question), S.Valid q →
  (∀ E : Bool → S.Replies q, ∃ e, (S.referee E).named e ∨ (S.referee E).late e) ∧ ∀ own, ¬ (S.Retests q own false ∧ S.Retests q own true)

/-- **The rounds.** A round has at most 81 parts and the parts cover the leaves. At 25 parties a question on sets inside `S` takes two rounds, also with the leaf of the pair, a tie three and a pool key none. -/
def Rounds : Prop := (∀ n, 0 < n → width n ≤ 81 ∧ n ≤ width n ^ rounds n) ∧
  rounds ((17 - 2).choose (9 - 2)) = 2 ∧ rounds ((17 - 2).choose (9 - 2) + 1) = 2 ∧ rounds ((25 - 2).choose (9 - 2) + 1) = 3 ∧ rounds 1 = 0

/-! ## Signed claims, against any coordinator -/
/-- What is signed: a claim, a last claim with the number of the leaf and its term, or a text under another tag. -/
inductive Text (N : ℕ) (Dg Val : Type)
  | claim (signer far : Fin N) (role : Bool) (D : Dg) | last (signer far : Fin N) (role : Bool) (D : Dg) (k : ℕ) (t : Val) | other (x : Bytes)
/-- The corrupt parties, the code of texts, and the hash under each name `sid`. -/
structure World {N : ℕ} (S : Setting N) where
  (corrupt : Finset (Fin N)) (code : Text N S.Dg S.Val → Bytes) (Sid : Type) (hashes : Sid → Sym2 (Fin N) → Input S.Leaf S.Dg → S.Dg)

namespace World
variable {N : ℕ} {S : Setting N} (W : World S) (Γ : Scheme)
/-- The name in the labels, the roots, and the leaves that each party holds under each pair. -/
structure Record where (sid : W.Sid) (root : Sym2 (Fin N) → S.Dg) (store : Fin N → Sym2 (Fin N) → ℕ → S.Leaf)
namespace Record
variable {W} (r : W.Record)
/-- The setting with this record. -/
abbrev setting : Setting N := { S with hash := W.hashes r.sid, root := r.root }
/-- Honest ends of a pair hold the same leaves. -/
def Ok : Prop := ∀ i ∉ W.corrupt, ∀ l ∉ W.corrupt, r.store i s(i, l) = r.store l s(i, l)
/-- The leaves of an end. -/
def own (q : S.Question) (e : Bool) : ℕ → S.Leaf := r.store (S.party q e) (S.pair q)
/-- An honest end of a valid question whose second computation passes. -/
def Stands (q : S.Question) (e : Bool) : Prop := S.party q e ∉ W.corrupt ∧ S.Valid q ∧ r.setting.Retests q (r.own q e) e
end Record
def claim (q : S.Question) (e : Bool) : Bytes := W.code (.claim (S.party q e) (S.party q !e) e (S.digest q))
def last (q : S.Question) (e : Bool) (k : ℕ) (t : S.Val) : Bytes := W.code (.last (S.party q e) (S.party q !e) e (S.digest q) k t)
/-- The steps of an end. The owner's claim holds the complaint, which is its gate. -/
inductive Step
  | complain (q : S.Question) | gate (q : S.Question) (e : Bool) (σ : Γ.Sig)
  | sums (q : S.Question) (e : Bool) (r a : ℕ) | opens (q : S.Question) (e : Bool) (k : ℕ)
/-- What the adversary asks. -/
inductive Act | keys | secret (i : Fin N) | record (r : W.Record) | step (x : Step (S := S) Γ) | other (i : Fin N) (x : Bytes)
variable (S) in
inductive Answer
  | refused | keys (k : Fin N → Γ.PK) | secret (k : Γ.SK) | signed (σ : Option Γ.Sig) | value (v : S.Val) | sums (v : List S.Val)
  | opened (o : S.Leaf × List S.Dg) (σ : Option Γ.Sig)
/-- The record, the questions with a claim of an honest end, and the ends that have passed their gate. -/
structure State where (record : Option W.Record) (claimed passed : List (S.Question × Bool))
variable {Γ} {G : Type} {RG : G → Type}
abbrev Code (Γ : Scheme) (N : ℕ) (RG : G → Type) := Prog (G ⊕ Γ.Call N) (Two RG (Scheme.Call.Reply Γ N))
def service (x : Γ.Call N) : Code Γ N RG x.Reply := call (R := Two RG (Scheme.Call.Reply Γ N)) (.inr x)
/-- The honest ends, under the record `r`. -/
def ends (r : W.Record) : Step (S := S) Γ → W.State → Code Γ N RG (Answer S Γ × W.State)
  | .complain q, s => if r.Stands q true then
      (fun σ => (.signed σ, { s with claimed := (q, true) :: s.claimed })) <$> service (.sign (S.party q true) (W.claim q true)) else pure (.refused, s)
  | .gate q e σ, s => do
    if r.Stands q e ∧ (e → (q, e) ∈ s.claimed) ∧ (← service (.check (S.party q !e) (W.claim q !e) σ)) then
      if e then pure (.value (S.base q + S.sum q (r.own q e) 0 (S.count q)), { s with passed := (q, e) :: s.passed })
      else (fun σ => (.signed σ, { s with claimed := (q, e) :: s.claimed, passed := (q, e) :: s.passed })) <$>
        service (.sign (S.party q e) (W.claim q e))
    else pure (.refused, s)
  | .sums q e n a, s => pure (if (q, e) ∈ s.passed then .sums (List.ofFn (S.parts q (r.own q e) n a)) else .refused, s)
  | .opens q e k, s => if (q, e) ∈ s.passed ∧ k < S.count q then
      (fun σ => (.opened (r.setting.opening q (r.own q e) k) σ, s)) <$>
        service (.sign (S.party q e) (W.last q e k (S.term q k (r.own q e (S.place q k)))))
    else pure (.refused, s)
/-- The honest parties. -/
def parties : (x : G ⊕ W.Act Γ) → W.State → Code Γ N RG (Two RG (fun _ => Answer S Γ) x × W.State)
  | .inl y, s => (·, s) <$> call (R := Two RG (Scheme.Call.Reply Γ N)) (.inl y)
  | .inr .keys, s => (fun k => (.keys k, s)) <$> service .keys
  | .inr (.secret i), s => if i ∈ W.corrupt then (fun k => (.secret k, s)) <$> service (.show i) else pure (.refused, s)
  | .inr (.record r), s => pure (.refused, { s with record := s.record.or (some r) })
  | .inr (.step x), s => s.record.elim (pure (.refused, s)) fun r => W.ends r x s
  | .inr (.other i x), s => (fun σ => (.signed σ, s)) <$> service (.sign i (W.code (.other x)))
variable (S Γ) in
/-- A certificate: the question, the role of the signer, the number of the leaf, the term, the last claim, the leaf and the path. -/
structure Cert where (q : S.Question) (e : Bool) (k : ℕ) (t : S.Val) (σ : Γ.Sig) (o : S.Leaf × List S.Dg)
/-- The judge names the signer, if the last claim verifies. -/
def Record.Names {W : World S} (r : W.Record) (c : Cert S Γ) : Prop := S.Valid c.q ∧ c.k < S.count c.q ∧
  Opens (W.hashes r.sid (S.pair c.q)) S.depth (r.root (S.pair c.q)) (S.place c.q c.k) c.o ∧ S.term c.q c.k c.o.1 ≠ c.t
variable (B : Prog (G ⊕ W.Act Γ) (Two RG fun _ => Answer S Γ) (Cert S Γ))
/-- One run: the certificate, the state of the parties, and whether the last claim verifies. -/
def play : Code Γ N RG (Cert S Γ × W.State × Prop) := do
  let (c, s) ← B.serve W.parties ⟨none, [], []⟩
  pure (c, s, ← service (.check (S.party c.q c.e) (W.last c.q c.e c.k c.t) c.σ))
/-- An end has passed its gate though the far end is honest. -/
def falls : Code Γ N RG Prop := (fun y => ∃ r ∈ y.2.1.record, r.Ok ∧ ∃ x ∈ y.2.1.passed, S.party x.1 (!x.2) ∉ W.corrupt) <$> W.play B
/-- The certificate names an honest party. -/
def frames : Code Γ N RG Prop := (fun y => ∃ r ∈ y.2.1.record, y.2.2 ∧ r.Names y.1 ∧ S.party y.1.q y.1.e ∉ W.corrupt) <$> W.play B
/-- Two questions of the run have one digest, or the opening in the certificate clashes with the tree of its signer. -/
def clashes : Code Γ N RG Prop := (fun y => (∃ q q', q ≠ q' ∧ S.digest q = S.digest q' ∧ ∀ x ∈ [q, q'], x = y.1.q ∨ ∃ e, (x, e) ∈ y.2.1.claimed) ∨
  ∃ r ∈ y.2.1.record, Clash (W.hashes r.sid (S.pair y.1.q)) (r.own y.1.q y.1.e) S.depth (S.place y.1.q y.1.k) y.1.o) <$> W.play B
/-- One term of EUF-CMA for each party, for forgers that run the game once, and the chance of a clash while no forgery passes. -/
def bound (E : Env G RG) : ℝ :=
  ∑ i, (Γ.scheme RG).euf E (Scheme.forger ((fun _ => True) <$> W.play B) i) + (Γ.beside N True E).Pr (W.clashes B)
end World

/-- **Lemma D (a), first sentence.** But for a forgery or a clash, an honest party passes a gate only if the far end is corrupt. -/
def Gates : Prop := ∀ (N : ℕ) (S : Setting N) (W : World S) (Γ : Scheme) (G : Type) (RG : G → Type) (E : Env G RG) B, Injective W.code →
  (Γ.beside N False E).Pr (W.falls (Γ := Γ) B) ≤ W.bound B E

/-- **Lemma D (b), for certificates.** But for a forgery or a clash, no certificate names an honest party. -/
def Certificates : Prop := ∀ (N : ℕ) (S : Setting N) (W : World S) (Γ : Scheme) (G : Type) (RG : G → Type) (E : Env G RG) B, Injective W.code →
  (Γ.beside N False E).Pr (W.frames (Γ := Γ) B) ≤ W.bound B E

/-- **The count of signatures.** An adversary with at most `n` acts gets at most `n` signatures in all. The count of `2⁷⁸` for each key in Theorem 1 of
proofs/pingo-robust.md is not derived, and the forgers' calls of the
signing oracle are read off `Scheme.planted`. -/
def Signatures : Prop := ∀ (N : ℕ) (S : Setting N) (W : World S) (Γ : Scheme) (G : Type) (RG : G → Type) B (n : ℕ), B.Calls Sum.isRight n →
  (W.play (Γ := Γ) (RG := RG) B).Calls (fun | .inr (.sign ..) => true | _ => false) n

end Pingo.Robust.Pair
