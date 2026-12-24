import Aggregate.Built.Statement
import Aggregate.Unregistered.Statement
import Aggregate.Unregistered.Statement.Fidelity.Built
import Aggregate.Unregistered.Statement.Fidelity.BuiltDefs
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Built.Any Aggregate.Iop.Fidelity.Shown.Any Aggregate.Iop.Fidelity.Transcript

/-!
# The aggregate for unregistered keys: the layer below the outer proof

Here the matrices of the outer systems come from term lists `file` with placements `P`. The commitment to the table and the
digests of keys and lists come from the hash that the circuit evaluates, and `ts` holds the words of the table's salt,
which are constants of the circuit. The statements take `Premises`. Its three tests are checked at the one salt of the build, by a program and by the kernel on
modules that run/aggregate-kernel-unregistered.sh generates. So the statements speak of that constant, and their players may hold advice on the hash under it. They say
what a win of the inner game shows. `IdealHash` prices these events for a uniform function alone. No statement shows an
accepted run of the built verifiers.
-/

noncomputable section
namespace Aggregate.Unregistered
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Form
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.KeyLists (wd)
open Aggregate.Iop.Fields (K E4 word)
open Aggregate.Iop.Fidelity (limbs embAlg stmt)
open Aggregate.Iop.Fidelity.Shown.Any Aggregate.Iop.Fidelity.Built.Any
open Aggregate.Iop.Fidelity.Pinned.Any (doms system bytes Passed address clearAddr Rest)
open Aggregate.Iop.FoldGame.Any (foldGame Miss caps)
open Common (Bytes)
open Fips204 (real Bound)

variable (ts : List ℕ) (key : Cls → Seven) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert)

/-- The two elements of the pair of slot `x`. Position `i` lies in slot `16 + i`, and spare slots hold zero. -/
def upperAt (T : digest.Table) (x : ℕ) : ℕ → ℤ :=
  if 16 ≤ x then Ring.upper (Streams.matrices (Streams.pairs 1008) T (.ofNat _ (x - 16))) else 0
@[inherit_doc upperAt] def lowerAt (T : digest.Table) (x : ℕ) : ℕ → ℤ :=
  if 16 ≤ x then Ring.lower (Streams.matrices (Streams.pairs 1008) T (.ofNat _ (x - 16))) else 0
/-- Words as a salt, and the key of a system as field elements. -/
def saltIn (s : List Word) : Shown.Any.Salt := fun i => word (s.getD i 0).val
@[inherit_doc saltIn] def names (b : ℕ) (i : Fin 7) : K := word (key (.ofNat _ b) i).val

/-- The free parts at the built circuit. -/
def fixed : Fixed where
  key := key
  Ms := Pinned.Any.matrices file
  top n T i := KeyLists.wd (Ran.num (top limbs ts (upperAt T) (lowerAt T) n i))
  dig s l i := KeyLists.wd (Ran.num (md limbs (saltIn s) l i))
  clear := clearAddr ts P

/-- The ten systems, the game of their inner proofs, and that game with the fold of claims. -/
abbrev built := Pinned.Any.systems (names key) file
@[inherit_doc built] abbrev inners := game (built key file) doms
@[inherit_doc built] abbrev withFold := foldGame (foldReader (built key file)) (inners key file)
/-- An input of the inner hash, with its salt and label. -/
abbrev Input := Cell sorts
/-- The calls that commit to the table for 2^n slots, then the calls `more`, cut at 2^25. -/
def calls (T : digest.Table) (n : ℕ) (more : List Input) : List Input :=
  (tableCells limbs ts (upperAt T) (lowerAt T) n ++ more).take (2 ^ 25)

/-- An inner proof: log2 of its slots, its entries, the value of the salt hash, the transcript and the verifier's calls. -/
structure InnerProof where
  slots : ℕ
  list : List (Bytes × Bytes)
  salt : Fin 8 → Word
  chain : Chain sorts
  calls : List Input

/-- The transcript is one of a built system, under the list's salt and on the commitment to the table, and its rounds
have the calls of its class. It names the digest. The native verifier accepts it on the list's records, with its deferred
claims true. A digest points to a call under any salt, so this is the native verifier where the calls have the salts
that `Plain` names, as in `challenge`. -/
def Runs (T : digest.Table) (π : InnerProof) (d : digest.Value) : Prop :=
  let table := tree ts (upperAt T) (lowerAt T) π.slots
  let s := saltIn (salted π.salt)
  let st := π.chain.start
  ∃ b ∈ bytes, ∃ y ∈ system (names key) file b, y.pinned.ln = π.slots ∧ y.kind.Admits st ∧ y.kind.Cut π.chain ∧
    st.msg.1 = s ∧ y.kind.Under st (table.descriptor limbs) ∧ d = Ring.read (y.kind.head st).clear ∧
    ∃ opened, (withFold key file).Accepted (asked limbs (calls ts T π.slots π.calls))
      ⟨π.chain, [entriesOf limbs s (π.list.map record)], table.word limbs, opened⟩

/-- A claim on the value of a table at a point. -/
abbrev Evaluation := Σ n : ℕ, ((Fin n → E4) → E4) × (Fin n → E4) × E4
/-- The claims that enter the fold `f`, on the table of the system's matrices. -/
def entering (f : FoldGame.Any.Fold sorts E4) : List Evaluation := List.ofFn fun j => ⟨_, f.g, f.P j, f.v j⟩
/-- On the calls `π.1` the native verifier of the fold runs the transcript `π.2` to its end, and leaves the claim `c`. -/
def Folds (cs : List Evaluation) (π : List Input × Chain sorts) (c : Evaluation) : Prop :=
  ∃ f acc, Folded (built key file) doms (asked limbs π.1) π.2 f acc ∧ cs = entering f ∧ c = ⟨_, f.g, acc⟩

/-- An empty transcript. -/
def idle : Chain sorts := .first ⟨(), 0, 0, ⟨[], by simp⟩⟩
/-- The runs of the fold and of inner proof `c` that the values `w` of the circuit's words give, on the pairs `a` and `b`. -/
def native (a b : ℕ → ℕ → ℤ) (o : Sub) (w : ℕ → K) (c : ℕ) : Option (Play Rest) :=
  (system (names key) file o.cls.val).map fun y => Built.Any.play ts y a b ((o.list c).map record) (saltIn (salted (o.salt c)))
    (saltIn (salted o.id)) (fun v => w (address P o.cls v)) c
/-- What the values `w` give at the entry `e`: the inner proof that covers it, which reads no table. -/
def innerProof (o : Sub) (w : ℕ → K) (e : Bytes × Bytes) : InnerProof :=
  let r := native ts key file P 0 0 o w (o.leaf e)
  ⟨slots o.cls, o.list (o.leaf e), o.salt (o.leaf e), r.elim idle (·.inner), r.elim [] playCells⟩
/-- The calls of the set-up and of those runs. -/
def challenge (T : digest.Table) (o : Sub) (w : ℕ → K) (e : Bytes × Bytes) : List Input :=
  calls ts T (slots o.cls) (innerProof ts key file P o w e).calls
/-- The label of an input with its digest, or with its next chaining value. On all inputs this function has trivial
collisions, such as one round under two unread salts, so only collisions among the challenger's calls count.
`RealTarget` says what such a collision shows. -/
def hash (c : Input) := ((inners key file).system.label c, (inners key file).system.key c (Built.Any.value limbs c))
/-- The first collision among the calls. -/
def firstClash (A : List Input) : Input × Input :=
  ((A ×ˢ A).find? fun x => x.1 ≠ x.2 ∧ hash key file x.1 = hash key file x.2).getD (idle.last, idle.last)
/-- The run of the fold, with the claims that enter it and the claim that the statement holds. -/
def foldRun (T : digest.Table) (o : Sub) (w : ℕ → K) (e : Bytes × Bytes) :
    List Evaluation × (List Input × Chain sorts) × Evaluation :=
  ((native ts key file P 0 0 o w (o.leaf e)).bind fun r => ((foldReader (built key file)).fold r.fold.start).map fun f =>
    (entering f, (challenge ts key file P T o w e, r.fold), ⟨_, f.g, Fold.acc limbs embAlg r.σ _⟩)).getD
      ([], ([], idle), ⟨0, 0, 0, 0⟩)
/-- Each stream has a pair, the list fits its class, and the statement names the list's positions, keys and messages. -/
def Names (T : digest.Table) (π : InnerProof) (places : Finset Place) (signer : Place → Bytes × Bytes) : Prop :=
  (∀ x, ((Streams.pairs 1008).read (T x)).isSome) ∧ π.list.length ≤ 1008 ∧ (∀ e ∈ π.list, e.1.length = 1952) ∧
    places = ({i : Place | i.val < π.list.length} : Finset Place) ∧ ∀ i, signer i = π.list.getD i ([], [])

/-- The layer below the outer proof. An inner proof runs under the value of the salt hash on its own keys. -/
def layers (b : Bound) (S : Salting) : (form (fixed ts key file P) b S).Layers where
  Pf := InnerProof
  In := Input
  Dig := _
  Claim := Evaluation
  Fold := List Input × Chain sorts
  hash := hash key file
  accepts p x π := S.asked p.2.2 (nameOf π.list) π.salt ∧ S.fits p.2.1 (nameOf π.list) π.salt ∧
    Names p.1 π x.places x.signer ∧ Runs ts key file p.1 π x.digest
  holds c := ClaimFold.Holds c.2.1 c.2.2
  folds := Folds key file
  signer o e i := (o.list (o.leaf e)).getD i ([], [])
  proof y := innerProof ts key file P y.sub y.wit y.pair
  clash p y := firstClash key file (challenge ts key file P p.1 y.sub y.wit y.pair)
  fold p y := foldRun ts key file P p.1 y.sub y.wit y.pair

/-- The salt has words, the three tests on the lists and placements pass, and the keys of the ten systems differ. The program run/AggregateLists.lean runs the tests,
with planted faults, on the files of the build and its salt, the cleared hash of a fixed string. The script run/aggregate-kernel-unregistered.sh proves them there, in
modules that it generates (see the folder Aggregate/Kernel). That the keys differ is not proved. Further rows in the lists would only narrow the relation, and could
empty it. The test `Tie.exact`, which only the program runs, shows that the files hold none. -/
def Premises : Prop := (∀ x ∈ ts, x < 2 ^ 64) ∧ Passed ts file P ∧ (∀ b ∈ bytes, small ts b = true) ∧
  Set.InjOn (names key) {b | b ∈ bytes}

/-- **The outer circuit checks inner proofs faithfully.** -/
def Fidelity : Prop := ∀ ts key file P b S, Premises ts key file P → (layers ts key file P b S).Faithful
/-- **So a winner of the inner game,** classical or quantum, has an accepted inner proof, a collision of the inner hash or a
false fold. Each case includes the game's own win, and in the first the inner statement is false, since the digest decodes with
no chance of failure. -/
def Below : Prop := ∀ ts key file P b S Z, Premises ts key file P → let L := layers ts key file P b S
  _root_.Aggregate.Form.inner Z ≤ L.decided Z ∧ (L.cases Z).1 ≤ L.unsound (Z.map fun _ _ => L.below)
/-- **The bound at the built circuit,** with the inner game split into these three cases. They explain the assumption and do
not weaken it. -/
def Joined : Prop := ∀ ts key file P b S U n (A : (form (fixed ts key file P) b S).Adversary U),
  Premises ts key file P → _root_.Aggregate.Form.Hashes A n →
  advantage A.machine ≤ (n + 1701) / 2 ^ 142 + (n + 1701) ^ 2 / 2 ^ 257 + ∑ i : Place,
    (Streams.lweOf (Streams.pairs 1008) (tester A.machine (fun _ => i) ⊤ (form (fixed ts key file P) b S).proof.rel) +
      ∑ u, (mldsa65 real b).euf .closed (forger A.machine (fun _ => i) ⊤ u) +
      (layers ts key file P b S).decided (player A.machine (fun _ => i) ⊤))

/-- **The same for quantum adversaries.** The reductions are classical runs beside the compressed oracle that draw the
salt function whole at `shown`, where the terms bound nothing. `Readers` names quantum programs, and `Below`
applies to their players. The three cases have no reduction. -/
def JoinedQuantum : Prop := ∀ ts key file P b S U W [Fintype W] N, let F := fixed ts key file P; let G := form F b S
  ∀ [Fintype G.proof.In] [AddCommGroup G.proof.Out] (A : Quantum.Adversary G U W N) q d n (a e : ℝ), 0 < a → 0 < e →
    Premises ts key file P → A.Meets q d n → let M := A.machine (More.keyed F.Ms len).extract
    advantage A.shadow.machine ≤
      Chains.yFR { CompileOuter.nums 241 with nb := 201326590 } q d (n + 1701) ((n + 1701) / 2 ^ 142) a e ^ 2 + ∑ i : Place,
        (Streams.lweOf (Streams.pairs 1008) (tester M (fun _ => i) ⊤ G.proof.rel) +
          ∑ u, (mldsa65 real b).euf .closed (forger M (fun _ => i) ⊤ u) +
          (layers ts key file P b S).decided (player M (fun _ => i) ⊤))

/-- **Each hash call has its salt.** Among the challenger's calls on a list with entries, the hashes of the keys, of the
list and of the proof's trees run under the list's salt, and all other hashes under the table's. No last part is set. -/
def Plain : Prop := ∀ ts key file P T (o : Sub) w e l x, o.list (o.leaf e) ≠ [] →
  .hash () l x ∈ challenge ts key file P T o w e → x.2.2.1 = [] ∧ x.1 = if l.2.val ∈ [1, 2, 0x2a, 0x2b] then saltIn (salted (o.salt (o.leaf e))) else saltOf ts

/-- Whether a domain hashes the count of words first, with the length 0 in its starting state. -/
def counted (d : ℕ) : Prop := d = 0x29 ∨ d = 0x2a
/-- The first capacity of an input, and its blocks of 16 words, the last one first. -/
def opening : Input → List K
  | .hash _ l w => (List.range 6).map (Shown.wide w.1) ++
      [l.1 + word (l.2.val * 2 ^ 16 + (if counted l.2.val then 0 else w.2.1.1.length) * 2 ^ 40), Shown.wide w.1 6]
  | .start st => ivFs limbs (Shown.wide st.msg.1) st.tag
  | .step k _ => List.ofFn k
@[inherit_doc opening]
def blocks : Input → List (List K)
  | .hash _ l w => let m := if counted l.2.val then word w.2.1.1.length :: w.2.1.1 else w.2.1.1
      (List.range ((m.length - 1) / 16 + 1)).reverse.map fun i => Shown.fill ((m.drop (16 * i)).take 16)
  | .start st => st.msg.2.1
  | .step _ m => m.2.1
/-- Two inputs of the permutation give the same seven digest lanes or the same eight capacity lanes, or one gives the
starting state of a hash or of a transcript. -/
def Target (A : List Input) : Prop :=
  let I := A.flatMap fun c => Built.sponge (opening c) (blocks c)
  (∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ (bufOut limbs x.1 x.2 = bufOut limbs y.1 y.2 ∨
    capOut limbs x.1 x.2 = capOut limbs y.1 y.2)) ∨
  ∃ x ∈ I, ∃ c ∈ A, (∀ k m, c ≠ .step k m) ∧ capOut limbs x.1 x.2 = opening c
/-- The calls are inputs of hashes with no last part under the list's salt `s` or the table's salt `z`, and the rounds of two
transcripts under different tags. Each round has a call, and takes the chaining value that the rounds before it give from
the starting state of its salt, `s` or `s'`. -/
def Rooted (s s' z : Shown.sorts.Salt) (A : List Input) : Prop := ∃ t t' a b ra rb, Shown.Any.Lists limbs s t a ra ∧
  Shown.Any.Lists limbs s' t' b rb ∧ t ≠ t' ∧ (∀ c ∈ a.prefixes ++ b.prefixes, (WalkGame.lastMsg c).2.1 ≠ [] ∧ c.last ∈ A) ∧
    ∀ c ∈ A, (∃ l w, c = .hash () l w ∧ w.2.2.1 = [] ∧ (w.1 = s ∨ w.1 = z)) ∨ ∃ p ∈ a.prefixes ++ b.prefixes, c = p.last
/-- **A collision among rooted calls is a real target.** A hash call under another salt is not rooted. The target is hard only
for salts that the salt hash gives, since a party that picks a list's salt after a call under the table's salt meets it. -/
def Roots : Prop := (∀ s s' z A, Rooted s s' z A → (base doms).system.ST (asked limbs A) → Target A) ∧
  ∀ s s' z A l w, .hash () l w ∈ A → w.1 ≠ s → w.1 ≠ z → ¬ Rooted s s' z A
/-- **The collision term names a real target** on the permutation. A salt is part of the starting state, so two calls under
different salts with one digest count too. -/
def RealTarget : Prop := ∀ ts key file P b S, Premises ts key file P → let L := layers ts key file P b S
  ∀ h y, Candidate.Passes y h → L.Collides (L.clash h.public y) →
    Target (challenge ts key file P h.table y.sub y.wit y.pair)

/-- The bad event in a record of calls of the inner hash: a collision, an accepted inner proof with no good table
behind it, or an accepted fold with a false input. At the real hash it holds at no cost on other records, such as one
round under two salts, so it has content on the challenger's calls alone. -/
abbrev Bad (D : Compressed.DB Input sorts.Val) : Prop := Miss (foldReader (built key file)) (inners key file) D
/-- **Each of the three cases is the bad event,** among the calls that the set-up and the native runs make. -/
def Events : Prop := ∀ ts key file P b S, Premises ts key file P →
  let F := form (fixed ts key file P) b S
  let L := layers ts key file P b S
  ∀ (p : F.Public) (y : F.Candidate), let x := (L.below y).1
    (L.accepts p x (L.below y).2 ∧ ¬ ∃ X, digest.Opens p.1 x.places x.digest X ∧ ∀ β ∈ x.places,
      Valid _ (x.signer β).1 (x.signer β).2 (F.unpack (x.signer β).1 (x.signer β).2 (X β))) ∨
    L.Collides (L.clash p y) ∨ L.Misfolds (L.fold p y) →
    Bad key file (asked limbs (challenge ts key file P p.1 y.sub y.wit y.pair))
/-- **The challenger's calls are rooted** at the salts of the list, of the identifier and of the table, on a submission that
passes. The last salt is a constant of the build. No theorem joins the event among these calls to `IdealHash`. -/
def Chained : Prop := ∀ ts key file P b S, Premises ts key file P → ∀ (h : (form (fixed ts key file P) b S).Held) y,
  Candidate.Passes y h → let o : Sub := y.sub
  Rooted (saltIn (salted (o.salt (o.leaf y.pair)))) (saltIn (salted o.id)) (saltOf ts)
    (challenge ts key file P h.table o y.wit y.pair)
/-- **The bad event under an ideal hash.** Let the inner hash be a uniform function of whole inputs, and let a program
make `q` calls in superposition in `d` layers and `n` classical calls, the challenger's calls (up to 2^25) among them. Of
the premises this takes the test on the tables and that the keys differ. The circuit evaluates a fixed hash, which an
adversary computes with no counted call, so this bound is evidence for the assumption on the inner game, and no theorem
joins it to `Headline`. It is evidence for rooted calls alone (`Chained`), and does not model the permutation below the hash,
Keccak-p[1600, 12] as in the module form. The event reads no salt, so the bound is no evidence on advice. The second bound is 2^-89 at
q = d = n = 2^64, and it says nothing from `q · min d q = 2^217` on at the latest. -/
def IdealHash : Prop := ∀ key file, (∀ b ∈ bytes, ∃ c ∈ Inner.Any.pinnedClasses,
    Stack.Any.test (Stack.Any.wants c.2) c.1.n b (file b) = true) → Set.InjOn (names key) {b | b ∈ bytes} →
  ∀ (Mem : Type) [Fintype Mem] [Fintype Input] [Fintype sorts.Val] k (A : Prog Input sorts.Val Mem k) ψ (q d n : ℕ),
    A.Caps q d n → mass ψ = 1 →
    (q = 0 → A.prob ψ (Bad key file) ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
    ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ (Bad key file) ≤ Circuit.Unregistered.KDefine.yK caps 1008 q d n (n / 2 ^ 218) a e ^ 2

end Aggregate.Unregistered
