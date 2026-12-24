import Refine.MoulinMajorityFull.Solvers.Statement
import Standards.Fips203
/-! # The cost of the relay

The relay is defined in Proof.RelayBase, RelayState, RelayWords, RelayRuns, RelaySteps, RelayLayer and RelayFins. With the last
step finCombined (Proof.ClaimCombined) it is one classical program, fixed before the attacker, with no private oracle and no draw. It reads the setup
(committees, points, thresholds, corrupt parties and caps), the cap N on the calls of a process, three parts of the kit (the host
of each party, the cap on ciphertexts and the test of a host key), the host keys, the attacker's moves and the replies from below.
The game below shows these replies to its adversary. The code hides some of them from its attacker, and so does the relay.
`RelayCost` counts the relay's calls and the entries of its lists.

*Choice.* Three definitions in the relay's text pick a value by the axiom of choice: decodeParts, reportIn and fit. The last gives
the verdict of Fits' and the coefficients from which RunOf.keyed reads a key. Each other use of choice decides a test.
`TestsDecided` gives procedures for the three values, for the parser of the five replies whose shares the relay reads, and for
KeysOk, St.Passes and St.Leads. `Plain.others` decides eleven more tests. The rest are equalities of byte strings or numbers, and
the two caps Carried' and CarriedPacked, which compare sizes. KeyOnly.Statement first runs Named.trim, whose one test counts the hints
of a signature. The procedures lie outside a noncomputable section, so the build compiles them, and their code calls no choice. No
theorem can say so. `Plain.all` holds them in one value, which the build would refuse if one of them had no code, and `Runs` has
the kernel run some of them on small inputs.

*The test of a key.* It is a parameter of the kit, and no premise restricts it. The bounds are to be read at ML-KEM-1024 with the
check of FIPS 203 (keyCheck). The crate also refuses a key whose vector t holds a block of 48 zero bytes, one more pass over its bytes. For another test the relay, and each solver behind it, may be inefficient.

*Not shown.* No theorem equates the relay with a compiled program, and no step is counted. A call counts once, whatever its input.
An entry of a list may hold strings of nearly 2^60 bytes, a withdrawal compares each approval with each name, and some tests scan
all parties of the setup, whose number has no cap. One message can make the layer of approvals below write up to 2^64 - 1 equal
grants, a list that stands for a counter. By count, for n parties, fits takes about f^2 inversions, n f^2 products, and f + 1
products for each listed value. The parser takes time quadratic in the length of an entry. The sizes in the two caps are not
compiled, since Task.plan holds the parties' programs beside the sizes of a run. Four points are read from the text: that the caps
read the sizes alone, that the list above is complete, that the relay decodes only strings that passed St.Passes, and that it
parses shares at these five replies alone. -/
open MoulinMajority MoulinMajority.Approvals
namespace Refine.MoulinMajorityFull
open Finset Common
variable {G : Setup} {ι : Type}

/-! ## Calls, draws and data -/
/-- Each list of the process has at most n entries. -/
def Proc.Within (p : Proc G) (n : ℕ) : Prop :=
  p.approved.length ≤ n ∧ p.resharing.length ≤ n ∧ p.joining.length ≤ n ∧ p.runs.length ≤ n ∧ p.ready.length ≤ n
/-- Each list of the relay has at most n entries. -/
def St.Within (s : St G) (n : ℕ) : Prop := s.committees.length ≤ n ∧ s.stored.length ≤ n ∧ ∀ h, ∀ p ∈ s.procs h, p.Within n
/-- The relay hands the host keys on. For M moves that call no oracle it makes at most own M = 2^40 (M + 2) calls of its own and
sends at most sent M = 8 M + 8 messages. It passes each oracle call on as it is. A move draws nothing and makes at most 2^39 + 8
calls, of which at most eight are messages. If each list has at most n entries, a move makes at most n + 8 calls and leaves at most
n + 1 entries in each. The last step finCombined is a value. Kits with the same hosts, cap and test of a key give the same relay. -/
def RelayCost : Prop := ∀ (G : Setup) (k : Kit G) (N : ℕ),
  (∀ (α β : Type) (fin : α → St G → Dn G β), let L := relay k N fin
    IsEmpty L.Z ∧ (∀ pk, L.first pk = pure (pk, { pk := pk })) ∧
    (Silent fin → ∀ A M, Sends Move.isOra A M → L.Own Move.isOra (fun _ => true) A (own M) ∧ Sends isOra (L.run A) (sent M))) ∧
  (∀ z s, St.host k N (.ora z) s = (·, s) <$> real (.ora z)) ∧ (∀ f s, St.host k N (.fn f) s = (·, s) <$> real (.fn f)) ∧
  (∀ x s, let p := St.host k N x s
    NoDraw p ∧ Law.Calls (fun _ => true) p (2 ^ 39 + 8) ∧ Law.Calls (onBelow (!isOra ·)) p 8 ∧
    ∀ n, s.Within n → Law.Calls (fun _ => true) p (n + 8) ∧ Leaves (·.2.Within (n + 1)) p) ∧
  (∀ o s, ∃ a, finCombined (G := G) o s = pure a) ∧
  ∀ k' : Kit G, k'.host = k.host → k'.m = k.m → k'.K.key = k.K.key → St.host k' N = St.host k N

/-! ## Procedures -/
namespace Plain
/-- Cuts at most n parts from the front: a byte b, then b bytes that give the length in bits, then the part. -/
def cutParts : ℕ → Bytes → List Bytes
  | n + 1, b :: d => let len := integer (d.take b).reverse / 8; (d.drop b).take len :: cutParts n ((d.drop b).drop len)
  | _, _ => []
/-- Cuts the parts, and accepts them if they encode to d again. -/
def parse (d : Bytes) : Option (List Bytes) := let l := cutParts d.length d; if encode l = d then some l else none
/-- Reads the six parts of a report, and accepts it if the lengths fit and it writes to y again. -/
def readReport (y : Bytes) : Option Report := match parse y with
  | some [c, n, rho, t, _, o] => let r : Report := ⟨c, n, fun i => rho.getD i 0, fun i => (unpack [(true, 1536)] t i).2, o⟩
    if (c.length = 64 ∧ n.length = 64 ∧ (o = [] ∨ o.length = 64)) ∧ r.write = y then some r else none
  | _ => none
/-- The tests on the bytes of a committee, with at most 128 calls of the test of a key. -/
def keysOk (test : Bytes → Bool) (d : Bytes) : Bool := let keys := (List.range (committeeSize d)).map (hostAt d)
  (3 ≤ committeeThreshold d ∧ committeeThreshold d ≤ committeeSize d ∧ committeeSize d ≤ 128 ∧ committeeClass d = 32 ∧
    d.length = 3 + 1568 * committeeSize d + 96 ∧ keys.Nodup) && keys.all test
/-- The check of FIPS 203, section 7.2, on a key of ML-KEM-1024. -/
def keyCheck (b : Bytes) : Bool := open Standards.Fips203 in
  (@EncapsulationKeyCheck ML_KEM_1024 (b.map (BitVec.ofFin (w := 8)))).isSome
/-- Values mod P and values mod q. -/
abbrev Row := Array Moulin.Fp × Array Fq
/-- The pair of values at place i, with 0 past the ends. -/
def Row.at (r : Row) (i : ℕ) : Twin := (r.1.getD i 0, r.2.getD i 0)
/-- The values that the bytes d hold in a form, each vector read once. -/
def unpacked : Form → Bytes → Row
  | [], _ => (#[], #[])
  | z :: l, d => let n := integer (d.take (Form.size [z])); let r := unpacked l (d.drop (Form.size [z]))
    let v := (Array.range z.2).map fun i => n >>> (width z.1 * i) % 2 ^ width z.1
    if z.1 then (r.1, v.map (↑) ++ r.2) else (v.map (↑) ++ r.1, r.2)
variable [DecidableEq ι] (x : ι → ℕ)
/-- The coefficients of the Lagrange polynomial that is 1 at the point of a and 0 at the other points of L, lowest first. -/
def basis (L : List ι) (a : ι) : List Twin := (L.erase a).foldr (fun b p => let w := ((x a : Twin) - x b)⁻¹
  List.zipWith (fun u v => (u - x b * v) * w) (0 :: p) (p ++ [0])) [1]
/-- The polynomial of each party of L, formed once, beside its values. -/
def bases (L : List ι) (y : ι → Row) : List (List Twin × Row) := L.map fun a => (basis x L a, y a)
/-- Coefficient number c of the polynomial through the values at place i. -/
def coefficient (B : List (List Twin × Row)) (c i : ℕ) : Twin := (B.map fun p => p.1.getD c 0 * p.2.at i).sum
/-- Interpolates through the first f + 1 parties of L, and compares at each other party, in each place that holds a value. -/
def fits (L : List ι) (f : ℕ) (y : ι → Row) : Bool := let B := bases x (L.take (f + 1)) y
  (L.drop (f + 1)).all fun a => let r := y a; let w := B.map fun p => (p.1.foldr (fun c s => c + (x a : Twin) * s) 0, p.2)
    (List.range (((r :: B.map (·.2)).map fun s => max s.1.size s.2.size).foldr max 0)).all fun i => r.at i = (w.map fun p => p.1 * p.2.at i).sum
/-- The values that a parsed reply lists for party j. -/
def listed (t : Task G) (c : Cut G) (j : Party G) : Row := (c.listed j).elim (#[], #[]) fun y => unpacked (y.1.entry t j) y.2
/-- The name and the form of the one field of a reply after n others, at the five replies whose shares the relay reads. -/
def echoAt (t : Task G) (n attempts live : ℕ) : Option (String × Form) := match t, n, attempts with
  | .batch _ _ ⟨_, 0, _⟩, 18, 0 => some ("loaded", [(false, t.groups 2816)])
  | .keygen _, 24, 0 => some ("omega", [(false, 12)])
  | .keygen _, 26, 0 => some ("T", [(false, t.groups 1536), (false, 2), (false, 21), (true, 21)])
  | _, 2, a + 1 => some ("w listed", [(true, t.groups (1536 * (a + 1)))])
  | _, 4, _ + 1 => some ("acc", [(false, live)])
  | _, _, _ => none
/-- The bytes of values in a form, written by shifts. -/
def packed : Form → Vals → Bytes
  | [], _ => []
  | z :: l, v => let n := ∑ i ∈ range z.2, (if z.1 then (v i).2.val else (v i).1.val) <<< (width z.1 * i)
    (List.range (Form.size [z])).map (fun i => .ofNat 256 (n >>> (8 * i))) ++ packed l (skip (span z) v)
/-- The bytes y start with the one encoding of their values in the form f. Each vector is read once. -/
def canonical (f : Form) (y : Bytes) : Bool := let r := unpacked f y; packed f r.at = y.take f.size
/-- Cuts d by the forms l, and fails unless d is their one encoding. -/
def cutForms (l : List (Form × ℕ)) (d : Bytes) : Option (List Bytes) := let p := pieces (l.map fun x => x.1.size + x.2) d
  if p.flatten = d ∧ List.Forall₂ (fun x y => y.length = x.1.size + x.2 ∧ canonical x.1 y) l p then p else none
/-- Parses such a reply for party j: an entry of each party in the form, and a tag of 32 bytes from each other party. -/
def cutEcho (t : Task G) (j : Party G) (e : String × Form) (common private' : Bytes) : Option (Cut G) := do
  let S := t.partyList; let f : Field G := .echo e.1 S S e.2; let O := S.filter (j ∈ S.erase ·)
  pure ⟨(S.map fun i => (f, some i)).zip (← cutForms (S.map fun _ => (e.2, 0)) common),
    (O.map (f, ·)).zip (← cutForms (O.map fun _ => ([], 32)) private')⟩
/-- The sizes of a run, with no program. -/
def sizes : Task G → Plan
  | .batch _ _ ⟨K, _, _⟩ => ⟨62716 * K, 3981 * K, 6130 * K + 2816, 5632 * K, 72329 * K, 5632 * K + 2816, fun _ _ => .fail⟩
  | _ => ⟨30984, 6151, 10147, 1301, 44305, 5665, fun _ _ => .fail⟩
variable (k : Kit G) (N : ℕ) (s : St G) (h : Party G)
/-- The least honest party that the parts q list has the host h. -/
def leads (q : List Bytes) : Bool := ((List.finRange G.n).find? fun j => j ∉ G.corrupt ∧ ∃ y ∈ s.committees, y.2.2 = q.getD 3 [] ∧
  G.committee j = y.1 ∧ (.ofNat 256 (G.point j) : Fin 256) ∈ (q.getD 4 []).tail).any (k.host · = h)
/-- The tests on the parts q of a task, at a start or, if new is set, at a join. -/
def admits (new : Bool) (q : List Bytes) : Bool := let held (y : Bytes) := s.committees.any (·.2.2 = y); let c := q.getD 1 []
  held (q.getD 3 []) ∧ (c = [3] → held (q.getD 6 [])) ∧ (new → ∃ e ∈ s.stored, e.called = q.getD 5 [] ∧ e.committee = q.getD 3 [] ∧
    e.key = q.getD 7 [] ∧ k.host e.host = e.host) ∧ (c = [1] ∨ c = [3] → 256 * (s.keygen + 1) ≤ k.m) ∧
  (¬ new → c = [1] → leads k s h q → s.keysLed < G.maxKeys) ∧ (¬ new → c = [3] → leads k s h q → s.resharingsLed < G.maxReshares)
/-- The tests on a call. -/
def passes (p : Proc G) (c : Public) : Bool :=
  (k.host h = h ∧ (∀ b ∈ c.strings, b.length < 2 ^ 60) ∧ (∀ n ∈ c.nums, n < 2 ^ 64) ∧ p.calls < N ∧ p.calls < 2 ^ 39) &&
    match c with | .start d => (parse d).any (admits k s h false) | .join d => (parse d).any (admits k s h true) | _ => true
/-- Decisions of eleven more tests. Moves takes a decision of KeysOk. -/
structure Others (G : Setup) where
  (reads : ∀ r : Report, Decidable r.Reads) (context : ∀ c, Decidable (Formed' c)) (signature : ∀ d, Decidable (Sig'.Formed d))
  (has : ∀ (s : St G) h y, Decidable (s.Has h y)) (free : ∀ (s : St G) h f new x, Decidable (s.Free h f new x))
  (approves : ∀ (p : Proc G) new x, Decidable (p.Approves new x)) (packed : ∀ rs q, Decidable (PackFits (G := G) rs q))
  (unseeded : ∀ (t : Task G) b i j, Decidable (t.Unseeded b i j))
  (starts : ∀ x : Public, Decidable (∀ d, x ≠ .start d ∧ x ≠ .join d))
  (held : ∀ (s : St G) h d, Decidable (∃ e ∈ s.committees, e.2.1 = d ∧ s.Has h e.2.2))
  (moves : ∀ (k : Kit G) old new n, Decidable (KeysOk k new) → Decidable (Moves k old new n))
/-- Each of them follows its text: comparisons, and quantifiers over lists and bounded numbers. -/
def others (G : Setup) : Others G where
  reads _ := by unfold Report.Reads; infer_instance
  context _ := by unfold Formed'; infer_instance
  signature _ := by unfold Sig'.Formed; infer_instance
  has _ _ _ := by unfold St.Has; infer_instance
  free _ _ _ _ _ := by unfold St.Free St.Has; infer_instance
  approves _ _ _ := by unfold Proc.Approves; infer_instance
  packed _ _ := by unfold PackFits; infer_instance
  unseeded _ _ _ _ := by unfold Task.Unseeded; infer_instance
  starts x := by
    cases x <;> first | exact isFalse fun h => (h _).1 rfl | exact isFalse fun h => (h _).2 rfl | exact isTrue fun _ => ⟨nofun, nofun⟩
  held _ _ _ := by unfold St.Has; infer_instance
  moves _ _ _ _ _ := by unfold Moves; infer_instance
/-- All procedures in one value. -/
def all (G : Setup) := (parse, readReport, keysOk, keyCheck, fits (ι := Party G), bases (ι := Party G), coefficient, listed (G := G),
  echoAt (G := G), cutEcho (G := G), sizes (G := G), leads (G := G), passes (G := G), others G)
/-- Runs on small inputs, each with an input that passes and one that fails. The values that fit lie on the line 1 + 2 x. -/
def Runs : Prop := parse (encode [[1, 2], [3], []]) = some [[1, 2], [3], []] ∧ parse [1, 9, 5] = none ∧
  keyCheck (.replicate 1568 0) ∧ ¬ keyCheck (.replicate 1568 255) ∧
  cutForms [([(true, 1)], 1)] [0, 224, 127, 7] = some [[0, 224, 127, 7]] ∧ cutForms [([(true, 1)], 1)] [1, 224, 127, 7] = none ∧
  fits id [1, 2, 3] 1 (fun a => (#[1 + 2 * a], #[1 + 2 * a])) ∧ ¬ fits id [1, 2, 3] 1 fun a => (#[1 + 2 * a], #[1 + a * a])
end Plain
open Plain in
/-- The procedures give the values and the verdicts of the relay's text. parse serves strings under 2^2037 bytes, and readReport
all strings. Interpolation needs distinct points, which the parties of one committee have, and the relay's tasks lie in one
committee. -/
def TestsDecided : Prop := (∀ d : Bytes, d.length < 2 ^ 2037 → decodeParts d = parse d) ∧ (∀ y, reportIn y = readReport y) ∧
  ∀ (G : Setup) (k : Kit G), (∀ test : Bytes → Bool, (∀ b, test b ↔ k.K.key b) → ∀ d, KeysOk k d ↔ keysOk test d) ∧
  (∀ (t : Task G) j n attempts live common private', ∀ e ∈ echoAt t n attempts live,
    (probe t j n attempts live).cut common private' = cutEcho t j e common private') ∧
  (∀ N (s : St G) h p c, s.Passes k N h p c ↔ passes k N s h p c) ∧
  (∀ (s : St G) h (d : Bytes), d.length < 2 ^ 2037 → (s.Leads k d h ↔ (parse d).any (leads k s h))) ∧
  (∀ t : Task G, t.plan = { sizes t with program := t.plan.program }) ∧
  (G.Ok → (∀ (s : St G) (r : RunOf G), ∀ t ∈ r.task s, t.parties ⊆ G.members t.committee) ∧
    (∀ (t : Task G) j n attempts live common private', t.parties ⊆ G.members t.committee → (Fits' t j n attempts live common private' ↔
      ∃ c ∈ (probe t j n attempts live).cut common private', fits G.point t.partyList t.f (listed t c))) ∧
    ∀ (τ : Trace G) common private', let t : Task G := .keygen (G.committee τ.party); ∀ e ≤ t.f, τ.fitted common private' e =
      (((probe t τ.party τ.n 0 0).cut common private').filter fun c => fits G.point t.partyList t.f (listed t c)).elim 0
        fun c => coefficient (bases G.point (t.partyList.take (t.f + 1)) (listed t c)) e)
end Refine.MoulinMajorityFull
