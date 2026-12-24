import Refine.NilasRoot.Statement
import NilasRoot.Statement.Units
import Refine.Nilas.Statement.GameRows
/-!
# Nilas under a root, played with the translated calls

The parties of Nilas are those of `Refine.Nilas.Code.host`. The root is a `Root` of the model that shares `H` with them and whose
test of a signature is the games' ML-DSA-65 verifier (`Face`, with the named roots in `Statement/Faces.lean`). An honest party of
the root approves a string through the crate's `Approver::plain`, or `Approver::x509` if the root certifies in both formats. It
needs no approver under a context that the crate's `free` passes, nor for a string that begins with the byte 255, as the files
do that some roots sign on their own keys. The game also frees the contexts of Flurry and of range keys,
and the empty one if the root certifies in the plain format alone. The verifier is `plain::check` under the root's public key and
then `Certified::verify`. The crate has no validator for X.509, so the model's reader and stock Verify stand for one. A call that
does not return counts as a win. The claim says that such an adversary wins no more often than the root is forged or Nilas's
game is won, both games unchanged. The composition `join` is a step between the code and these two games.

The idealizations and duties are those of the game on Nilas's code and of `NilasRoot.Statement`. The root's signature is tested
on the outside calls whose matrix is set at the seed of the root's key, and all other calls run on those whose matrix is set at
`ρ`. The adversary gives each approver its time. A root that certifies
in both formats may also sign the X.509 strings of other kinds of keys, as `NilasRoot.X509.Beside` does: each message whose
subject `NilasRoot.X509.Units` reads as a unit is free, and the validator must refuse it.

**Lists of other thresholds and sets.** Approvers hold lists of any threshold and of either set of identity keys. As in
`NilasRoot.MixedUnderRoot`, unapproved signatures count only under a list of the game's threshold and set. The game's verifier reads
no list, so where approvers hold other lists the claims alone protect no verifier: in the game an honest key vouches on request (by the inner call `sign_any`, where the public `Identity::sign` refuses) for any key on
a list of another threshold, the approver passes it, and the certified string holds no threshold (`Witness/Other.lean` shows an
uncounted pass). A verifier that does not compare the list's hash relies on the smallest threshold that approvers hold. One that
compares it is in no claim, and would need a term for collisions of that hash. A deployment with several thresholds needs the sum of
Nilas's term over them, which no claim states. The hash of a list of the other set is a fixed function, and no term pays for its collisions.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Classical MeasureTheory
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root Join Leaf Vouched Fields testVouches certContext sharedH labelled place nilasLeaf asNilas toLeaf)

variable (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles)
/-- A program on Nilas's tables and on the root's own. -/
abbrev Both := Prog (Nilas.Point Bytes Y.row.b ⊕ Z₀.Z) (Two Nilas.Point.Ans Z₀.V)
abbrev Tables := (z : Nilas.Point Bytes Y.row.b ⊕ Z₀.Z) → Two Nilas.Point.Ans Z₀.V z
variable {Y Z₀}
def laws : (z : Nilas.Point Bytes Y.row.b ⊕ Z₀.Z) → PMF (Two Nilas.Point.Ans Z₀.V z)
  | .inl z => Nilas.Point.law z | .inr z => Z₀.ν z
def Tables.nilas (t : Tables Y Z₀) : Y.Table := fun z => t (.inl z)
def look (z : Nilas.Point Bytes Y.row.b ⊕ Z₀.Z) : Both Y Z₀ (Two Nilas.Point.Ans Z₀.V z) := call z
def ofRoot {α : Type} (p : (sharedH.sum Z₀).Code α) : Both Y Z₀ α :=
  p.via fun | .inl y => look (.inl (.h y)) | .inr z => look (.inr z)
variable (root : Root (sharedH.sum Z₀))
/-- The public inputs of the root and of Nilas's game. -/
abbrev Input := root.I × (Rho × Mat) × List Bytes

variable (Y) in
/-- How the crate meets the root. A forger names its target by a value `x` of `Aux`. The root's name for the key is `key x`, and
verifiers hold the encoding of `pk`. The root's test passes on a signature exactly if the games' verifier takes it under `pk` and
`guarded` holds, and it passes on no witness of another form. The approver of the party that a move addresses holds the lists and
policies that `holds` names. If `both` holds, it also forms X.509 strings under the anchors that `anchors` names. -/
structure Face where
  (Aux : Type) (key : Aux → root.Key) (wit : Aux → Bytes → Sig → root.Witness) (pk : Tables Y Z₀ → Aux → root.σ → PK)
  (guarded : Tables Y Z₀ → Aux → Bytes → root.σ → Prop) (holds : Input root → root.Q → Slice U8 → Policy → Prop)
  (both : Prop) (anchors : Input root → root.Q → x509.Anchor → Prop)
  valid : ∀ (t : Tables Y Z₀) x m σ s, Common.fixed t (ofRoot (root.valid (key x) m (wit x m σ) s)) =
    (Common.fixed t.nilas (accepts Nilas.hashH 55 (pk t x s) m σ)).map (· ∧ guarded t x m s)
  onto : ∀ (t : Tables Y Z₀) k m w s, True ∈ (Common.fixed t (ofRoot (root.valid k m w s))).support →
    ∃ x σ, k = key x ∧ w = wit x m σ
/-- The parameter set of an identity key, by its length. -/
def setOf (pk : Bytes) : ℕ := if pk.length = 1952 then 65 else 87
variable (Y) in
/-- The hash of each list of the other set is `hash`. -/
def Apart (O : Oracles) (hash : Bytes → Dig) : Prop :=
  ∀ x, ListWf x → (listOf x).2 ≠ Y.set → ans O (listOf x).2 Y.row.b (.list (listOf x).1) = hash x
/-- A program that computes Verify for identity keys of both sets from `H` and the matrix, and the fixed functions that give serial
numbers and the hashes of lists of the other set. -/
structure Tester (C : Outside Y) where
  V : Rho × Mat → Bytes → Bytes → Bytes → Common.P Prop
  verify : ∀ g a pk m σ,
    Common.fixed g (Nilas.onH Y.P Y.I (V a pk m σ)) = PMF.pure ((C.O g a).verify (setOf pk) pk m σ = true)
  serial : Bytes → Bytes
  fixed : ∀ g a, NilasRoot.serial (C.O g a) = serial
  hash : Bytes → Dig
  apart : ∀ g a, Apart Y (C.O g a) hash

/-! ## The game -/
variable (Y) in
/-- A call of an oracle of the root, a move of Nilas's game, a move of the root on a free message, and one through an approver. -/
inductive Move
  | own (z : Z₀.Z) | leaf (x : Nilas.Code.Move Y) | root (x : root.Q) (ctx M : Slice U8)
  | approve (x : root.Q) (list : Slice U8) (policy : Policy) (cert : Slice U8) (now : U64)
      (anchor : Option x509.Anchor)
variable {root}
abbrev Move.Reply : Move Y root → Type
  | .own z => Z₀.V z | .leaf x => x.Reply | .root x .. => Option (root.R x) | .approve x .. => Option (root.R x)
/-- A request that an approver passed and its party took, with what the approver held and was given. -/
structure Pass (root : Root (sharedH.sum Z₀)) where (move : root.Q) (list cert : Slice U8) (policy : Policy) (now : U64)
structure State (root : Root (sharedH.sum Z₀)) where (leaf : Nilas.Code.State) (held : root.σ) (passes : List (Pass root))
def State.break (s : State root) : State root := { s with leaf := { s.leaf with broke := true } }
/-- The message that the approver of the list forms for a certificate: `none` if a call does not return, and `some none` if it refuses. -/
def formed [nilas_root.Ext] (list : Slice U8) (p : Policy) (cert : Slice U8) (now : U64) (anchor : Option x509.Anchor) :
    Option (Option Bytes) := (value (Approver.new list p)).bind fun
  | .Err _ => some none
  | .Ok a => (value (anchor.elim (Approver.plain a cert now) (Approver.x509 a · cert now))).map fun
    | .Ok s => some (Nilas.formatted (anchor.elim certContext fun _ => []) (bytes s.val)) | .Err _ => none
def anchorOf (r : x509.Anchor) : _root_.NilasRoot.X509.Anchor :=
  ⟨match r.set with | .MlDsa44 => 17 | .MlDsa65 => 18 | .MlDsa87 => 19, bytes r.digest.val⟩
/-- The list holds no key twice, and has the threshold and the parameter set of the game. -/
def Fits (Y : Setting) (x : Bytes) : Prop := ListGood x ∧ (listOf x).2 = Y.set ∧ (listOf x).1.t = Y.T
variable (F : Face Y root) (C : Outside Y)
/-- The contexts under which the root certifies other kinds of keys, or in a format that is not played. -/
def Face.Other (ctx : Bytes) : Prop :=
  ctx = label "nilas-root/flurry" ∨ ctx = label "nilas-root/range-keys" ∨ ctx = [] ∧ ¬ F.both
/-- The approver holds the list, which is well formed with no key twice, the policy, and the anchor if one is named. -/
def Face.Holds (i : Input root) (x : root.Q) (list : Slice U8) (p : Policy) (anchor : Option x509.Anchor) : Prop :=
  F.holds i x list p ∧ ListGood (bytes list.val) ∧ ∀ r ∈ anchor, F.both ∧ F.anchors i x r ∧ HoldsAnchor r (anchorOf r)
def host (O : Oracles) (i : Input root) : (x : Move Y root) → State root → Both Y Z₀ (x.Reply × State root)
  | .own z, s => (·, s) <$> look (.inr z)
  | .leaf x, s => (fun r => (r.1, { s with leaf := r.2 })) <$> (Nilas.Code.host C.X O x s.leaf).via fun z => look (.inl z)
  | .root x ctx M, s => match value (free ctx) with
    | none => pure (none, s.break)
    | some ok => if ∀ y ∈ root.names x, (ok = true ∨ F.Other (bytes ctx.val) ∨ F.both ∧ _root_.NilasRoot.X509.Units y.2) ∧
        y.2 = Nilas.formatted (bytes ctx.val) (bytes M.val) ∨ y.2.head? = some 255 then
        (fun r => (some r.1, { s with held := r.2 })) <$> ofRoot (root.host x s.held) else pure (none, s)
  | .approve x list p cert now anchor, s => if F.Holds i x list p anchor ∧ Short cert then
      match @formed { toExt := C.X O } list p cert now anchor with
      | none => pure (none, s.break)
      | some v => if ∃ y ∈ root.names x, y.2 ∈ v then
          (fun r => (some r.1, ⟨s.leaf, r.2, if root.took x r.1 then ⟨x, list, cert, p, now⟩ :: s.passes else s.passes⟩))
            <$> ofRoot (root.host x s.held)
        else pure (none, s)
    else pure (none, s)

/-- The forgery: its target, a credential, or an X.509 string with the root's signature, the verifier's time, a message with its
context and signatures, and a list and a certificate that the adversary names. -/
structure Output (Aux : Type) where
  (aux : Aux) (cred : Slice U8) (x509 : Option (Bytes × Bytes)) (now : U64) (ctx M : Slice U8) (sigs : List (Slice U8))
  (list cert : Slice U8)
/-- The crate's verifier, with the calls `R` for the root's signature and `X` for the rest: `none` if a call does not return, `some none`
if it refuses, and else the string of the key that it read. -/
def verdict {Aux : Type} (R X : nilas.Ext) (pub : Slice U8) (o : Output Aux) : Option (Option Bytes) :=
  (value (@plain.check { toExt := R } .MlDsa65 pub o.cred)).bind fun
  | .Err _ => some none
  | .Ok k => (o.sigs.mapM fun σ => value (@certificate.Certified.verify X k o.now o.ctx o.M σ)).bind fun passed =>
    (value (plain.string k)).map fun u => if passed.all id then some (bytes u.val) else none
/-- The certificate names `T` rising places of the list, for the list's own threshold `T`. The policy allows its terms, and the string
holds its key and terms. -/
def Pass.Proper (u : Pass root) : Prop := let c := bytes u.cert.val; let T := (listOf (bytes u.list.val)).1.t
  let S := ((c.drop 1).take T).map Fin.val
  S.length = T ∧ Rising (listOf (bytes u.list.val)).1.n S ∧ ∃ τ ∈ termsOf (c.drop (1 + T + 1952)),
    Allows u.policy τ.1 u.now.val ∧ ∃ y ∈ root.names u.move, ∃ h : Dig, let pk := (c.drop (1 + T)).take 1952
      y.2 = Nilas.formatted certContext (List.ofFn h ++ pk ++ τ.1.bytes) ∨
        _root_.NilasRoot.X509.readMessage y.2 = some ⟨List.ofFn h, pk, τ.1⟩
/-- The message is one for the fields `f`, in the plain format or under any anchor and serial number. -/
def Forms (both : Prop) (f : Fields) (m : Bytes) : Prop := m = Nilas.formatted certContext f.bytes ∨
  both ∧ ∃ a serial, ∃ M ∈ _root_.NilasRoot.X509.string a serial (List.ofFn f.h) (keyBytes f) f.terms, m = Nilas.formatted [] M
/-- The passes for the message `m` are not enough by the root's own count. -/
def Uncertified (o : Output F.Aux) (s : State root) (m σ : Bytes) : Prop :=
  ¬ root.enough (F.wit o.aux m (sigOf σ)) s.held (root.asked (F.key o.aux) m (s.passes.map (·.move)))
/-- The named list has the game's threshold and set. An approver passed the named certificate for `m`. One of its signers was never
corrupted and passed fewer Reveals than there are signatures, on the message in runs that finished on the list's hash `h`, these signers and the
key and terms `rest`. -/
def Unapproved (o : Output F.Aux) (s : State root) (m h rest : Bytes) : Prop := let c := bytes o.cert.val
  Fits Y (bytes o.list.val) ∧ ∃ y ∈ s.passes, y.list = o.list ∧ y.cert = o.cert ∧ root.names y.move = some (F.key o.aux, m) ∧
    ∃ j ∈ (c.drop 1).take Y.T, ∃ p y, s.leaf.parties[p]? = some y ∧ p ∉ s.leaf.corrupt ∧
      (listOf (bytes o.list.val)).1.key j.val = some y.key ∧ s.leaf.log.count (p, h ++ c.take (1 + Y.T) ++ rest,
        Nilas.formatted (bytes o.ctx.val) (bytes o.M.val)) < o.sigs.length
/-- A call did not return, or an approver passed what is not proper, or a verifier passes distinct signatures that it should not.
The plain verifier passes the credential and all signatures, and the credential does not begin with the string of the key that it
read, or a signature passed at a time outside the dates in its bytes, or the key is guarded and uncertified or unapproved. With no
signature only the passes for the credential's string are judged, whatever its dates, and not the vouches behind them. A validator takes the root's signature
on an X.509 string, and its key is guarded, and uncertified or unapproved. On a string that has the writer's form it also tests
the time and the signatures under what the reader reads. Each other string counts as taken, but a string with a unit, which the
validator refuses. -/
def wins (t : Tables Y Z₀) (a : Rho × Mat) (o : Output F.Aux) (s : State root) : Prop :=
  s.leaf.broke = true ∨ (∃ u ∈ s.passes, ¬ u.Proper) ∨ let k := F.pk t o.aux s.held; let R := C.O t.nilas (k.rho, k.A)
  match o.x509 with
  | none => Short o.cred ∧ ∃ pub : Slice U8, bytes pub.val = k.encode ∧
    match verdict (C.X R) (C.X (C.O t.nilas a)) pub o with
    | none => True
    | some none => False
    | some (some u) => let x := bytes o.cred.val; let m := Nilas.formatted certContext u
      (o.sigs.map (·.val)).Nodup ∧ (¬ u <+: x ∨ (o.sigs ≠ [] ∧
        ¬ ∃ τ ∈ termsOf (x.drop 2016), τ.1.notBefore ≤ o.now.val ∧ o.now.val ≤ τ.1.notAfter) ∨ F.guarded t o.aux m s.held ∧
        (Uncertified F o s m (x.drop u.length) ∨ Unapproved F o s m (u.take 64) (u.drop 64)))
  | some (x, σ) => let m := Nilas.formatted [] x
    F.both ∧ ¬ _root_.NilasRoot.X509.Units m ∧ F.guarded t o.aux m s.held ∧ R.verify 0 k.encode m σ = true ∧ (o.sigs.map (·.val)).Nodup ∧
    ((∃ f, Forms F.both f m) → ∀ v ∈ _root_.NilasRoot.X509.read x, v.terms.notBefore ≤ o.now.val ∧
      o.now.val ≤ v.terms.notAfter ∧ o.ctx.val.length ≤ 255 ∧ ∀ σ ∈ o.sigs,
      (C.O t.nilas a).verify 0 v.pk (Nilas.formatted (bytes o.ctx.val) (bytes o.M.val)) (bytes σ.val) = true) ∧
    (Uncertified F o s m σ ∨ ∃ v ∈ _root_.NilasRoot.X509.read x, Unapproved F o s m v.h (v.pk ++ v.terms.bytes))
abbrev Adversary := Input root → Prog (Move Y root) Move.Reply (Output F.Aux)
def game (t : Tables Y Z₀) (n : ℕ) (A : Adversary F) : Both Y Z₀ Prop := do
  let r ← ofRoot root.first
  let a ← sample (unif (Rho × Mat))
  let coins ← each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X (C.O t.nilas a)) Y.ids) with
  | none => pure True
  | some ps => do
    let i := (r.1, a, ps.map Party.key)
    let x ← (A i).serve (host F C (C.O t.nilas a) i) ⟨⟨ps, [], fun _ => none, 0, [], false, []⟩, r.2, []⟩
    pure (wins F C t a x.1 x.2)
/-- The chance of a win, over tables drawn whole from the laws of all random oracles. -/
def chance (n : ℕ) (A : Adversary F) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b ⊕ Z₀.Z, MeasurableSpace (Two Nilas.Point.Ans Z₀.V z) := fun _ => ⊤
  ∫⁻ t, Common.fixed t (game F C t n A) True ∂Measure.infinitePi fun z => (laws z).toMeasure

/-! ## The step between the code and the two games -/
/-- A scheme that only verifies, by `v`. -/
abbrev judge (v : Bytes → Bytes → Bytes → Common.P Prop) : SigScheme Bytes fun _ => Out :=
  ⟨Bytes, Unit, Bytes, pure ([], ()), fun _ _ => pure none, v⟩
def recast {v} {I : SigScheme Bytes fun _ => Out} (c : Vouched I) (L : Nilas.Committee Bytes) (vs : List Bytes) :
    Vouched (judge v) := ⟨L, c.S, c.rho, c.t1, c.terms, vs⟩
/-- A certificate with no signers, which holds the fields `f`, and the fields that such a certificate holds. -/
def foreign (f : Option Fields) : Vouched Y.I :=
  f.elim ⟨⟨0, 0, 0, []⟩, [], 0, 0, ⟨0, 0, []⟩, []⟩ fun f => ⟨⟨0, 0, 0, []⟩, [], f.rho, f.t1, f.terms, [List.ofFn f.h]⟩
def held (c : Vouched Y.I) : Option Fields :=
  if h : c.terms.notBefore ≤ c.terms.notAfter ∧ c.terms.notAfter < 2 ^ 64 ∧ c.terms.free.length ≤ 255 then
    some ⟨fix 64 (c.vouches.headD []), c.rho, c.t1, c.terms, h⟩ else none
/-- Nilas's game as the certified scheme, with two changes. An approver passes over an empty vouch, and a signer counts only if no
vouch under its key is empty. The reduction empties the vouches under keys whose seed is `ρ`, which the model's identity scheme
cannot test, once it has tested them itself. And an approver passes a certificate with no signers, which stands for one on a list
of another threshold or set that the reduction has tested. -/
abbrev leaf (Y : Setting) (n : ℕ) : Leaf (sharedH.sum (labelled Bytes Y.row.b)) := { nilasLeaf Y.P Y.I n with
  check := fun c => (if c.S = [] then pure (held c) else testVouches Y.P
    (judge fun k m σ => if σ = [] then pure True else Y.K.verify k m σ) (recast c c.L c.vouches)).via place
  unapproved := fun c f s g => ∃ j ∈ c.S, ∃ p k, g.2.keys[p]? = some k ∧ p ∉ g.2.corrupt ∧ c.L.key j = some k.1 ∧
    (∀ x ∈ c.S.zip c.vouches, c.L.key x.1 = some k.1 → x.2 ≠ []) ∧
    g.2.approvals p ⟨f.h, c.S, f.key g.1.1 s, f.terms⟩ (Nilas.formatted s.ctx s.M) < s.sigs.length }
/-- Free messages: those of `NilasRoot.X509.Free`, all under the empty context if the root certifies in the plain format alone, and
those with a unit. -/
def Free (both : Prop) (m : Bytes) : Prop :=
  _root_.NilasRoot.X509.Free m ∨ ¬ both ∧ Nilas.formatted [] [] <+: m ∨ _root_.NilasRoot.X509.Units m
/-- The composition of `NilasRoot.X509.join` on that scheme, under any anchor and serial number, and with the empty context free if
the root certifies in the plain format alone, and with the strings of other kinds of keys free. -/
abbrev join (n : ℕ) : Join := ⟨sharedH, Z₀, labelled Bytes Y.row.b, root, leaf Y n, fun _ _ _ => True,
  fun _ f m => pure (Forms F.both f m), Option _root_.NilasRoot.X509.View, fun f => some (_root_.NilasRoot.X509.view f),
  fun m => if Free F.both m then none else some (if ∃ f, Forms F.both f m then _root_.NilasRoot.X509.readForm m else none),
  fun v s g => v.elim (pure True) fun v => if h : ∃ f, _root_.NilasRoot.X509.view f = v then (leaf Y n).passes h.choose s g else pure False,
  Free F.both⟩

/-! ## The reduction -/
variable {n : ℕ} {C} (W : Tester C)
variable (n) in
abbrev Under := Prog _ (Two (join F n).all.V (join F n).game.R)
def send (z : (join F n).all.Z ⊕ (join F n).game.Q) :
    Under F n (Two (join F n).all.V (join F n).game.R z) := call z
def oracles {α : Type} (p : Nilas.Code Bytes Y.row.b α) : Under F n α :=
  (_root_.NilasRoot.onLeaf (Y := join F n) (p.via place)).via fun z => send F (.inl z)
def step (x : Nilas.Move Y.P Y.I) : Under F n x.Reply :=
  if h : x.isOracle then match x, h with | .point z, _ => oracles F (call z) else send F (.inr (.leaf ⟨x, h⟩))
def blank : Oracles := ⟨0, 0, 0, 0, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ => false, 0⟩
/-- A certificate on bytes, read as `vouchedOf` reads it (no oracle plays a part in that), for the test by `V`. -/
def certOf (a : Rho × Mat) (list cert : Slice U8) : Option (Vouched (judge (W.V a))) :=
  (vouchedOf blank (listOf (bytes list.val)).2 (listOf (bytes list.val)).1 (bytes cert.val)).map fun c => recast c c.L c.vouches
/-- The certificate with an empty vouch under each key whose seed is `ρ`. -/
def marked {v} (a : Rho × Mat) (c : Vouched (judge v)) : Vouched Y.I := ⟨c.L, c.S, c.rho, c.t1, c.terms,
  (c.S.zip c.vouches).map fun x => if ∃ k ∈ c.L.key x.1, fix 32 k = a.1 then [] else x.2⟩
/-- The approver's test at the list's own threshold, with the tester's hash for a list of the other set. -/
def tests {v} (list : Bytes) (c : Vouched (judge v)) : Nilas.Code Bytes Y.row.b (Option Fields) :=
  (testVouches { Y.P with T := c.L.t } _ c).via fun
    | .list L => if (listOf list).2 = Y.set then call (R := Nilas.Point.Ans) (.list L) else pure (W.hash list)
    | z => call z
/-- The certificate that the reduction passes on. -/
def sent {v} (a : Rho × Mat) (list : Bytes) (c : Vouched (judge v)) (f : Option Fields) : Vouched Y.I :=
  if Fits Y list then marked a c else foreign f
/-- The message for the fields `f`, in the format that the anchor names. The anchor's own key gets none. -/
def stringFor (anchor : Option x509.Anchor) (f : Fields) : Option Bytes :=
  anchor.elim (some (Nilas.formatted certContext f.bytes)) fun r => if keyBytes f = bytes r.key.val then none else
    (_root_.NilasRoot.X509.string (anchorOf r) (W.serial f.bytes) (List.ofFn f.h) (keyBytes f) f.terms).map (Nilas.formatted [])
def relay (i : Input root) : (x : Move Y root) → Notes → Under F n (x.Reply × Notes)
  | .own z, t => (·, t) <$> send F (.inl (.inr (.inl z)))
  | .leaf x, t => (Nilas.Code.relay x t).via (step F)
  | .root x ctx M, t => if ∀ y ∈ root.names x, (((bytes ctx.val).length ≤ 255 ∧ bytes ctx.val ≠ [] ∧
      ¬ label "nilas-root/" <+: bytes ctx.val) ∨ F.Other (bytes ctx.val) ∨ F.both ∧ _root_.NilasRoot.X509.Units y.2) ∧
      y.2 = Nilas.formatted (bytes ctx.val) (bytes M.val) ∨ y.2.head? = some 255 then
      (·, t) <$> send F (.inr (.root x)) else pure (none, t)
  | .approve x list p cert now anchor, t => if F.Holds i x list p anchor ∧ Short cert then
      (certOf W i.2.1 list cert).elim (pure (none, t)) fun c => do
        let f ← oracles F (tests W (bytes list.val) c)
        if Allows p c.terms now.val ∧ ∃ y ∈ root.names x, y.2 ∈ f.bind (stringFor W anchor) then
          (·, t) <$> send F (.inr (.approve x (sent i.2.1 (bytes list.val) c f))) else pure (none, t)
    else pure (none, t)
/-- The forgery in the model's values. A credential with no signature is shown at its first date and under the empty context. No
approver forms a string with dates out of order, so the join takes such a string at any time. -/
def Output.read (mat : Rho → Mat) (a : Rho × Mat) (o : Output F.Aux) :
    _root_.NilasRoot.Output (join F n) × Vouched Y.I :=
  let c := bytes o.cred.val; let e := 2016 + ((termsOf (c.drop 2016)).map (·.2)).getD 0
  let z := o.x509.elim (Nilas.formatted certContext (c.take e), c.drop e, c.drop 64) fun x =>
    (Nilas.formatted [] x.1, x.2, ((_root_.NilasRoot.X509.read x.1).map (·.pk)).getD [])
  let shown := if o.x509 = none ∧ o.sigs = [] then (((termsOf (c.drop 2016)).map (·.1.notBefore)).getD 0, [])
    else (o.now.val, bytes o.ctx.val)
  (⟨F.key o.aux, z.1, F.wit o.aux z.1 (sigOf z.2.1), mat (fix 32 z.2.2), shown.1, shown.2, bytes o.M.val,
    o.sigs.map fun σ => sigOf (bytes σ.val)⟩,
    ((certOf W a o.list o.cert).map (marked a)).getD ⟨⟨0, 0, 0, []⟩, [], 0, 0, ⟨0, 0, []⟩, []⟩)
/-- The reduction runs the adversary once. It relays Nilas's moves as `toModel` does, and runs each approver's tests itself first. -/
def toJoin (mat : Rho × Mat → Rho → Mat) (A : Adversary F) :
    (join F n).game.Adversary (_root_.NilasRoot.Output (join F n) × Vouched Y.I) := fun i =>
  (fun r => r.1.read F W (mat i.2.1) i.2.1) <$> (A i).serve (relay F W i) ⟨[], fun _ => none, 0, []⟩

/-! ## The claim -/
def Move.isOracle : Move Y root → Bool | .own _ => true | .leaf x => x.isOracle | _ => false
def Move.isOffer : Move Y root → Bool | .leaf x => x.isOffer | _ => false
variable {F} in
def Counted (A : Adversary F) (q N U w : ℕ) : Prop := ∀ i, (A i).Calls Move.isOracle q ∧
  (A i).Calls (fun x => !x.isOracle) N ∧ (A i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)
/-- **A win on the code forges against the root or wins Nilas's game.** The term `n / 2^256` pays for an identity key whose seed is `ρ`.
For `q` oracle calls and `N` other moves, let the identity scheme and `V` call `H` at most `qI` times, and a step of the root `w₀` times
on every path. An approver tests up to 128 vouches. Then the forger against the root and the adversary of Nilas's game have the counts below. -/
def Carried : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) [∀ z, Countable (Z₀.V z)] (root : Root (sharedH.sum Z₀))
  (F : Face Y root) (C : Calls Y) (W : Tester C.toOutside) (n : ℕ) (A : Adversary F), Y.Ok →
  (∀ k m σ, NoDraw (Y.K.verify k m σ)) →
  let J := join F n; let D := toJoin F W C.mat A
  let B := asNilas Y.P Y.I ((toLeaf J Prod.fst fun o _ => o.2).run D)
  chance F C.toOutside n A ≤ ENNReal.ofReal (J.broken D) + n / 2 ^ 256 ∧
  J.broken D ≤ J.rootTerm D + Nilas.chance Y.P Y.I n B ∧
  ∀ q N U w w₀ qI, Counted A q N U w → Nilas.Bounded Y.I qI → (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) →
    root.toChallenger.Works true Sum.isLeft w₀ → let test := 1 + 128 * qI
    Nilas.Counted Y.P Y.I B (q + test * N + (w₀ + test) * (N + 1)) N U w ∧
    ∀ i, ((_root_.NilasRoot.toRoot J Prod.fst).run D i).Calls Sum.isLeft
        (q + test * N + ((n + 1) * qI + Y.T + 5 + test) * (N + 1)) ∧
      ((_root_.NilasRoot.toRoot J Prod.fst).run D i).Calls Sum.isRight N
/-- **With Nilas's bound.** At each row, the chance of a win against the code is at most the advantage against the root plus
Nilas's classical bound, which ends in the identity keys' forgery and ML-DSA-65's own problems. -/
def Secure : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) [∀ z, Countable (Z₀.V z)] (root : Root (sharedH.sum Z₀))
  (F : Face Y root) (C : Calls Y) (W : Tester C.toOutside) (n q N U w w₀ qI : ℕ) (A : Adversary F), Y.Ok →
  (∀ k m σ, NoDraw (Y.K.verify k m σ)) → Counted A q N U w → Nilas.Bounded Y.I qI →
  (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) → root.toChallenger.Works true Sum.isLeft w₀ →
  let J := join F n; let D := toJoin F W C.mat A; let test := 1 + 128 * qI
  chance F C.toOutside n A ≤ ENNReal.ofReal (J.rootTerm D + Nilas.classicalSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n
    (q + test * N + (w₀ + test) * (N + 1)) N U w qI (asNilas Y.P Y.I ((toLeaf J Prod.fst fun o _ => o.2).run D))) +
    n / 2 ^ 256
/-- **The same under the rules on oracles**, which quantum adversaries meet at `Rules.quantum`. The adversary of the step keeps the
rules at the cost of the approvers' tests, so a bound of the root under the rules applies through `NilasRoot.Passes`. -/
def SecureRules : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) [∀ z, Countable (Z₀.V z)]
  (root : Root (sharedH.sum Z₀)) (F : Face Y root) (C : Calls Y) (W : Tester C.toOutside) (n N U w w₀ qI : ℕ) (A : Adversary F)
  (v : Rules), Y.Ok → (∀ k m σ, NoDraw (Y.K.verify k m σ)) →
  (∀ i, (A i).Calls (fun x => !x.isOracle) N ∧ (A i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)) →
  v.Bounds Move.isOracle A → Nilas.Bounded Y.I qI → (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) →
  root.toChallenger.Works true Sum.isLeft w₀ →
  let J := join F n; let D := toJoin F W C.mat A; let test := 1 + 128 * qI; let v' := v.under id (test * (N + 2))
  v'.Bounds Sum.isLeft D ∧ chance F C.toOutside n A ≤ ENNReal.ofReal (J.rootTerm D +
    Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n N U w qI
      (asNilas Y.P Y.I ((toLeaf J Prod.fst fun o _ => o.2).run D)) (v'.under (max · 1) ((w₀ + test) * (N + 2)))) + n / 2 ^ 256
/-- **The composition's costs.** The join meets the conditions of `NilasRoot.Join.Ok` and the costs of `NilasRoot.Join.Costs`, with the
approvers' tests counted, and the step sends as many moves as the adversary. So `NilasRoot.Counts`, `Passes`, `Reductions` and
`Lifts` apply to `join` and `toJoin`. -/
def JoinCosts : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) (root : Root (sharedH.sum Z₀)) (F : Face Y root)
  (C : Calls Y) (W : Tester C.toOutside) (n : ℕ), (∀ k m σ, NoDraw (Y.K.verify k m σ)) → (join F n).Ok ∧
  (∀ all own w₀ qI, Nilas.Bounded Y.I qI → root.toChallenger.Works all (own || ·.isLeft) w₀ →
    (join F n).Costs all w₀ ((n + 1) * qI + Y.T + 5) (1 + 128 * qI) own) ∧
  ∀ (A : Adversary F) N qI, (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) →
    (∀ i, (A i).Calls (fun x => !x.isOracle) N) → Sends Sum.isLeft (toJoin (n := n) F W C.mat A) N
/-- **The bound with numbers**, for a classical adversary with at most `2^128` calls in all, the approvers' tests and the root's calls of `H` included, and
`2^40` Offers: the root's advantage, the identity keys' forgeries, MSIS, 1.004 times MLWE and SelfTargetMSIS for each Offer, and
small terms. -/
def SecureAtRows : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) [∀ z, Countable (Z₀.V z)] (root : Root (sharedH.sum Z₀))
  (F : Face Y root) (C : Calls Y) (W : Tester C.toOutside) (n q N U w w₀ qI : ℕ) (A : Adversary F), Y.Ok →
  (∀ k m σ, NoDraw (Y.K.verify k m σ)) → Counted A q N U w → Nilas.Bounded Y.I qI →
  (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) → root.toChallenger.Works true Sum.isLeft w₀ →
  let J := join F n; let D := toJoin F W C.mat A; let test := 1 + 128 * qI
  let B := asNilas Y.P Y.I ((toLeaf J Prod.fst fun o _ => o.2).run D)
  Nilas.calls Y.P n (q + test * N + (w₀ + test) * (N + 1)) N w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chance F C.toOutside n A ≤ ENNReal.ofReal (J.rootTerm D + Nilas.outside Y.P Y.I n w B + 1.004 * stockTerms n U B + 1 / 2 ^ 203) +
    n / 2 ^ 256
/-- A quantum adversary of the game on the code. -/
abbrev Attacker := Quantum.Attacker (Input root) (Move Y root) Move.Reply (Output F.Aux)
/-- **The bound with numbers, against a quantum adversary** with `q` quantum calls in `d` layers and `h` classical calls, `N` other
moves and `U` Offers. `N'` bounds the adversary's calls, the approvers' tests, the root's calls of `H` and the reductions' own calls.
The root's calls of its own oracles are not counted. The root's term stays. -/
def SecureAtRowsQuantum : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) [∀ z, Countable (Z₀.V z)]
  (root : Root (sharedH.sum Z₀)) (F : Face Y root) (C : Calls Y) (W : Tester C.toOutside) (n N U w w₀ qI : ℕ) (A : Attacker F)
  (q d h N' : ℕ), Y.Ok → (∀ k m σ, NoDraw (Y.K.verify k m σ)) →
  (∀ i, (A.shadow i).Calls (fun x => !x.isOracle) N ∧ (A.shadow i).Calls Move.isOffer U ∧
    Leaves (fun o => o.sigs.length ≤ w) (A.shadow i)) → A.Caps Move.isOracle 1 q d h → Nilas.Bounded Y.I qI →
  (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) → root.toChallenger.Works true Sum.isLeft w₀ →
  let J := join F n; let D := toJoin F W C.mat A.shadow; let test := 1 + 128 * qI
  let B := asNilas Y.P Y.I ((toLeaf J Prod.fst fun o _ => o.2).run D)
  q + (h + test * (N + 2) + (w₀ + test) * (N + 2)) + Nilas.own Y.P n N w qI ≤ N' → d ≤ q → U ≤ N' → N' ≤ 2 ^ 256 →
  chance F C.toOutside n A.shadow ≤ ENNReal.ofReal (J.rootTerm D + Nilas.outside Y.P Y.I n w B + 1.006 * stockTerms n U B +
    N' ^ 3 / 2 ^ 506 + U * (d + 1) * N' / 2 ^ 359) + n / 2 ^ 256
variable {F} in
/-- The quantum program that the reduction to the composition makes of a quantum adversary. -/
def relayed (mat : Rho × Mat → Rho → Mat) (A : Attacker F) : Quantum.Attacker (Input root)
    ((join F n).all.Z ⊕ (join F n).game.Q) (Two (join F n).all.V (join F n).game.R)
    (_root_.NilasRoot.Output (join F n) × Vouched Y.I) :=
  ⟨A.S, A.start, fun i => (A.tree i).serve (relay F W i) (fun o _ => pure (o.read F W (mat i.2.1) i.2.1)) ⟨[], fun _ => none, 0, []⟩⟩
/-- **The reduction to the composition keeps a quantum adversary quantum.** The game and the reduction answer an oracle call by that
one call, and the reduction answers a move by at most the approvers' tests. Around an adversary with `q` quantum calls in `d` layers, `h` classical oracle calls and `N` moves on
each path, it is an adversary of the composition's game with the same quantum calls and layers, so the model's claims on its own
reductions (`NilasRoot.Reductions`, `Lifts`) apply to it. -/
def StaysQuantum : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) (root : Root (sharedH.sum Z₀)) (F : Face Y root)
  (C : Calls Y) (W : Tester C.toOutside) (n qI : ℕ), (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) →
  (∀ O i, Law.Pointwise Move.isOracle (fun _ => true) 1 (host F C.toOutside O i)) ∧
  (∀ i, Law.Pointwise Move.isOracle Sum.isLeft 1 (relay (n := n) F W i)) ∧
  ∀ mat (A : Attacker F) q d h N, A.Caps Move.isOracle 1 q d h →
    (∀ i, (A.tree i).Caps (fun x => !x.isOracle) (fun _ => True) q d N) →
    (relayed (n := n) W mat A).Caps Sum.isLeft 1 q d (h + (1 + 128 * qI) * N) ∧
    ∀ i, Alike (toJoin (n := n) F W mat A.shadow i) ((relayed (n := n) W mat A).shadow i)
end Refine.NilasRoot.Code
