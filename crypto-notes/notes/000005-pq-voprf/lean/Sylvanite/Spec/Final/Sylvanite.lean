import Sylvanite.Spec.Final.Simulator
import Sylvanite.Spec.Final.Refine
import Sylvanite.Spec.WireGames
import Sylvanite.Spec.BytesKey
import Sylvanite.Spec.GamesObserve
import Sylvanite.Spec.Math.Protocol.Bytes.EncodeInj
/-!
Sylvanite as a `Scheme`. `typed` asks the typed hash queries of Spec/Seeded and, for two calls,
strings; `scheme` reads everything from one oracle on strings.
-/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Hash
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

/-- The parties on byte strings, each with its leakage. -/
structure Parties (Leak : Type) where
  keyGen : Digest → (C.seeding N).M (Leak × Option (Fin P.keyTries × (C.suite N).ServerKey))
  validate : Bytes → (C.seeding N).M (Leak × Option (C.suite N).ClientKey)
  load : Bytes → (C.seeding N).M (Leak × Option (C.suite N).ClientKey)
  blind : (C.suite N).ClientKey → Bytes → List Bytes → Digest →
    (C.seeding N).M (Leak × Option (Bytes × (C.suite N).ClientState))
  blindEval : (C.suite N).ServerKey → Bytes → Bytes → (C.seeding N).M (Leak × Option Bytes)
  finalize : (C.suite N).ClientState → Bytes → (C.seeding N).M (Leak × Option (C.suite N).Outputs)
  evaluate : (C.suite N).ServerKey → Bytes → Bytes → (C.seeding N).M (Leak × Option Digest)
  verify : (C.suite N).ServerKey → Bytes → Bytes → Bytes → (C.seeding N).M (Leak × Bool)
  /-- On the key and its encoding. -/
  upkeep : (C.suite N).ServerKey → Bytes → (C.seeding N).M Leak
  /-- What a call shows that is refused at once. -/
  refused : Leak

/-- The loader of the short form: `A` and the id are recomputed, no proof is checked. -/
noncomputable def loadShort (b : Bytes) : (C.seeding N).M (Option (C.suite N).ClientKey) :=
  match partialInv (fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2)) b with
  | none => pure none
  | some (pk, d) => do
    let some A := C.toA (← (C.seeding N).lift (hash (.expA pk.seed))) | pure none
    let kid ← (C.seeding N).kidFrom pk d
    pure (some ⟨kid, ⟨pk.mat, A⟩⟩)

variable {C N} (W : (C.suite N).Codec)

/-- No valid public key or request has 2^20 bytes. A longer string is treated as empty, which is
refused. -/
def cut (b : Bytes) : Bytes := if b.length < 2 ^ 20 then b else []

/-- The parties of Spec/WireGames. Blind leaks its number of attempts; nothing else leaks. -/
noncomputable def attempts : Parties C N ℕ where
  keyGen s := (0, ·) <$> (C.seeding N).keyGen s
  validate b := (0, ·) <$> (C.seeding N).wValidate W (cut b)
  load b := (0, ·) <$> loadShort C N b
  blind := (C.seeding N).wBlind W
  blindEval sk t r := (0, ·) <$> (C.seeding N).wEvaluate W sk t (cut r)
  finalize st r := (0, ·) <$> (C.seeding N).wFinalize W st r
  evaluate sk t x := (0, ·) <$> (C.seeding N).wPrf W sk.kid sk.coins.k t x
  verify sk t x y := (fun o => (0, decide (o.map encD = some y))) <$>
    (C.seeding N).wPrf W sk.kid sk.coins.k t x
  upkeep _ _ := pure 0
  refused := 0

variable (C N) in
/-- Strings and typed queries. -/
abbrev TQ := Bytes ⊕ (C.seeding N).Q
variable (C N) in
abbrev TR : TQ C N → Type := SumR (RB Bytes Block) (C.seeding N).R

/-- The first `digestBytes` bytes of the hash of a string. -/
def hashStr (b : Bytes) : Comp (TQ C N) (TR C N) Digest :=
  digest <$> Comp.ask (Q := TQ C N) (R := TR C N) (.inl b)

/-- The reference of a key: the suite's id byte, then the key id. -/
def kref (C : Consts P) (kid : Digest) : Bytes := BitVec.ofNat 8 C.id :: encD kid

/-- The input of the key-derivation function of SPEC 9.1. -/
def deriveIn (C : Consts P) (master label : Bytes) : Bytes :=
  "Sylvanite-v1-DeriveKey".toList.map (BitVec.ofNat 8 ·.toNat) ++ [0, BitVec.ofNat 8 C.id] ++
    bytes [BitVec.ofNat 64 master.length] ++ master ++ label

/-- Keeps a key only if it has the expected reference. -/
def expect {Leak} (ref : Option Bytes) (r : Leak × Option (C.suite N).ClientKey) :
    Leak × Option (C.suite N).ClientKey :=
  (r.1, r.2.filter fun k => ref.all (· = kref C k.kid))

noncomputable abbrev uniformDigest : PMF Bytes := (PMF.uniformOfFintype Digest).map encD

/-- The function of a key, with the symbol multiplied by `δ`. `Good` is the size condition on key
witnesses. -/
noncomputable def keyFn (Good : P.PkWit → Prop) (ck : (C.suite N).ClientKey) (δ : P.F)
    (tag input : Bytes) : (C.seeding N).M (Option Bytes) :=
  match partialInv W.tag tag, partialInv W.input input with
  | some t, some x => (C.seeding N).lift do
    let some h := (C.suite N).H.toH (← hash (.ht ck.kid t)) | pure none
    let v : P.F := (C.suite N).H.toX (← hash (.h1 ck.kid t x))
    let z := P.tagKey ((C.suite N).keyOf Good ck.K) h + v
    if v = 0 ∨ z = 0 then pure none else
    (fun d => some (encD d)) <$> hash (S := C.suite N) (.h2 ck.kid t x (δ * P.chi z))
  | _, _ => pure none

variable {Leak : Type} (Y : Parties C N Leak) (Good : P.PkWit → Prop)

noncomputable def typed : Scheme (TQ C N) (TR C N) Leak where
  SK := (C.suite N).ServerKey × Bytes
  CK := (C.suite N).ClientKey
  St := Option (C.suite N).ClientState
  nOut := P.nMain
  out := uniformDigest
  seed := uniformDigest
  master := uniformDigest
  derive m l := encD <$> hashStr (deriveIn C m l)
  keyGen s := match partialInv encD s with
    | none => pure (Y.refused, none)
    | some s => liftR do
      let (l, k) ← Y.keyGen s
      let some (a, k) := k | pure (l, none)
      let d ← extra (Z := C.seeding N) (.kid2 k.π)
      pure (l, some ((k, C.encSk s a d k.kid), W.pk (k.pk, k.π)))
  secret := Prod.snd
  ref k := kref C k.1.kid
  blindEval k t r := liftR (Y.blindEval k.1 t r)
  evaluate k t x := Prod.map id (Option.map encD) <$> liftR (Y.evaluate k.1 t x)
  verify k t x y := liftR (Y.verify k.1 t x y)
  upkeep k := (·, some (W.pk (k.1.pk, k.1.π))) <$> liftR (Y.upkeep k.1 k.2)
  reqId r := r.take (8 * P.ctWords)
  validate pk ref := expect ref <$> liftR (Y.validate pk)
  shorten b := match partialInv (fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2) (cut b) with
    | none => pure none
    | some (pk, π) => do
      let some _ := C.toA (← liftR ((C.seeding N).lift (hash (.expA pk.seed)))) | pure none
      (fun d => some (C.encPk pk (List.ofFn d))) <$> hashStr (hashIn (tg C.id 0 2) π)
  stored sh ref := expect (some ref) <$> liftR (Y.load sh)
  cref k := kref C k.kid
  blind k t xs := do
    let rnd ← Comp.coin (PMF.uniformOfFintype Digest)
    Prod.map id (Option.map (Prod.map id some)) <$> liftR (Y.blind k t xs rnd)
  finalize
    | none, _ => pure ((Y.refused, none), none)
    | some st, r => (fun o => ((o.1, o.2.map fun y => List.ofFn fun i => encD (y i)), none)) <$>
        liftR (Y.finalize st r)
  fn pk _ t x := liftR do
    let some ck ← (C.seeding N).wValidate W (cut pk) | pure none
    keyFn W Good ck 1 t x

/-- A validated key is good if it has a witness. -/
noncomputable def goodKey (pk _ref : Bytes) : Comp (TQ C N) (TR C N) Bool := liftR do
  let some ck ← (C.seeding N).wValidate W (cut pk) | pure false
  pure (by classical exact decide (∃ w : P.PkWit, w.Encrypts ck.K ∧ Good w))

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

/-- Sylvanite over one hash function from strings to 136 bytes. -/
noncomputable def scheme : Scheme Bytes (RB Bytes Block) Leak := (typed W Y Good).lower β.lower

/-! ### The simulators, for the parties `attempts` -/

/-- A simulated session: key id, tag, ciphertext and the slot values that the server decrypts. -/
abbrev Dummy (P : Params) := Digest × Consts.Tag P × P.Ct × (P.Slot → P.F)

/-- Blind with a dummy in every slot, and the verdict from the slot values. -/
noncomputable def clientSim : (typed W (attempts W) Good).ClientSim where
  St := Option (Dummy P)
  Dev := P.F
  start ck tag lens := match partialInv W.tag tag with
    | some t => if lens.length ≠ P.nMain ∨ ∃ n ∈ lens, 65535 ≤ n then pure (0, none) else
      Prod.map id (Option.map fun o => (W.req o.1, some (ck.kid, t, o.1.ct, o.2))) <$>
        liftR ((C.seeding N).lift ((C.suite N).dummyBlind ck t))
    | none => pure (0, none)
  finish
    | none, _ => pure ((0, none), none)
    | some (kid, t, ct, z), r => match partialInv W.resp r with
      | none => pure ((0, none), none)
      | some r => (fun ok => ((0, if ok then some (List.ofFn ((C.suite N).delta z r)) else none),
          none)) <$> liftR ((C.seeding N).lift ((C.suite N).simAccept kid t ct z r))
  one := 1
  fn ck δ t x := liftR (keyFn W Good ck δ t x)

/-- The same simulator over strings. -/
noncomputable def _root_.Sylvanite.Final.Scheme.ClientSim.lower {Q Q' R R' Leak}
    {S : Scheme Q' R' Leak} (X : S.ClientSim) (ι : ∀ q, Comp Q R (R' q)) : (S.lower ι).ClientSim :=
  { X with
    start := fun k t l => (X.start k t l).subst ι
    finish := fun st r => (X.finish st r).subst ι
    fn := fun k d t x => (X.fn k d t x).subst ι }

/-- Last queries among the queries `Q`, when the others are answered by programs over `Q`. -/
def _root_.Sylvanite.Final.Scheme.Last.left {Q Q₁ R R₁ Leak} {S : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak}
    (L : S.Last) (ι : ∀ q, Comp Q R (SumR R R₁ q)) : (S.lower ι).Last where
  name r := (L.name r).subst ι
  parse q := L.parse (.inl q)
  point k t x := (·.bind Sum.getLeft?) <$> (L.point k t x).subst ι
  out q := L.out (.inl q)
  patch q := L.patch (.inl q)
  permit r t n := (L.permit r t n).subst ι
  verdict r t n m b := (L.verdict r t n m b).subst ι

/-- The string that H2 hashes. -/
def h2In (C : Consts P) (k : Digest × Bytes × Bytes × Bytes) : Bytes :=
  frame (tg C.id 2 0) [encD k.1, k.2.1, k.2.2.1, k.2.2.2]

/-- The output is the first `digestBytes` bytes of the call of H2, asked as a string. -/
noncomputable def lastT : (typed W (attempts W) Good).Last where
  name ref := pure ref
  parse
    | .inl b => (partialInv (h2In C) b).map fun k => (kref C k.1, k.2.1, k.2.2.1)
    | .inr _ => none
  point k tag x := match partialInv W.tag tag, partialInv W.input x with
    | some t, some x' => liftR <| (C.seeding N).lift do
      let some h := (C.suite N).H.toH (← hash (.ht k.1.kid t)) | pure none
      let v : P.F := (C.suite N).H.toX (← hash (.h1 k.1.kid t x'))
      let z := P.tagKey k.1.coins.k h + v
      pure (if v = 0 ∨ z = 0 then none else
        some (.inl (h2In C (k.1.kid, tag, x, Params.encF (P.chi z)))))
    | _, _ => pure none
  out
    | .inl _, r => encD (digest r)
    | .inr _, _ => []
  patch
    | .inl _, r, y => fun i => if i.val < num(digestWords) then wordAt y i else r i
    | .inr _, r, _ => r
  permit ref tag len := match partialInv (kref C) ref, partialInv W.tag tag with
    | some kid, some t => if 65535 ≤ len then pure (0, false) else
      (fun r => (0, ((C.suite N).H.toH r).isSome)) <$> liftR ((C.seeding N).lift (hash (.ht kid t)))
    | _, _ => pure (0, false)
  verdict _ _ _ _ _ := pure 0

/-- The typed form of a call of H2. -/
def isH2 : TQ C N → Bool
  | .inr (.inl (.inl (.h2 ..))) => true
  | _ => false

/-- Asks a typed call of H2 as a string. -/
noncomputable def asString : ∀ q : TQ C N, Comp (TQ C N) (TR C N) (TR C N q)
  | .inr (.inl (.inl (.h2 kid t x F))) => hashStr (h2In C (kid, W.tag t, W.input x, Params.encF F))
  | q => Comp.ask q

/-- The same over strings. -/
noncomputable def last : (scheme W (attempts W) Good β).Last := (lastT W Good).left β.lower

end Sylvanite.Final
