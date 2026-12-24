import Sylvanite.Proof.Math.Cost.LayerRun
import Sylvanite.Spec.Final.RedEcho
import Sylvanite.Proof.Math.Pack
import Sylvanite.Gen.Reduce.Dummy
import Sylvanite.Gen.Reduce.Books
/-! What the layers need of dummy.rs: it computes the simulated client and the public answers. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl
open Final Cost Privacy

abbrev bv (v : alloc.vec.Vec U8) : Bytes := bytesV v.val
abbrev bs (v : Slice U8) : Bytes := bytesV v.val

/-- The strings that `layer::not_coins` accepts. -/
def notCoins (b : Bytes) : Bool :=
  !(decide (b.length = num(digestBytes + 24)) && ((decide (0x18 ≤ (b.getD 4 0).toNat) && decide ((b.getD 4 0).toNat ≤ 0x1d))
    || decide ((b.getD 4 0).toNat = 0x47)))

/-- Strings of the kind of H2. -/
def two (b : Bytes) : Bool := decide (8 ≤ b.length) && decide ((b.getD 4 0).toNat = 2)

/-- `O` is `H`, except perhaps on coin streams and on calls of H2. -/
def Near (H O : Bytes → Block) : Prop := ∀ b, notCoins b → ¬ two b → O b = H b

theorem Near.refl (H) : Near H H := fun _ _ _ => rfl

/-- `retryN` for a law. -/
noncomputable def triesLaw {α : Type} (p : PMF (Option α)) : ℕ → PMF (ℕ × Option α)
  | 0 => PMF.pure (0, none)
  | n + 1 => p.bind fun
    | some a => PMF.pure (1, some a)
    | none => (triesLaw p n).map fun r => (r.1 + 1, r.2)

/-- The relations between Rust values and values of the specification do not depend on the hash
function. -/
structure ClientCode (cx : params_ctx.Ctx) (S : Scheme Bytes (fun _ => Block) ℕ) (L : S.Last)
    (X : S.ClientSim) (E : S.Echo X) (ε : ℝ≥0∞) where
  (T Sel : Type)
  Key : keygen.Key → S.CK → Prop
  Tw : phash.Tweak → Bytes → T → Prop
  Dm : dummy.Dummy → X.St → Prop
  Src : alloc.vec.Vec U32 → Sel → Prop
  /-- One attempt to blind: the request and the session. -/
  att : (Bytes → Block) → S.CK → Bytes → T → PMF (Option (Bytes × X.St))
  /-- The selector. -/
  sel : PMF Sel
  /-- The verdict on a response. -/
  ver : (Bytes → Block) → X.St → Sel → Bytes → Bool
  /-- The session after the verdict. -/
  spent : X.St
  nOut : S.nOut = cx.s.n_main.val ∧ S.nOut ≤ 1024
  out : S.out = uniformDigest
  nameRef : ∀ r, L.name r = pure r
  lastOut : ∀ q r, L.out q r = (Hash.bytes (List.ofFn r)).take num(digestBytes)
  patch : ∀ q r y, y.length = num(digestBytes) → L.patch q r y = block [y ++ (Hash.bytes (List.ofFn r)).drop num(digestBytes)]
  verdict : ∀ r t n m b, L.verdict r t n m b = pure 0
  req_id : ∀ p req : Slice U8, p.length + req.length ≤ Usize.max →
    books.req_id cx p req ⦃ k => bv k = bs p ++ S.reqId (bs req) ∧ k.length ≤ p.length + req.length ⦄
  parse : ∀ b : Slice U8, books.parse cx b ⦃ o =>
    o.map (fun x => (bv x.1, bv x.2.1, bv x.2.2)) = L.parse (bs b) ∧
      ∀ x ∈ o, x.2.1.length + x.2.2.length ≤ b.length ⦄
  load : ∀ O pk, @dummy.load (Hasher.oracle O) cx pk ⦃ o =>
    ∃ o', (S.validate (bs pk) none).eval O = PMF.pure (0, o') ∧ Option.Rel Key o o' ⦄
  vet : ∀ O pk r, @dummy.vet (Hasher.oracle O) cx pk r ⦃ o =>
    ∃ o', (S.validate (bs pk) (some (bs r))).eval O = PMF.pure (0, o') ∧ Option.Rel Key o o' ⦄
  stored : ∀ O sh r, @dummy.stored (Hasher.oracle O) cx sh r ⦃ o =>
    ∃ o', (S.stored (bs sh) (bs r)).eval O = PMF.pure (0, o') ∧ Option.Rel Key o o' ⦄
  reference : ∀ key ck, Key key ck →
    dummy.reference cx key.kid ⦃ r => bv r = S.cref ck ∧ r.length = num(digestBytes + 1) ⦄
  prepare : ∀ O key ck info (m : Slice _) (o : Usize), Key key ck → o.val ≤ m.length →
    @dummy.prepare (Hasher.oracle O) cx key info m o ⦃ r =>
      let start := (X.start ck (bs info) ((m.val.drop o.val).map fun x => x.val.length)).eval O
      match r with
      | none => start = PMF.pure (0, none)
      | some tw => ∃ h, Tw tw (bs info) h ∧ m.length = o.val + S.nOut ∧ start = triesLaw (att O ck (bs info) h) 32 ⦄
  /-- The tag value `h` need not be the one that the hash function gives. -/
  blind : ∀ H key ck info tw h, Key key ck → Tw tw (bs info) h →
    ∃ p : Comp Bytes (fun _ => Block) (Option (Bytes × X.St)),
      Close ε (att H ck (bs info) h) (Sylvanite.out (unif _) p []) ∧ ∀ H' F, Near H H' →
      @dummy.blind (Hasher.oracle (blend notCoins H' F)) cx key info tw ⦃ r => ∃ o,
        p.eval F = PMF.pure o ∧
        Option.Rel (fun a b => bv a.1 = b.1 ∧ a.1.length < 2 ^ 24 ∧ Dm a.2 b.2) r o ⦄
  answer : ∀ O d st, Dm d st → @dummy.answer (Hasher.oracle O) cx d ⦃ r =>
    (E.reply st).eval O = PMF.pure (bv r) ∧ r.length < 2 ^ 20 ⦄
  pick : ∃ p : Comp Bytes (fun _ => Block) Sel, Sylvanite.out (unif _) p [] = sel ∧ ∀ H F,
    @dummy.pick (Hasher.oracle (blend notCoins H F)) cx ⦃ r => ∃ s, p.eval F = PMF.pure s ∧ Src r s ⦄
  accepts : ∀ O d st src s resp, Dm d st → Src src s →
    @dummy.accepts (Hasher.oracle O) cx d src resp ⦃ b => b = ver O st s (bs resp) ⦄
  finish : ∀ H d st resp, Dm d st →
    ((X.finish st resp).eval H).map (fun o => (o.1.1, o.1.2.isSome, o.2)) =
      sel.map fun s => (0, ver H st s resp, spent)
  finish_spent : ∀ H resp, (X.finish spent resp).eval H = PMF.pure ((0, none), spent)
  again : ∀ O pk info req, @dummy.again (Hasher.oracle O) cx pk info req ⦃ b => ∀ resp,
    (E.again (bs pk) (bs info) (bs req) resp).eval O = PMF.pure (0, if b then some resp else none) ⦄
  verified : ∀ O key ck info req, Key key ck →
    (do let k ← dummy.renew cx key; @dummy.verified (Hasher.oracle O) cx k info req) ⦃ b =>
      ∀ pk r resp, (S.validate pk (some r)).eval O = PMF.pure (0, some ck) →
        (E.again pk (bs info) (bs req) resp).eval O = PMF.pure (0, if b then some resp else none) ⦄
  permit : ∀ O r info len, @dummy.permit (Hasher.oracle O) cx r info len ⦃ b =>
    (L.permit (bs r) (bs info) len.val).eval O = PMF.pure (0, b) ⦄
  near : ∀ H O, Near H O → att O = att H ∧ ver O = ver H ∧
    (∀ pk r, (S.validate pk r).eval O = (S.validate pk r).eval H) ∧
    (∀ sh r, (S.stored sh r).eval O = (S.stored sh r).eval H) ∧
    ∀ ck t l, (X.start ck t l).eval O = (X.start ck t l).eval H
  parse_two : ∀ b, ¬ two b → L.parse b = none
  quiet : let w := fun b => if two b then 1 else 0
    (∀ pk r, (S.validate pk r).Cost w 0) ∧ (∀ sh r, (S.stored sh r).Cost w 0) ∧
    (∀ ck t l, (X.start ck t l).Cost w 0) ∧ ∀ st r, (X.finish st r).Cost w 0

end Sylvanite.Impl
