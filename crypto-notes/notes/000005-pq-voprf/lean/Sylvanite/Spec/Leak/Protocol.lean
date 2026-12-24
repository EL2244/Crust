import Meta.Num
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Spec.Final.Sylvanite
/-!
The parties with what they declassify (SPEC 10), in the order of the code. A call whose trace
depends on public inputs alone (validation, loading a short key, BlindEvaluate) shows nothing.
Stored keys are those that KeyGen made. The API adds repeated calls, the verdicts of its fault
checks, which are constant, and the public key, its reference and their validation.
-/
namespace Sylvanite.Leak
open Function (partialInv)
open Suite Seeding Words Final Classical
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows)

/-- The number of attempts and the declassified words. Blind fails with InvalidInput if it made
no attempt and with BlindError otherwise; every other call has one kind of error. -/
abbrev Shown := ℕ × Words

/-- The first attempt that succeeds, with what all attempts show. -/
def firstL {Q R} {T α : Type} (c : T → Comp Q R (Words × Option α)) :
    List T → Comp Q R (Shown × Option α)
  | [] => pure ((0, []), none)
  | t :: ts => c t >>= fun
    | (l, some a) => pure ((1, l), some a)
    | (l, none) => (fun r => ((r.1.1 + 1, l ++ r.1.2), r.2)) <$> firstL c ts

/-- `f a` for each `a` up to the first one that is `bad`. -/
noncomputable def upTo {α : Type} (f : α → Words) (bad : α → Prop) : List α → Words
  | [] => []
  | a :: as => f a ++ if bad a then [] else upTo f bad as

/-- The verdicts of TagLift: 1 for a short lift. -/
noncomputable def tagShown (r : C.hashes.RT) : Words :=
  (List.finRange P.e).flatMap fun b =>
    let short c := Neg.nsq (P.short (Consts.wideP P (r b c))) ≤ P.Fh2
    upTo (fun c => bit (short c)) short (List.finRange 64)

/-! ### Keys -/

variable (C) in
/-- A matrix in value form, row by row. -/
noncomputable def values {r c : ℕ} {κ : Type} (ix : κ ≃ Fin c) (M : Matrix (Fin r) κ P.Rq) : Words :=
  [flat3 fun i j u => (Neg.ntt C.logN C.ψ C.hψ (M i (ix.symm j)) u).val]

variable (C) in
/-- `rho` and the rejected words of the entries of `A`. -/
noncomputable def seedShown (ρ : Digest) (raw : C.hashes.RA) : Words :=
  digest ρ ++ upTo (fun ij => Sampler.rejects P.q C.qb P.N (raw ij).word)
    (fun ij => C.unifN (raw ij) = none) (List.finRange _ ×ˢ List.finRange _)

variable (C) in
noncomputable def bodyShown (M : P.PubMat) : Words :=
  values C (Equiv.refl _) M.B ++ values C finProdFinEquiv M.U ++ values C finProdFinEquiv M.V

noncomputable def keyAttempt (t : (C.seeding N).KT) :
    (C.suite N).M (Words × Option (C.suite N).ServerKey) := do
  let raw ← hash (S := C.suite N) (.expA t.1)
  let l := seedShown C t.1 raw
  let some A := C.toA raw | pure (l, none)
  let c := C.keyCoins t.2
  let pk : PubKey C.hashes := ⟨t.1, c.pub A⟩
  let l := l ++ bodyShown C pk.mat ++ bit (¬ c.K2)
  if ¬ c.K2 then pure (l, none) else
  let l := l ++ L.coinsPk (t.2 (.inr (.inr (.inr ())))).word
  let some r := (C.seeding N).keyProver t | pure (l, none)
  let l := l ++ bit (N.cert c.wit)
  if ¬ N.cert c.wit then pure (l, none) else
  let o ← liftPk (S := C.suite N) (L.provePk pk A c.wit ((C.seeding N).keyMask t) r)
  let some π := o.2 | pure (l ++ o.1, none)
  let kid ← hash (S := C.suite N) (.kid pk π)
  pure (l ++ o.1, some ⟨pk, π, kid, A, c⟩)

/-- KeyGen on given tapes. -/
noncomputable def keyGenOn (ts : Fin P.keyTries → (C.seeding N).KT) :
    (C.seeding N).M (Shown × Option (Fin P.keyTries × (C.suite N).ServerKey)) :=
  (C.seeding N).lift (firstL (fun a => Prod.map id (Option.map (a, ·)) <$> keyAttempt L (ts a))
    (List.finRange _))

noncomputable def keyGen (seed : Digest) := (C.seeding N).keyTapes seed >>= keyGenOn L

/-- Whether each of the first `n` elements of `b` is out of range, up to the first that is. -/
noncomputable def elements (P : Params) (n : ℕ) (b : Bytes) : Words :=
  let big i := P.p ≤ Nat.ofDigits 256 (((b.drop (num(fpBytes) * i)).take num(fpBytes)).map BitVec.toNat)
  upTo (fun i => bit (big i)) big (List.range n)

/-- Loading the secret key of `k`: the header is right, the key is drawn again, its id matches
and (K2) holds. -/
noncomputable def loadSk (k : (C.suite N).ServerKey) : (C.suite N).M Words :=
  (fun raw => [[1]] ++ seedShown C k.pk.seed raw ++ bodyShown C k.pk.mat ++ [[0], [0]]) <$>
    hash (S := C.suite N) (.expA k.pk.seed)

/-- KeyGen, and loading the key that it returns. -/
noncomputable def keyGenLoad (seed : Digest) :
    (C.seeding N).M (Shown × Option (Fin P.keyTries × (C.suite N).ServerKey)) := do
  let g ← keyGen L seed
  let some k := g.2 | pure g
  (fun l => ((g.1.1, g.1.2 ++ l), g.2)) <$> (C.seeding N).lift (loadSk k.2)

/-- Loading an evaluation key that was exported. -/
def loadEk (P : Params) : Words := [1] :: List.replicate (P.e + 1) [0]

/-- Loading the key `k` from `sk`, computing the public key again, and loading `ek`. -/
noncomputable def upkeep (k : (C.suite N).ServerKey) (sk : Bytes) : (C.seeding N).M Shown := do
  let l ← (C.seeding N).lift (loadSk k)
  let some seed := partialInv encD ((sk.drop 2).take num(digestBytes)) | pure (0, l)
  let g ← keyGen L seed
  pure (g.1.1, l ++ g.1.2 ++ loadEk P)

/-! ### Blind and Finalize -/

/-- One attempt with slot points `xs`. It returns the request and the secrets drawn. -/
noncomputable def attempt (ck : (C.suite N).ClientKey) (tag : C.hashes.Tag) (h : Fin P.e → P.F)
    (xs : P.Slot → Option P.F) (t : (C.seeding N).BT) :
    Comp N.cl.Q N.cl.R (Words × Option ((C.suite N).Request × (C.suite N).Enc)) := do
  let some c := C.enc N h xs t | pure ([[1]], none)
  let ct := c.ct ck.K
  let l := [[0], flat3 fun γ a i => (ct.cu γ a i).val, flat3 fun γ a i => (ct.cv γ a i).val] ++
    L.coinsCl (t (.inr (.inr (.inr (.inr (.inr (.inr ()))))))).word
  let some r := (C.seeding N).prover t | pure (l, none)
  let o ← L.proveCl ⟨ck.kid, tag, h, ct⟩ ck.K c.wit c.mask r
  let some π := o.2 | pure (l ++ o.1, none)
  let short := c.wit.Short ck.K h ct
  pure (l ++ o.1 ++ bit short, if short then some (⟨ct, π⟩, c) else none)

/-- The tests `x_i = 0`, up to the first that holds. -/
noncomputable def points {n : ℕ} (x : Fin n → P.F) : Words :=
  upTo (fun i => bit (x i = 0)) (x · = 0) (List.finRange n)

/-- Blind on given tapes. -/
noncomputable def blindOn (ck : (C.suite N).ClientKey) (tag : C.hashes.Tag)
    (inputs : (C.suite N).Inputs) (ts : List (C.seeding N).BT) :
    (C.suite N).M (Shown × Option ((C.suite N).Request × (C.suite N).ClientState)) := do
  let raw ← hash (S := C.suite N) (.ht ck.kid tag)
  let some h := C.hashes.toH raw | pure ((0, tagShown raw), none)
  let x ← forFin fun i => C.hashes.toX <$> hash (S := C.suite N) (.h1 ck.kid tag (inputs i))
  if ∃ i, x i = 0 then pure ((0, tagShown raw ++ points x), none) else
  let r ← liftCl (S := C.suite N) (firstL (fun t =>
    let xs := (C.suite N).slotX x (C.sel (t (.inl ())))
    Prod.map id (Option.map fun o => (o.1, ⟨ck.kid, tag, inputs, o.1.ct, C.sel (t (.inl ())),
      (C.suite N).blindOf xs (P.slots o.2.w)⟩)) <$> attempt L ck tag h xs t) ts)
  pure ((r.1.1, tagShown raw ++ points x ++ r.1.2), r.2)

variable (W : (C.suite N).Codec)

noncomputable def blind (ck : (C.suite N).ClientKey) (info : Bytes) (inputs : List Bytes)
    (rnd : Digest) : (C.seeding N).M (Shown × Option (Bytes × (C.suite N).ClientState)) :=
  match partialInv W.tag info, partialInv W.inputs inputs with
  | some t, some xs => do
    let ts ← (C.seeding N).blindTapes rnd ck.kid t xs
    Prod.map id (Option.map (Prod.map W.req id)) <$>
      (C.seeding N).lift (blindOn L ck t xs (List.ofFn ts))
  | _, _ => pure ((0, []), none)

/-- The range tests of the response and, if they and the order test pass, whether the check hash
differs. -/
noncomputable def finalShown (resp : Bytes) (accepted : Bool) : Words :=
  if resp.length ≠ num(fpBytes) * P.nMain + if P.nChk = 0 then 0 else num(digestBytes) then [] else
  elements P P.nMain resp ++ match partialInv W.resp resp with
    | some r => if P.nChk = 0 ∨ ∃ i, r.y i ^ P.l ≠ 1 then [] else bit (¬ accepted)
    | none => []

/-! ### Direct evaluation and test of an output, and the parties -/

noncomputable def evaluate (k : (C.suite N).ServerKey) (info input : Bytes) :
    (C.seeding N).M (Shown × Option Digest) :=
  match partialInv W.tag info with
  | some t => (C.seeding N).lift do
    let raw ← hash (S := C.suite N) (.ht k.kid t)
    let l := tagShown raw
    let some h := C.hashes.toH raw | pure ((0, l), none)
    let some i := partialInv W.input input | pure ((0, l), none)
    let x := C.hashes.toX (← hash (S := C.suite N) (.h1 k.kid t i))
    let z := P.tagKey k.coins.k h + x
    if x = 0 then pure ((0, l ++ [[1]]), none) else
    if z = 0 then pure ((0, l ++ [[0], [1]]), none) else
    (fun d => ((0, l ++ [[0], [0]]), some d)) <$> hash (S := C.suite N) (.h2 k.kid t i (P.chi z))
  | none => pure ((0, []), none)

/-- A test of an output shows the verdicts of TagLift and, if the lift succeeds, whether the output differs. It shows
nothing if tag, input or output is not an encoding. -/
noncomputable def verify (k : (C.suite N).ServerKey) (info input out : Bytes) :
    (C.seeding N).M (Shown × Bool) :=
  match partialInv W.tag info, partialInv W.input input, partialInv encD out with
  | some t, some _, some _ => do
    let raw ← (C.seeding N).lift (hash (S := C.suite N) (.ht k.kid t))
    let some _ := C.hashes.toH raw | pure ((0, tagShown raw), false)
    let o ← (C.seeding N).wPrf W k.kid k.coins.k info input
    pure ((0, tagShown raw ++ bit (o.map encD ≠ some out)), decide (o.map encD = some out))
  | _, _, _ => pure ((0, []), false)

/-- The parties with the leakage of the code. -/
noncomputable def parties : Parties C N Shown where
  keyGen := keyGenLoad L
  validate b := ((0, []), ·) <$> (C.seeding N).wValidate W (Final.cut b)
  load b := ((0, []), ·) <$> loadShort C N b
  blind := blind L W
  blindEval sk t r := ((0, []), ·) <$> (C.seeding N).wEvaluate W sk t (Final.cut r)
  finalize st r := (fun o => ((0, finalShown W r o.isSome), o)) <$> (C.seeding N).wFinalize W st r
  evaluate := evaluate W
  verify := verify W
  upkeep := upkeep L
  refused := (0, [])

/-- Two families of parties return the same results, and Blind makes as many attempts. All but
`keyGen`, `evaluate` and `verify` are equal as programs once the leakage is dropped. -/
structure SameResults (Y : Parties C N Shown) (Y' : Parties C N ℕ) : Prop where
  keyGen : ∀ H s, (Prod.snd <$> Y.keyGen s).val H = (Prod.snd <$> Y'.keyGen s).val H
  validate : ∀ b, Prod.snd <$> Y.validate b = Prod.snd <$> Y'.validate b
  load : ∀ b, Prod.snd <$> Y.load b = Prod.snd <$> Y'.load b
  blind : ∀ k t xs r, Prod.map Prod.fst id <$> Y.blind k t xs r = Y'.blind k t xs r
  blindEval : ∀ k t r, Prod.snd <$> Y.blindEval k t r = Prod.snd <$> Y'.blindEval k t r
  finalize : ∀ st r, Prod.snd <$> Y.finalize st r = Prod.snd <$> Y'.finalize st r
  evaluate : ∀ H k t x,
    (Prod.snd <$> Y.evaluate k t x).val H = (Prod.snd <$> Y'.evaluate k t x).val H
  verify : ∀ H k t x y,
    (Prod.snd <$> Y.verify k t x y).val H = (Prod.snd <$> Y'.verify k t x y).val H

end Sylvanite.Leak
