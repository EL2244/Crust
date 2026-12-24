import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Spec.Final.RedOne
import Sylvanite.Spec.Final.RedGuess
import Sylvanite.Spec.Final.RedVia
/-!
From the one-key game with the leakage of the code to the game without it. The forger makes its
own KeyGen attempts, shows those that fail and the rejection pattern of the one that succeeds, and
computes the rest from public values.
-/
namespace Sylvanite.Leak
open Function (partialInv)
open Suite Seeding Words Final Model Scheme Classical
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows)
  {M : Model (TQ C N) (TR C N)} (W : (C.suite N).Codec)

/-- Which coin words the prover of an attempt rejects. -/
def pattern (t : (C.seeding N).KT) : Words := L.coinsPk (t.2 (.inr (.inr (.inr ())))).word

/-- What an attempt that is kept shows, from its key, its proof and its pattern. -/
abbrev Kept (C : Consts P) (N : Proofs P C.hashes) :=
  PubKey C.hashes → N.pk.Proof → Words → (C.suite N).M Words

/-- Attempts on fresh tapes: those that fail are shown whole, the first success gives only its
pattern; if all fail, nothing is added. -/
noncomputable def own (kept : Kept C N) (pk : PubKey C.hashes) (π : N.pk.Proof) :
    (C.suite N).M Shown := do
  let ts ← Comp.coin (Privacy.piPMF fun _ : Fin P.keyTries =>
    PMF.uniformOfFintype (C.seeding N).KT)
  let r ← firstL (fun t => (fun o => o.2.elim (o.1, none) fun _ => ([], some (pattern L t))) <$>
    keyAttempt L t) (List.ofFn ts)
  let some p := r.2 | pure r.1
  (fun l => (r.1.1, r.1.2 ++ l)) <$> kept pk π p

/-- `loadSk`, from the public key. -/
noncomputable def loadShown (pk : PubKey C.hashes) : (C.suite N).M Words :=
  (fun raw => [[1]] ++ seedShown C pk.seed raw ++ bodyShown C pk.mat ++ [[0], [0]]) <$>
    hash (S := C.suite N) (.expA pk.seed)

/-- What `verify` shows, from its verdict. -/
noncomputable def checkShown (kid : Digest) (info input out : Bytes) (b : Bool) :
    (C.suite N).M Shown :=
  match partialInv W.tag info, partialInv W.input input, partialInv encD out with
  | some t, some _, some _ => (fun raw =>
      (0, tagShown raw ++ if (C.hashes.toH raw).isSome then bit (¬ b) else [])) <$>
      hash (S := C.suite N) (.ht kid t)
  | _, _, _ => pure (0, [])

/-- A program of the typed suite, run by the adversary. -/
noncomputable abbrev up {G α : Type} {RG : G → Type} (c : (C.suite N).M α) : M.Adv G RG α :=
  alone (hon (liftR ((C.seeding N).lift c)))

/-- Passes the calls on and adds their leakage; KeyGen showed `g` and loading shows `ld`. -/
noncomputable def calls (g : Shown) (ld : Words) (kid : Digest) : ∀ q : One, Unit →
    M.Adv One (fun q => q.srv.Ans ℕ) (q.srv.Ans Shown × Unit)
  | .eval t r, u => (fun o => (([(0, [])], o.2), u)) <$>
      call (RG := fun q : One => q.srv.Ans ℕ) (.eval t r)
  | .check t x y, u => do
    let o ← call (RG := fun q : One => q.srv.Ans ℕ) (.check t x y)
    (fun l => (([l], o.2), u)) <$> up (checkShown W kid t x y o.2)
  | .upkeep, u => (fun o => (([(g.1, ld ++ g.2 ++ loadEk P)], o.2), u)) <$>
      call (RG := fun q : One => q.srv.Ans ℕ) .upkeep

/-- Runs `A` with the leakage of KeyGen taken from `gen`. -/
noncomputable def told (gen : PubKey C.hashes → N.pk.Proof → (C.suite N).M Shown)
    (A : OneAdv M Shown) : OneAdv M ℕ := fun k =>
  match k.2.bind fun k => partialInv W.pk k.1, k.2.bind fun k => partialInv (kref C) k.2 with
  | some (pk, π), some kid => do
    let g ← up (gen pk π)
    let ld ← up (loadShown pk)
    Prod.fst <$> wrap (calls W g ld kid) (A ([(g.1, g.2 ++ ld)], k.2)) ()
  | _, _ => pure ([], [])

/-- The forger against the parties without leakage. -/
noncomputable def redKey (kept : Kept C N) (A : OneAdv M Shown) : OneAdv M ℕ :=
  told W (own L kept) A

/-- From a forger against `u` keys on strings to one against a single key. -/
noncomputable def guessOne (Good : P.PkWit → Prop)
    (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M : Model Bytes (Bridge.RB Bytes Block)}
    (u : ℕ) (A : M.Adv Srv (Srv.Ans Shown) Forgery) : Scheme.OneAdv (M.via β.lower) Shown :=
  (typed W (parties L W) Good).fresh.guess (u - 1 + 1)
    (Model.upA β.lower (fun b => Comp.ask (R := TR C N) (.inl b)) A)

end Sylvanite.Leak
