import Spec.Shrincs.Reference
/-! The stateless mode as recursions on hash values. `Proof/Shrincs/Fips205.lean` proves them equal to the standard's algorithms. -/
namespace Upgrade.Shrincs.Reference
open ManyKeys
section
variable {n tries : ℕ} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i)

def wotsTwChainIter (x : Word) (start stop : ℕ) (k : KL) (c : Fin 35) : Word :=
  (List.range' start (stop - start)).foldl (fun x link => H (.hash (.wotsTwHash k c (fin _ link)) fun _ => x)) x
def wotsTwPubkeyFromSig (sig : ℕ → Word) (message : Word) (k : KL) : Word :=
  H (.hash (.wotsTwPk k) fun c => wotsTwChainIter H (sig c) (wotsTwIndex message c) 15 k c)
def xmssHash (l : Fin 5) (t : Tree) (z i : ℕ) (x : Fin 2 → Word) : Word :=
  H (.hash (.xmssTree l t (fin _ (z - 1)) (fin _ i)) x)
def xmssPubkeyFromSig (sig : ℕ → Word) (message : Word) (k : KL) : Word :=
  merkleRoot (xmssHash H k.1 k.2.1) 9 0 k.2.2 (wotsTwPubkeyFromSig H sig message k) fun j => sig (35 + j)
def hypertreeRootFromSig : (layers layer tree pair : ℕ) → (ℕ → Word) → Word → Word
  | 0, _, _, _, _, message => message
  | m + 1, l, t, k, sig, message => hypertreeRootFromSig m (l + 1) (t / 512) (t % 512) (fun j => sig (44 + j))
      (xmssPubkeyFromSig H sig message (fin _ l, fin _ t, fin _ k))

def forsHash (t : Tree) (k : Pair) (z i : ℕ) (x : Fin 2 → Word) : Word :=
  H (.hash (.forsTree t k (fin _ (z - 1)) (fin _ i)) x)
def forsPubkeyFromSig (sig : ℕ → Word) (d : Digest) (t : Tree) (k : Pair) : Word :=
  H (.hash (.forsRoots t k) fun j => merkleRoot (forsHash H t k) 13 0 (forsIndex d j)
    (H (.hash (.forsLeaf t k (fin _ (forsIndex d j))) fun _ => sig (14 * j))) fun z => sig (14 * j + 1 + z))

def verifyWords (m : Msg n) (signature : Bytes) (pk : Word × Word) : Bool :=
  let d : Digest := H (.hashL (word signature 0) (str .hashL pk m))
  let forsPk := forsPubkeyFromSig H (fun j => word signature (1 + j)) d (fin _ (digestTree d)) (fin _ (digestPair d))
  signature.length = 5776 ∧
    hypertreeRootFromSig H 5 0 (digestTree d) (digestPair d) (fun j => word signature (141 + j)) forsPk = pk.1

variable (skSeed : Word)

def wotsTwLink (k : KL) (c : Fin 35) (stop : ℕ) : Word := wotsTwChainIter H (H (.prf skSeed (.wotsTwPrf k c))) 0 stop k c
def xmssNode (l : Fin 5) (t : Tree) : (height index : ℕ) → Word
  | 0, i => H (.hash (.wotsTwPk (l, t, fin _ i)) fun c => wotsTwLink H skSeed (l, t, fin _ i) c 15)
  | z + 1, i => xmssHash H l t (z + 1) i ![xmssNode l t z (2 * i), xmssNode l t z (2 * i + 1)]
def xmssSign (message : Word) (k : KL) : List Word :=
  (List.ofFn fun c : Fin 35 => wotsTwLink H skSeed k c (wotsTwIndex message c)) ++
    (List.range 9).map fun z => xmssNode H skSeed k.1 k.2.1 z (k.2.2 / 2 ^ z ^^^ 1)
def hypertreeSign : (layers layer tree pair : ℕ) → Word → List Word
  | 0, _, _, _, _ => []
  | m + 1, l, t, k, message =>
    xmssSign H skSeed message (fin _ l, fin _ t, fin _ k) ++
      hypertreeSign m (l + 1) (t / 512) (t % 512) (xmssNode H skSeed (fin _ l) (fin _ t) 9 0)
def forsSk (t : Tree) (k : Pair) (i : ℕ) : Word := H (.prf skSeed (.forsPrf t k (fin _ i)))
def forsNode (t : Tree) (k : Pair) : (height index : ℕ) → Word
  | 0, i => H (.hash (.forsLeaf t k (fin _ i)) fun _ => forsSk H skSeed t k i)
  | z + 1, i => forsHash H t k (z + 1) i ![forsNode t k z (2 * i), forsNode t k z (2 * i + 1)]
def forsSign (d : Digest) (t : Tree) (k : Pair) : List Word :=
  (List.range 10).flatMap fun j => forsSk H skSeed t k (forsIndex d j) ::
    (List.range 13).map fun z => forsNode H skSeed t k z (forsIndex d j / 2 ^ z ^^^ 1)

end
variable {n : ℕ} (H : ∀ i : (scheme n 1).In, (scheme n 1).Out i) (skSeed skPrf : Word)

def signWords (m : Msg n) (pk : Word × Word) : Bytes :=
  let R : Word := H (.prfL skPrf (str .prfL pk m) (0 : Fin 1))
  let d : Digest := H (.hashL R (str .hashL pk m))
  let fors := forsSign H skSeed d (fin _ (digestTree d)) (fin _ (digestPair d))
  let forsPk := forsPubkeyFromSig H (fors.getD · 0) d (fin _ (digestTree d)) (fin _ (digestPair d))
  bytes (R :: fors ++ hypertreeSign H skSeed 5 0 (digestTree d) (digestPair d) forsPk)

end Upgrade.Shrincs.Reference
