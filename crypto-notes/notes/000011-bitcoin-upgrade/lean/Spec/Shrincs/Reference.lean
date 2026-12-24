import Spec.Shrincs
import Standards.Fips205
/-!
The deterministic signer and the verifier of SHRINCS on bytes, with the table `H` of the oracles in place of SHA-256.
The stateless mode calls the algorithms of FIPS 205; the stateful mode follows `shrincs.py` function by function.
A run of hash values inside a signature is read as `ℕ → Word`.
-/
namespace Upgrade.Shrincs.Reference
open ManyKeys
variable {n tries : ℕ} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i)

def fromBytes (data : Bytes) : ℕ := data.foldl (fun x (b : Fin 256) => 256 * x + b.val) 0
def word (data : Bytes) (i : ℕ) : Word := fin _ (fromBytes ((data.drop (16 * i)).take 16))
def bytes (l : List Word) : Bytes := l.flatMap fun x : Word => toBytes x 16

def str (u : Use) (pk : Word × Word) (m : Msg n) : Str n := ⟨bound u pk m, length_bound u pk m⟩

/-- Climbs `levels` levels from a node at this height and index. -/
def merkleRoot (hash : ℕ → ℕ → (Fin 2 → Word) → Word) : (levels height index : ℕ) → Word → (ℕ → Word) → Word
  | 0, _, _, node, _ => node
  | l + 1, z, i, node, path =>
    merkleRoot hash l (z + 1) (i / 2) (hash (z + 1) (i / 2) (if i % 2 = 1 then ![path 0, node] else ![node, path 0]))
      fun j => path (j + 1)

/-! ### The stateless mode: SLH-DSA with a parameter set of its own -/

section
open Standards Fips205

@[reducible] def parameters : Parameters := {n := 16, h := 45, d := 5, a := 13, k := 10, lg_w := 4}

/-- Bytes and hash values as the standard's definitions take and give them. -/
def toStd (x : Bytes) : List Byte := x.map .ofFin
def ofStd (x : List Byte) : Bytes := x.map (·.toFin)
def string (x : Word) : 𝔹 16 := toByte x 16
def words {ℓ : ℕ} (X : 𝔹 ℓ) : ℕ → Word := word (ofStd X)

/-- The fields of an address: layer, tree, type and three words. -/
def fields (A : Address) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (toInt A[0 ∶ 4], toInt A[4 ∶ 16], toInt A[16 ∶ 20], toInt A[20 ∶ 24], toInt A[24 ∶ 28], toInt A[28 ∶ 32])

def tweaked (t : Tw) {ℓ : ℕ} (M : 𝔹 ℓ) : 𝔹 16 := string (H (.hash t (words M ·)))

/-- The six functions, read from the table. It is the table under the key's public seed, so that argument is unused. -/
@[reducible] def functions : ParameterSet where
  toParameters := parameters
  fits ℓ := ℓ ≤ n + 273
  PRF_msg SK_prf _ M h := if pos : 0 < tries then
    string (H (.prfL (words SK_prf 0) ⟨ofStd M, by simp [ofStd] at *; omega⟩ ⟨0, pos⟩)) else 0
  H_msg R _ PK_root M h :=
    let digest : Digest := H (.hashL (words R 0) ⟨ofStd (PK_root ++ M), by simp [ofStd, Parameters.n] at *; omega⟩)
    first _ (toByte digest 32).toList (by simp; decide)
  PRF _ SK_seed A := let (l, t, Y, x, y, z) := fields A
    string (H (.prf (words SK_seed 0)
      (if Y = WOTS_PRF then .wotsTwPrf (fin _ l, fin _ t, fin _ x) (fin _ y) else .forsPrf (fin _ t) (fin _ x) (fin _ z))))
  T _ _ A M _ := let (l, t, Y, x, _, _) := fields A
    tweaked H (if Y = WOTS_PK then .wotsTwPk (fin _ l, fin _ t, fin _ x) else .forsRoots (fin _ t) (fin _ x)) M
  H _ A M := let (l, t, Y, x, y, z) := fields A
    tweaked H (if Y = TREE then .xmssTree (fin _ l) (fin _ t) (fin _ (y - 1)) (fin _ z)
      else .forsTree (fin _ t) (fin _ x) (fin _ (y - 1)) (fin _ z)) M
  F _ A M := let (l, t, Y, x, y, z) := fields A
    tweaked H (if Y = WOTS_HASH then .wotsTwHash (fin _ l, fin _ t, fin _ x) (fin _ y) (fin _ z)
      else .forsLeaf (fin _ t) (fin _ x) (fin _ z)) M

/-- The signed message is the stateful root followed by the message. -/
def signed (m : Msg n) (root : Word) : List Byte := toStd (toBytes root 16 ++ m.1.2)
theorem fits_signed (m : Msg n) (root) : (functions H).fits (2 + (toStd m.1.1).length + (signed m root).length) := by
  have := m.2; simp [signed, toStd, fits]; omega

def slhDsaVerify (m : Msg n) (signature : Bytes) (pk : Word × Word) : Bool :=
  letI := functions H
  slh_verify (signed m pk.2) (toStd signature) (toStd m.1.1) ⟨0, string pk.1⟩ (fits_signed H m _)
def slhDsaKey (skSeed skPrf : Word) : PrivateKey (P := functions H) :=
  letI := functions H; (slh_keygen_internal (string skSeed) (string skPrf) 0).1
def slhDsaSign (skSeed skPrf : Word) (m : Msg n) (root : Word) : Bytes :=
  letI := functions H
  (slh_sign (signed m root) (toStd m.1.1) (slhDsaKey H skSeed skPrf) .deterministic
    (fits_signed H m _)).elim [] (ofStd ·)

end

/-! ### The stateful mode -/

def wotsCChainIter (x : Word) (start stop : ℕ) (p : KF) (c : Fin 32) : Word :=
  (List.range' start (stop - start)).foldl (fun x link => H (.hash (.wotsCHash p c (fin _ link)) fun _ => x)) x
def hGrind (p : KF) (d : Digest) (counter : ℕ) : Word := H (.ctr (.inr p) (.inr d) (fin (2 ^ 16) counter))
def wotsCPubkeyFromSig (counter : ℕ) (sig : ℕ → Word) (d : Digest) (p : KF) : Option Word :=
  let y := hGrind H p d counter
  if digitSum y = 240 then some (H (.hash (.wotsCPk p) fun c => wotsCChainIter H (sig c) (base2b y 128 4 c) 15 p c))
  else none
def fxmssHash (z i : ℕ) (x : Fin 2 → Word) : Word := H (.hash (.fxmssTree (fin _ (z - 1)) (fin _ i)) x)
def fxmssPubkeyFromSig (counter : ℕ) (sig : ℕ → Word) (d : Digest) (p : KF) : Option Word :=
  (wotsCPubkeyFromSig H counter sig d p).map fun leaf =>
    merkleRoot (fxmssHash H) (255 - p.1.1) p.1.1 p.1.2 leaf fun j => sig (32 + j)

def leafIndexSize (depth : ℕ) : ℕ := (min depth 64 + 7) / 8

def shrincsVerify (m : Msg n) (signature : Bytes) (pk : Word × Word) : Bool :=
  match signature with
  | [] => false
  | height :: rest =>
    if h : height.val < 255 then
      let depth := 255 - height.val
      let start := 16 + leafIndexSize depth
      let index := fromBytes ((rest.take start).drop 16)
      if hi : index < 2 ^ 64 ∧ index < 2 ^ depth then
        let p : KF := ⟨(⟨height, h⟩, ⟨index, hi.1⟩), hi.2⟩
        let d := H (.hashF (word rest 0) p (str .hashF pk m))
        rest.length = start + 2 + 512 + 16 * depth ∧
          fxmssPubkeyFromSig H (fromBytes ((rest.drop start).take 2)) (word (rest.drop (start + 2))) d p = some pk.2
      else false
    else slhDsaVerify H m rest pk

/-! ### Key generation and signing -/

variable (skSeed skPrf : Word) (tree : Fin 256 → Fin (2 ^ 64) → Place)

def wotsCLink (p : KF) (c : Fin 32) (stop : ℕ) : Word := wotsCChainIter H (H (.prf skSeed (.wotsCPrf p c))) 0 stop p c
def fxmssLeaf (z i : ℕ) : Word :=
  if h : z < 255 ∧ i < 2 ^ 64 ∧ i < 2 ^ (255 - z) then
    let p : KF := ⟨(⟨z, h.1⟩, ⟨i, h.2.1⟩), h.2.2⟩
    H (.hash (.wotsCPk p) fun c => wotsCLink H skSeed p c 15)
  else 0
/-- Indices are those of an address, of 64 bits. -/
def fxmssNode : (height index : ℕ) → Word
  | 0, i => match tree 0 (fin _ i) with
    | .leaf => fxmssLeaf H skSeed 0 i
    | .node => 0
    | .const v => v
  | z + 1, i => match tree (fin _ (z + 1)) (fin _ i) with
    | .leaf => fxmssLeaf H skSeed (z + 1) i
    | .node => fxmssHash H (z + 1) i ![fxmssNode z (2 * i % 2 ^ 64), fxmssNode z ((2 * i + 1) % 2 ^ 64)]
    | .const v => v

def shrincsKeygen : Word × Word :=
  letI := functions H; (words (slhDsaKey H skSeed skPrf).PK.root 0, fxmssNode H skSeed tree 255 0)

end Upgrade.Shrincs.Reference
namespace Upgrade.Shrincs.Reference
open ManyKeys
variable {n : ℕ} (H : ∀ i : (scheme n 1).In, (scheme n 1).Out i) (skSeed skPrf : Word) (tree : Fin 256 → Fin (2 ^ 64) → Place)

def signStateless (m : Msg n) : Bytes :=
  255 :: slhDsaSign H skSeed skPrf m (shrincsKeygen H skSeed skPrf tree).2

/-- None if no counter gives the right digit sum. -/
def signStateful (p : KF) (m : Msg n) : Option Bytes :=
  let pk := shrincsKeygen H skSeed skPrf tree
  let R : Word := H (.prfF skPrf p (str .prfF pk m))
  let d : Digest := H (.hashF R p (str .hashF pk m))
  ((List.range (2 ^ 16)).find? fun c => digitSum (hGrind H p d c) = 240).map fun counter =>
    p.1.1.castSucc :: toBytes R 16 ++ toBytes p.1.2 (leafIndexSize (255 - p.1.1)) ++ toBytes counter 2 ++
      bytes ((List.ofFn fun c : Fin 32 => wotsCLink H skSeed p c (base2b (hGrind H p d counter) 128 4 c)) ++
        (List.range (255 - p.1.1)).map fun z => fxmssNode H skSeed tree (p.1.1 + z) (p.1.2 / 2 ^ z ^^^ 1))

/-- The wire format of a signature. -/
def encode {tries : ℕ} : (scheme n tries).Sig → Bytes
  | .stateless r opened layers => 255 :: bytes (r :: opened ++ layers.flatMap (·.2))
  | .stateful p r l => p.1.1.castSucc :: toBytes r 16 ++ toBytes p.1.2 (leafIndexSize (255 - p.1.1)) ++
      toBytes (l.1.elim 0 (·.val)) 2 ++ bytes l.2

end Upgrade.Shrincs.Reference
