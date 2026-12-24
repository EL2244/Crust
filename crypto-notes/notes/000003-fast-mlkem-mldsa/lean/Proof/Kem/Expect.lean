import Proof.Kem.Rules
import Proof.Kem.Top
/-! # The results of FIPS 203 as atoms, made before symbolic execution -/
namespace PQ.Kem
open Top Isa.Sym
open Spec.Kem (Params)

abbrev Make (α : Type) := State → α × State

def Make.bind {α β : Type} (m : Make α) (f : α → Make β) : Make β := fun S => f (m S).1 (m S).2
def Make.pure {α : Type} (a : α) : Make α := fun S => (a, S)
def Make.each {α : Type} (f : Nat → Make α) : List Nat → Make (List α)
  | [] => .pure []
  | i :: r => (f i).bind fun a => (each f r).bind fun l => .pure (a :: l)

def slice (x : Str) (o n : Nat) : Str := (x.part o n).norm
def cat (l : List Str) : Str := glue l

def padded (rate suffix : Nat) (m : Str) : Str :=
  let z := rate - 1 - m.len % rate
  if z = 0 then m ++ [.const (suffix ||| 0x80) 1] else m ++ [.const suffix 1] ++ [.const 0 (z - 1)] ++ [.const 0x80 1]

def absorbAll : List Str → Str → Make Str
  | [], a => .pure a
  | b :: r, a => Make.bind (·.absorb a b) (absorbAll r)

/-- The state after absorbing. -/
def absorbed (rate suffix : Nat) (m : Str) : Make Str :=
  let p := padded rate suffix m
  absorbAll ((List.range (p.len / rate)).map fun i => slice p (rate * i) rate) nothing

def hash (rate suffix n : Nat) (m : Str) : Make Str := (absorbed rate suffix m).bind fun s => .pure (slice s 0 n)

def prf (η : Nat) (σ : Str) (b : Nat) : Make Str :=
  (absorbed 136 0x1f (σ ++ [.const b 1])).bind fun s =>
    if η = 2 then .pure (slice s 0 128) else Make.bind (·.absorb s []) fun t => .pure (cat [slice s 0 136, slice t 0 56])

def noiseOf (η : Nat) (σ : Str) (from' n : Nat) : Make (List PT) :=
  .each (fun i => (prf η σ (from' + i)).bind fun x => .pure (.cbd η x)) (List.range n)

def atomOf : Str → Nat
  | [.seg s] => s.a
  | _ => 0

def bytesOfX (x : KX) (n : Nat) : Make Str := fun S => let y := S.intern ⟨.ext (.inr x), none⟩; (atom y.1 n, y.2)

/-- Entry `i * k + j` is that of row i and column j. -/
def matrix (k : Nat) (ρ : Str) : Make (List PT) :=
  .each (fun n => (absorbed 168 0x1f (ρ ++ [.const (n % k) 1, .const (n / k) 1])).bind fun s S =>
    (.entry (atomOf s), S.push ⟨.ext (.inr (.ends (atomOf s))), none⟩)) (List.range (k * k))

def at' (l : List PT) (i : Nat) : PT := l.getD i .zero

variable (P : Params)

/-- ek, dk, the matrix and its seed. -/
def keyPair (seed : Str) : Make (Str × Str × List PT × Str) :=
  (hash 72 6 64 (slice seed 0 32 ++ [.const P.k 1])).bind fun g =>
  (matrix P.k (slice g 0 32)).bind fun A =>
  (noiseOf P.η₁ (slice g 32 32) 0 P.k).bind fun s =>
  (noiseOf P.η₁ (slice g 32 32) P.k P.k).bind fun e =>
  (Make.each (fun i => bytesOfX (.pack12 (.add (.dot P.k (fun j => at' A (i * P.k + j)) fun j => .ntt (at' s j)) (.ntt (at' e i)))) 384)
    (List.range P.k)).bind fun t =>
  (Make.each (fun i => bytesOfX (.pack12 (.ntt (at' s i))) 384) (List.range P.k)).bind fun d =>
  let ek := cat (t ++ [slice g 0 32])
  (hash 136 6 32 ek).bind fun h => .pure (ek, cat (d ++ [ek, h, slice seed 32 32]), A, slice g 0 32)

def encrypt (A : List PT) (ek m r : Str) : Make Str :=
  (noiseOf P.η₁ r 0 P.k).bind fun y =>
  (noiseOf 2 r P.k (P.k + 1)).bind fun e =>
  (Make.each (fun i => bytesOfX (.squeeze P.du (.add (.inv (.dot P.k (fun j => at' A (j * P.k + i)) fun j => .ntt (at' y j))) (at' e i)))
    (32 * P.du)) (List.range P.k)).bind fun u =>
  (bytesOfX (.squeeze P.dv (.add (.add (.inv (.dot P.k (fun j => .decode12 (slice ek (384 * j) 384)) fun j => .ntt (at' y j))) (at' e P.k))
    (.expand 1 m))) (32 * P.dv)).bind fun v => .pure (cat (u ++ [v]))

/-- The key and the ciphertext. -/
def encapsulate (A : List PT) (ek m h : Str) : Make (Str × Str) :=
  (hash 72 6 64 (m ++ h)).bind fun g => (encrypt P A ek m (slice g 32 32)).bind fun c => .pure (slice g 0 32, c)

def decapsulate (kept : Bool) (A : List PT) (dk c h : Str) : Make Str :=
  let u := fun i => PT.ntt (.expand P.du (slice c (32 * P.du * i) (32 * P.du)))
  let s := fun i => PT.decode12 (slice dk (384 * i) 384)
  (bytesOfX (.squeeze 1 (.sub (.expand P.dv (slice c (32 * P.du * P.k) (32 * P.dv)))
    (.inv (if kept then .dot P.k u s else .dot P.k s u)))) 32).bind fun m =>
  (encapsulate P A (slice dk (384 * P.k) (ekSize P)) m h).bind fun x =>
  (hash 136 0x1f 32 (slice dk (768 * P.k + 64) 32 ++ c)).bind fun j => bytesOfX (.select x.1 j c x.2) 32

inductive Want where
  | bytes (x : Str)
  | poly (s : Shape) (t : PT)
  | one
  deriving Inhabited

/-- What is required at the leaves: with code 0 the results, if the condition holds; else that it fails. `shown` may leak,
and the states of the hashes `hashed` (rate, suffix, string). -/
structure Goal where
  names : List Str
  valid : Cond N
  wants : List Want
  shown : List Str
  hashed : List (Nat × Nat × Str)

def Want.ok (S : State) : Want → Str → Bool
  | .bytes x, v => x.solid && v == x
  | .poly s t, v => heldIn S s v = some t
  | .one, v => v.solid && (v == [.const 1 8] || S.value v == some 1)

def allOk (S : State) : List Want → List Str → Bool
  | [], [] => true
  | w :: r, v :: t => w.ok S v && allOk S r t
  | _, _ => false

def Goal.ok (g : Goal) (l : Leaf N) : Bool :=
  if l.code = 0 then g.valid.value l.st.known = some true && allOk l.st g.wants l.vals else g.valid.value l.st.known = some false

def modulus (ek : Str) : Cond N :=
  (List.range P.k).foldl (fun c i => c.both (.sat (.inr (.small (slice ek (384 * i) 384))))) .tt

def publicWants (A : List PT) (ek h : Str) : List Want :=
  .bytes h :: (List.range (P.k * P.k)).map (fun n => .poly (.plain 0 3328) (at' A (n % P.k * P.k + n / P.k))) ++
    (List.range P.k).map fun i => .poly (.plain 0 4095) (.decode12 (slice ek (384 * i) 384))

def privateWants (L : Layout) (A : List PT) (dk h : Str) : List Want :=
  publicWants P A (slice dk (384 * P.k) (ekSize P)) h ++ .bytes (slice dk (768 * P.k + 64) 32) ::
    (List.range P.k).map fun i => .poly (secretShape L) (.decode12 (slice dk (384 * i) 384))

/-- Strings that are given, with what is known of them. -/
def grant : List (Want × Nat) → Make (List Str)
  | [] => .pure []
  | (.bytes x, _) :: r => (grant r).bind fun l => .pure (x :: l)
  | (.poly s t, n) :: r => fun S => ((grant r).bind fun l => .pure (atom S.n n :: l)) (S.push ⟨.ext (.inr (.holds s t n)), none⟩)
  | (.one, n) :: r => (grant r).bind fun l => .pure ([.junk n] :: l)

def start (n : Nat) : State := (List.range n).foldl (fun S _ => S.push ⟨.free, none⟩) ⟨0, .nil, [], []⟩

def seedIn (ek : Str) : Str := slice ek (384 * P.k) 32
def sizes (l : List Span) : List Nat := l.map fun s => s.2 - s.1

def matrixOf (ρ : Str) : List (Nat × Nat × Str) :=
  (List.range P.k).flatMap fun i => (List.range P.k).map fun j => (168, 0x1f, ρ ++ [.const j 1, .const i 1])
def keyOf (s : Str) : List (Nat × Nat × Str) := (136, 6, slice s 0 (ekSize P)) :: matrixOf P (seedIn P s)

def keygenGoal : Goal × State :=
  (keyPair P (atom 0 64)).bind (fun x => .pure ⟨[atom 0 64], .tt, [.bytes x.1, .bytes x.2.1], [x.2.2.2], matrixOf P x.2.2.2⟩) (start 1)

def keygenPreparedGoal (L : Layout) : Goal × State :=
  (keyPair P (atom 0 64)).bind (fun x =>
    .pure ⟨[atom 0 64], .tt, .bytes x.1 :: privateWants P L x.2.2.1 x.2.1 (slice x.2.1 (768 * P.k + 32) 32), [x.2.2.2], matrixOf P x.2.2.2⟩) (start 1)

def encapsGoal : Goal × State :=
  let ek := atom 0 (ekSize P)
  (matrix P.k (seedIn P ek)).bind (fun A => (hash 136 6 32 ek).bind fun h => (encapsulate P A ek (atom 1 32) h).bind fun x =>
    .pure ⟨[ek, atom 1 32], modulus P ek, [.bytes x.2, .bytes x.1, .one], [ek], matrixOf P (seedIn P ek)⟩) (start 2)

def decapsGoal : Goal × State :=
  let dk := atom 1 (dkSize P)
  let ek := slice dk (384 * P.k) (ekSize P)
  let h := slice dk (768 * P.k + 32) 32
  let s := slice dk (384 * P.k) (384 * P.k + 64)
  (matrix P.k (seedIn P ek)).bind (fun A => (hash 136 6 32 ek).bind fun h' => (decapsulate P false A dk (atom 0 (ctSize P)) h).bind fun x =>
    .pure ⟨[atom 0 (ctSize P), dk], .same h' h, [.bytes x, .one], [atom 0 (ctSize P), s], keyOf P s⟩) (start 2)

def prepareEkGoal : Goal × State :=
  let ek := atom 0 (ekSize P)
  (matrix P.k (seedIn P ek)).bind (fun A => (hash 136 6 32 ek).bind fun h =>
    .pure ⟨[ek], modulus P ek, publicWants P A ek h ++ [.one], [ek], matrixOf P (seedIn P ek)⟩) (start 1)

def prepareDkGoal (L : Layout) : Goal × State :=
  let dk := atom 0 (dkSize P)
  let s := slice dk (384 * P.k) (384 * P.k + 64)
  let ek := slice dk (384 * P.k) (ekSize P)
  (matrix P.k (seedIn P ek)).bind (fun A => (hash 136 6 32 ek).bind fun h =>
    .pure ⟨[dk], .same h (slice dk (768 * P.k + 32) 32), privateWants P L A dk h ++ [.one], [s], keyOf P s⟩) (start 1)

/-- Atom 0 is the encoded key from which the key was precomputed. -/
def encapsPreparedGoal : Goal × State :=
  let ek := atom 0 (ekSize P)
  (matrix P.k (seedIn P ek)).bind (fun A => (hash 136 6 32 ek).bind fun h =>
    (grant ((publicWants P A ek h).zip (sizes (publicSpans P)))).bind fun l => (encapsulate P A ek (atom 1 32) h).bind fun x =>
    .pure ⟨l ++ [atom 1 32], .tt, [.bytes x.2, .bytes x.1], [], []⟩) (start 2)

def decapsPreparedGoal (L : Layout) : Goal × State :=
  let dk := atom 1 (dkSize P)
  let ek := slice dk (384 * P.k) (ekSize P)
  (matrix P.k (seedIn P ek)).bind (fun A => (hash 136 6 32 ek).bind fun h =>
    (grant ((privateWants P L A dk h).zip (sizes (privateSpans L P)))).bind fun l =>
    (decapsulate P L.kept A dk (atom 0 (ctSize P)) h).bind fun x => .pure ⟨atom 0 (ctSize P) :: l, .tt, [.bytes x], [atom 0 (ctSize P)], []⟩) (start 2)

end PQ.Kem
