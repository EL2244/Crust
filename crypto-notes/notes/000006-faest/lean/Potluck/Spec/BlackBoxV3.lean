import Potluck.Spec.BlackBox
/-!
# From attacks on FAEST′ to attacks on randomised FAEST v3 (`thm:tov3` of the paper, for one key)

Names without a prime (`sign`, `verifyBits`, `wireOracles`) are those of v3. The reductions run the adversary once,
and do not depend on the fixed hash function. Lists stand for dictionaries, and `rank` for a dictionary with one counter
per stem. Running time is not formalised, so efficiency has to be read from the code. The propositions are proved in
`Potluck/BlackBox/V3Main.lean`, `V3Checks.lean` and `V3Count.lean`.

**Scope.** The bound is useful only if stems have enough entropy (`StemBound`), which is a hypothesis here; `prop:stem` of
the paper bounds it when `H₂¹` and `H₂²` are random oracles. There is one key,
the cipher is AES, and the tables satisfy `TablesOK`. The reductions always ask for a signature, so a key-only attack is
not shown to stay key-only. Six hashes are fixed functions on both sides, so the bound does not chain with v3's
`SufCma`, in which they are random.
-/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
variable (C : Ctx) {α : Type} {N : Nat}

/-! ## The games -/

/-- As `mixed`, but `H_lbl` is random too. -/
def mixed5 {m : Nat} (H : Query → BitVec m) (p : Prog (RO m) α) : Prog (RO m) α :=
  p.lift (S := RO m) fun q => if isRandom q.tag || q.tag = .Hlbl then ask (S := RO m) q else .pure (H q)

def prob5 {m : Nat} (H : Query → BitVec m) (p : Prog (RO m) Bool) : Rat := probROM (mixed5 H p)

def renamed {m : Nat} (f : Query → Query) (p : Prog (RO m) α) : Prog (RO m) α :=
  p.lift (S := RO m) fun q => ask (S := RO m) (f q)

/-- FAEST[32 + e] is v3 with `e` more counter bits `hi`, which follow the counter in the last hash. -/
def widen {e : Nat} (hi : BitVec e) (q : Query) : Query := if q.tag = .H23 then ⟨.H23, q.inp ++ toBits hi⟩ else q

/-- The randomised signer of v3. It counts from zero, so its signatures have `hi = 0`. -/
def wideOracles (e : Nat) (k : C.Key) (pk : PK C.P) :
    (q : Ctx.WQ) → List (Bits × Option Bits) → Prog C.O (C.WSig.R q × List (Bits × Option Bits))
  | .ro q, s => C.wireOracles false k pk (.ro q) s
  | .sign msg, s => renamed (widen 0#e) (C.wireOracles false k pk (.sign msg) s)

/-- SUF-CMA of FAEST[32 + e]. The forger outputs a message, a signature and `hi`. -/
def wideSufGame (e : Nat) (B : PK C.P → Prog C.WSig (Bits × Bits × BitVec e)) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let ((msg, σ, hi), signed) ← (B pk).simulate (wideOracles C e k pk) []
  let ok ← renamed (widen hi) (C.verifyBits pk msg σ)
  pure (ok && !(hi == 0#e && signed.contains (msg, some σ)))

/-- Key recovery against FAEST[32 + e]. -/
def wideKeyGame (e : Nat) (B : PK C.P → Prog C.WSig C.Key) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let r ← (B pk).simulate (wideOracles C e k pk) []
  pure (C.validKey pk r.1)

/-- Key recovery against FAEST′. -/
def keyGame (A : PK C.P → Prog C.PreSig C.Key) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let r ← (A pk).simulate (C.preOracles k pk) {}
  pure (C.validKey pk r.1)

/-- The same adversary, with its key in the place of a forged message. -/
def asForger (A : PK C.P → Prog C.PreSig C.Key) : C.PreForger := fun pk => do pure (toBits (← A pk), [])

/-! ## The reductions

They answer each hash query at a point of their own oracle. Points that v3 never reads serve as private coins. -/

/-- The label of FAEST′ is the v3 digest of the empty message. -/
def swapLabel (pk : PK C.P) (q : Query) : Query :=
  let x : Query := ⟨.Hlbl, toBits C.vid ++ toBits pk.x ++ toBits pk.y⟩
  let y : Query := ⟨.H20, C.z0 pk []⟩
  if q = x then y else if q = y then x else q

/-- The stem `ch₂ ‖ a` of an input to `H₂³`. -/
def stemOf (q : Query) : Bits := q.inp.take (10 * C.P.lam + 64)

def hasStem (st : Bits) (q : Query) : Bool := q.tag = .H23 ∧ stemOf C q = st

/-- The queries with a given stem, oldest first. -/
def tried (st : Bits) : List (Event C N) → List Query
  | [] => []
  | .ro q _ :: log => if hasStem C st q then tried st log ++ [q] else tried st log
  | .fin _ _ :: log => tried st log

/-- The position of `q` among the queries with its stem; the next free one if `q` is new. -/
def rank (log : List (Event C N)) (q : Query) : Nat := (tried C (stemOf C q) log).idxOf q

/-- The v3 counter, if any, that stands for the query `q` to `H₂³`. The points of an issued signature keep their
counter. Other points get one from the upper half if their rank lies in interval number `w`. -/
def counter (e w : Nat) (T : Fin N → Parsed C) (log : List (Event C N)) (q : Query) : Option Nat :=
  if (source C T q log).isSome ∧ (fieldCtr C q).toNat < 2 ^ 31 then some (fieldCtr C q).toNat
  else if rank C log q / 2 ^ (31 + e) = w then some (2 ^ (31 + e) + rank C log q % 2 ^ (31 + e)) else none

def widePoint (e : Nat) (st : Bits) (c : Nat) : Query :=
  ⟨.H23, st ++ toBits (BitVec.ofNat 32 c) ++ toBits (BitVec.ofNat e (c / 2 ^ 32))⟩

/-- Longer than any input that v3 gives to `H₃` or `H₂³`. -/
def away (e : Nat) (q : Query) : Query := ⟨q.tag, List.replicate (C.P.nx + 10 * C.P.lam + 97 + e) false ++ q.inp⟩

def route (e w : Nat) (T : Fin N → Parsed C) (log : List (Event C N)) (q : Query) : Query :=
  if q.tag = .H23 then (counter C e w T log q).elim (away C e q) (widePoint e (stemOf C q))
  else if q.tag = .H3 then away C e q else q

def askSign : Prog C.WSig (Option Bits) := ask (S := C.WSig) (.sign [])
def viaOwn (p : Prog C.O α) : Prog C.WSig α := p.lift (S := C.O) fun q => ask (S := C.WSig) (.ro q)

/-- Get `need` more distinct signatures on the empty message, with at most `fuel` queries. -/
def collect : (fuel need : Nat) → List (Option Bits) → Prog C.WSig (List (Option Bits))
  | fuel + 1, need + 1, l => (askSign C).bind fun σ =>
    if σ ∈ l then collect fuel (need + 1) l else collect fuel need (l ++ [σ])
  | _, _, l => .pure l

/-- Run the adversary on the collected signatures. Return also its signature without `μ`, and the v3 counter for it. -/
def attack (e w N : Nat) [NeZero N] (A : C.PreForger) (pk : PK C.P) (sigs : List (Option Bits)) :
    Prog C.O (Single.Outcome C × Signature C.P × Nat) := do
  let σ (j : Fin N) := Signature.read C.P ((sigs.getD j none).getD [])
  let ps ← each N fun j => rebuild C pk (σ j)
  let T (j : Fin N) : Parsed C := ⟨ps[j].1, ps[j].2, 0⟩
  let r ← (Single.play C (Fin N) true A pk).simulate
    (pool C (ps[·].1) (fun log q => ask (S := C.O) (route C e w T log q))
      fun j mu => .pure (ps[j].2, some (mask C mu (σ j)))) (0, [])
  let f ← parse C pk r.1.msg r.1.σ
  pure (r.1, mask C f.mu r.1.σ, (counter C e w T r.2.2 (point C f.pub.ch2 f.a f.mu r.1.σ.ctr)).getD 0)

def reduce (e w N : Nat) [NeZero N] (A : C.PreForger) (pk : PK C.P)
    (last : Single.Outcome C × Signature C.P × Nat → Prog C.O α) : Prog C.WSig α :=
  (collect C (2 * N) N []).bind fun sigs => viaOwn C ((renamed (swapLabel C pk) (attack C e w N A pk sigs)).bind last)

/-- If a query to `H₃` held a valid key, sign a new message. Otherwise give the forgery its v3 counter. -/
def forge (e : Nat) (pk : PK C.P) (r : Single.Outcome C × Signature C.P × Nat) : Prog C.O (Bits × Bits × BitVec e) :=
  match r.1.guesses.find? (C.validKey pk) with
  | some k => (renamed (widen 0#e) (C.sign k pk (toBits 0#8) 0)).bind fun σ => .pure (toBits 0#8, (orZero C σ).toBits, 0#e)
  | none => .pure ([], { r.2.1 with ctr := .ofNat 32 r.2.2 }.toBits, .ofNat e (r.2.2 / 2 ^ 32))

/-- It picks one of `M` intervals. -/
def wideForger (e M N : Nat) [NeZero N] (A : C.PreForger) (pk : PK C.P) : Prog C.WSig (Bits × Bits × BitVec e) :=
  .unif (M - 1) fun w => reduce C e w N A pk (forge C e pk)

def keyFinder (e N : Nat) [NeZero N] (A : PK C.P → Prog C.PreSig C.Key) (pk : PK C.P) : Prog C.WSig C.Key :=
  reduce C e 0 N (asForger C A) pk fun r => .pure (((ofBits _ r.1.msg :: r.1.guesses).find? (C.validKey pk)).getD 0)

/-! ## The theorem -/

def withLabel (H : Query → C.Ans) (lbl : C.Mu) (q : Query) : C.Ans := if q.tag = .Hlbl then lbl.setWidth _ else H q

def stem (p : C.Presig) : Bits := toBits p.pub.ch2 ++ bitsK p.a.toList

/-- For each key and label, no stem has probability above `g k pk lbl`. -/
def StemBound (H : Query → C.Ans) (g : C.Key → PK C.P → C.Mu → Rat) : Prop :=
  ∀ k pk lbl st, probWith (withLabel C H lbl) (do pure (stem C (← C.freshPresig k pk) == st)) ≤ g k pk lbl

/-- The paper's `ε₀`, with the mean of `g` for `2^(-h)`, and with a separate bound for each hash in the place of one total. -/
def eps0 (g : C.Key → PK C.P → C.Mu → Rat) (q : Tag → Nat) (N : Nat) : Rat :=
  (N * (q .H23 + N) : Nat) * (C.keyGen (S := Sig.empty)).expect (fun kp => (bits _).expect (g kp.1 kp.2)) + epsMove C q N

def asksStem (st : Bits) : C.PreQ → Bool | .ro q => hasStem C st q | _ => false

/-- Quantify over the twelve sets, the fixed hashes, the counter width `32 + e`, and `1 ≤ N ≤ 2^63` signing queries. -/
def ForAllWidths (P : (C : Ctx) → (Query → C.Ans) → (C.Key → PK C.P → C.Mu → Rat) → (e N : Nat) → [NeZero N] → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool), (faest s T skWithX).TablesOK →
    ∀ H g, StemBound (faest s T skWithX) H g → ∀ (e N : Nat) [NeZero N], N ≤ 2 ^ 63 → P (faest s T skWithX) H g e N

/-- Part (a). The adversary chooses `ρ`, and gets no presignatures. -/
def KeyRecoveryTransfers : Prop := ForAllWidths fun C H g e N _ => ∀ A q, C.PreBounded (asForger C A) q N 0 →
  prob5 H (keyGame C A) ≤ prob5 H (wideKeyGame C e (keyFinder C e N A)) + eps0 C g q N

/-- Part (b), for at most `m` queries with any one stem. (The bound on `M` is harmless: if the least possible `M` is
larger, then `eps0` exceeds 1.) -/
def ForgeryTransfers : Prop := ForAllWidths fun C H g e N _ => ∀ A q, C.PreBounded A q N 0 →
  ∀ m M : Nat, (∀ pk st, (A pk).AtMost (asksStem C st) m) → m < M * 2 ^ (31 + e) → M ≤ 2 ^ C.P.lam →
    prob5 H (C.preGame true A) ≤ M * prob5 H (wideSufGame C e (wideForger C e M N A)) + eps0 C g q N

/-- FAEST[32] is the specified scheme, and `wideSufGame` is then the game of `advSUFWire`. -/
def WidthZeroIsV3 : Prop := ∀ C : Ctx, wideOracles C 0 = C.wireOracles false ∧
  (∀ (hi : BitVec 0) pk msg σ, renamed (widen hi) (C.verifyBits pk msg σ) = C.verifyBits pk msg σ) ∧
  ∀ B, probROM (wideSufGame C 0 B) = C.advSUFWire false fun pk => (B pk).bind fun r => .pure (r.1, r.2.1)

/-- For adversaries that make no query, both key games are the game of one-wayness. -/
def KeyGamesAreOneWayness : Prop := ∀ (C : Ctx) (e : Nat) (I : PK C.P → Prog Sig.empty C.Key),
  probROM (wideKeyGame C e fun pk => (I pk).noOracle) = C.advOW I ∧ probROM (keyGame C fun pk => (I pk).noOracle) = C.advOW I

/-- Some hash function meets `StemBound` with `g = 2^-128`. -/
def StemBoundCanHold : Prop := ∀ C : Ctx, 128 ≤ C.P.lam → ∃ H, StemBound C H fun _ _ _ => 1 / 2 ^ 128

def signsOther : Ctx.WQ → Bool | .sign msg => msg != [] | _ => false

/-- At most `2N` signing queries, all on the empty message, and the queries to the random oracles. `H₂⁰` and `H_lbl` are
counted together, and `2^32` is the worst case of the one signature made with a key that was found. -/
def Cheap (q : Tag → Nat) (N : Nat) (B : Prog C.WSig α) : Prop :=
  B.AtMost Ctx.WQ.isSign (2 * N) ∧ B.AtMost signsOther 0 ∧
  B.AtMost (fun x : Ctx.WQ => x.isRO .H20 || x.isRO .Hlbl) (q .H20 + q .Hlbl + 2 * N + 6) ∧
  B.AtMost (Ctx.WQ.isRO .H23) (q .H23 + 1 + 2 ^ 32) ∧ B.AtMost (Ctx.WQ.isRO .H3) (q .H3 + 1) ∧
  B.AtMost (Ctx.WQ.isRO .H7) (q .H7 + 1)

def Resources : Prop := ∀ (C : Ctx) (e M N : Nat) [NeZero N] q pk,
  (∀ A, C.PreBounded A q N 0 → Cheap C q N (wideForger C e M N A pk)) ∧
  (∀ A, C.PreBounded (asForger C A) q N 0 → Cheap C q N (keyFinder C e N A pk))

end Faest.BlackBox.V3
