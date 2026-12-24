import Graupel.Flat.Statement.Reductions.Table
/-! # Flat Graupel's reductions: the lock and the unlock key

toLast solves the problem of the last lock secret. toLock runs the attempts over the lock's game of the base form, below
which stand the solvers for the other four secrets. toUnlock solves the problem of the unlock key. Each plays the ideal
signer on fresh blocks, and returns whether the caller forged. -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Proof.Sign (Caps Held Cover placed values short)
variable {Q' β σ : Type} {R : Q' → Type} (C : Caps)

/-- Within the cap on blocks, draws eight identifiers, and makes one block from each of the first nb + 1. -/
def fresh (make : Seed → PMF β) (nb : Fin 8) (n : ℕ) (s : σ) : Prog Q' R (Option ((Fin 8 → Seed) × List β × σ)) :=
  if n + nb < C.blocks then do
    let ids ← sample (unif (Fin 8 → Seed))
    (fun b => some (ids, List.ofFn b, s)) <$> sample (each (nb + 1) fun b => make (ids (b.castLE nb.2)))
  else pure none
/-- A fresh block under the identifier id. -/
def named (id : Seed) : PMF Named := freshClear.map (id, ·)

/-! ## The last lock secret -/
/-- One line of a last stream, for d = gk - gk', two samples' rows S₀ and S₁, and uniform rows U. On the true key B₄ is S₀.
On a false key B₄ is S₀ - S₁, and one C_l with d_l ≠ 0 is solved from Σ d_l C_l = S₁. -/
def plantLine (d : GateKey) (S₀ S₁ : LockRow ZP) (U : Fin 43 → LockRow ZP) : Fin 43 → LockRow ZP :=
  match (List.finRange 42).find? (d · ≠ 0) with
  | none => update U 0 S₀
  | some n => update (update U 0 (S₀ - S₁)) n.succ ((d n)⁻¹ • (S₁ - ∑ m ∈ univ.erase n, d m • U m.succ))
/-- The two samples of each line. -/
abbrev Pairs := Fin 6 → GridSample (2 ^ C.bits) × GridSample (2 ^ C.bits)
/-- The gate keys of the first block under each identifier, and each last stream that was read, with its samples while
they are unused. -/
structure Streamed where
  (keys : Seed → Option (Fin 7 → GateKey)) (read : Seed × Fin 7 × Report → Option (LastStream × Option (Pairs C)))
/-- Programs that ask for samples and keep the oracles Inner as their own. -/
abbrev Solving := Prog (Unit ⊕ Inner) (Two (fun _ => GridSample (2 ^ C.bits)) Inner.Ans)
/-- Reads a last stream. At the first read, if the identifier names a block and the report is well formed, it takes twelve
samples and plants them. Otherwise it draws the stream. -/
def Streamed.look (s : Streamed C) (z : Seed × Fin 7 × Report) : Solving C ((LastStream × Option (Pairs C)) × Streamed C) :=
  (s.read z).elim ((fun y => (y, { s with read := update s.read z (some y) })) <$> do
    let U ← sample (unif LastStream)
    match s.keys z.1 with
    | some gk => if z.2.2.Formed then
        (fun y => (fun l => plantLine (gk z.2.1 - z.2.2.key) (y l).1.1 (y l).2.1 (U l), some y)) <$>
          each 6 fun _ => do pure (← call (Sum.inl ()), ← call (Sum.inl ())) else pure (U, none)
    | none => pure (U, none)) fun y => pure (y, s)
/-- The real steps with no g₄. Where g₄ leads, the first sample of a line (on a rejection) or the second stands for its
term and for the real error, and the samples are then used up. With no sample left the symbols are uniform. -/
def lasting (k : Holder) : Code (Two (fun _ : Unit => GridSample (2 ^ C.bits)) Inner.Ans) Inner.Ans Named (Fin 8)
    (Fin 8 → Seed) Try (Streamed C) :=
  let up (z : Inner) : Solving C z.Ans := call (Sum.inr z)
  let ora : (z : Inner) → Streamed C → Solving C (z.Ans × Streamed C)
    | .inl (.last id p r), s => (fun y => (y.1.1, y.2)) <$> s.look C (id, p, r)
    | z, s => (·, s) <$> up z
  let note (s : Streamed C) (l : List Named) : Streamed C :=
    ⟨l.foldl (fun K b => update K b.1 (some ((K b.1).getD (gateKey b.2.1)))) s.keys, s.read⟩
  let c := real C k up ora fun nb n s => Option.map (fun y => (y.1, y.2.1, note s y.2.1)) <$> fresh C named nb n s
  { c with
    closes x d s := closing C x d (fun h => do
      let B ← each 4 fun j => up (.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩)
      let q := x.ask d.uk; let M := digitsMask B k.g x h; let z := (d.id, d.k, d.report)
      if Shut x d h then do
        let y ← s.look C z
        (·, { y.2 with read := update y.2.read z (some (y.1.1, none)) }) <$> sample (y.1.2.elim (unif _) fun y =>
          each q.n fun π =>
            let y := y (.ofNat 6 (π / 256)); let y := if h.2.1.rejected x.value ≠ 0 then y.1 else y.2
            Lock.noisyMod q.width (M (q.place π) + q.offset π +
              (gridPoint (y.2.1 (.ofNat 256 π)) + (y.2.2 (.ofNat 256 π)).val) / P))
      else (·, s) <$> sample (placed C q M)) (unlockMasks C.bits k.zMatrix d.uk) s }
/-- The solver for g₄ takes at most twelve samples for each oracle call and for each attempt. -/
def toLast : Layer Given InReply Output Unit (fun _ : Unit => GridSample (2 ^ C.bits)) Bool where
  σ := Holder × Tries Named Try × Streamed C
  Z := Inner
  V := Inner.Ans
  ν := Inner.dist
  first _ := (fun k => (k.toGiven, k, .start, ⟨fun _ => none, fun _ => none⟩)) <$> sample holders
  host := hosting C (lasting C) (·.pk)
  last o s := (lasting C s.1).forges s.1.pk o s.2

/-! ## Attempts with written hash values -/
variable (k : Holder) (up : (z : Inner) → Prog Q' R z.Ans)
/-- H with the written values first, and the oracles of Inner in the same way. -/
def read (set : Cover) (y : Bytes) : Prog Q' R Out := (set y).elim (up (.inl (.H y))) pure
def reading : (z : Inner) → Cover → Prog Q' R z.Ans | .inl (.H y), set => read up set y | z, _ => up z
/-- Steps on fresh blocks of the base form, with a state σ beside the written values. The gate key is drawn at fix. At the
opening, choose gives 16 hash values with the pick among them, and the values are written at the ranked points of the
true key. other answers a false key, and closes is given. -/
def late (choose : Try → Cover → Prog Q' R ((Fin 16 → Out) × Option Held))
    (other : Cover → Try → Prog Q' R (Option (Fin P4 × Try)))
    (closes : (x : Close) → Try → σ → Prog Q' R ((x.Symbols × Proof.Sign.Fine) × σ)) :
    Code R Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try (Cover × σ) where
  ora z s := (·, s) <$> reading up z s.1
  hash s := read up s.1
  more := fresh C fun _ => Rejection.idealBlock
  fixes x b _ := sample gateKeys >>= fun gk => fixing k.toGiven x { τ := x.τ, block := b, gk := gk }
  opens d μ W s := let d' := { d with μ := μ, W := W }
    (fun y => (d.gk, { d' with held := y.2 }, s.1.put (points k.toGiven μ W d.gk) y.1, s.2)) <$> choose d' s.1
  tells d r s := telling (other s.1) d r
  closes x d s := (fun y => (y.1, s.1, y.2)) <$> closes x d s.2
  frees := Released
/-- Sixteen fresh values, with the real pick. -/
def drawn (d : Try) (set : Cover) : Prog Q' R ((Fin 16 → Out) × Option Held) :=
  sample values >>= fun o => (o, ·) <$> picked k (read up set) d o

/-! ## The secrets g₃ to g₀ -/
/-- The setting of the lock's games. The pick gives the true v, and it names every range as accepted, since an
attempt that the test rejects at the reported value never asks for this lock. -/
abbrev setting : Lock.Setting where
  Attempt := Name
  Data := Cover × Holder × Try
  Value := Out
  Other := Base
  Ans := Base.Ans
  law := Base.dist
  fresh := unif Out
  hash := short
  select x o := (fun c => (firstGood c).map fun j =>
    ⟨j, (rejectionTest x.2.2.block x.2.2.k (c j) x.2.1.s x.2.1.Γ).1, fun _ => true⟩) <$>
    each 16 fun j => sampleInBall <$> (x.1 (take 48 (o j))).elim (call (Base.H (take 48 (o j)))) pure
  cap := C.tries
  bits := C.bits
/-- The steps over the lock's game, which draws the 16 values and holds the lock secrets. close draws the unlock key. It
asks the game for the symbols of an agreed lock if the key is true and the test accepts at the reported value, and draws them uniformly otherwise. -/
def locking : Code (Two (Lock.Call.Reply (setting C)) Nothing) Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try (Cover × Unit) :=
  let ask (x : Lock.Call (setting C)) : Prog _ (Two (Lock.Call.Reply (setting C)) Nothing) x.Reply := call (Sum.inl x)
  let up (z : Inner) := ask (.oracle z)
  late C k up (fun d set => do
      let o := ((← ask (.challenge d.τ (set, k, d))).getD (0, none)).1; (o, ·) <$> picked k (read up set) d o)
    (fun set => repicked k (read up set)) fun x d s => sample unlockKeys >>= fun uk => closing C x d
      (fun h => (·, s) <$> if Shut x d h then sample (unif _) else (·.getD 0) <$> ask (.lock d.τ (x.ask uk)))
      (unlockMasks C.bits k.zMatrix uk) s
/-- From attempts on fresh blocks to the lock's game. The holder's lock secrets are not read. -/
def toLock : Layer Given InReply Output Unit (Lock.Call.Reply (setting C)) Bool where
  σ := Holder × Tries PlainBlock Try × Cover × Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun k => (k.toGiven, k, .start, fun _ => none, ())) <$> sample holders
  host := hosting C (locking C) (·.pk)
  last o s := (locking C s.1).forges s.1.pk o s.2

/-! ## The unlock key -/
/-- The reply to close with no lock secret. A released attempt draws an unlock key, shows it under the lock's noise, and
masks z with it. Any other attempt is shut. It shows uniform symbols, or 0 if the lock was not agreed, and masks z by shut. -/
def unlocked (M : ZMatrix) (shut : PMF (Masks C.bits)) (x : Close) (d : Try) (s : σ) :
    Prog Q' R ((x.Symbols × Proof.Sign.Fine) × σ) :=
  if Released x d then sample unlockKeys >>= fun uk =>
    closing C x d (fun _ => (·, s) <$> sample (placed C (x.ask uk) 0)) (unlockMasks C.bits M uk) s
  else closing C x d (fun _ => (·, s) <$> sample (unif _)) shut s
/-- The steps in which the state counts shut attempts. Those before number i take uniform masks, number i takes b, and
later ones take masks on keys of their own. -/
def unlocking (i : ℕ) (b : Masks C.bits) : Code R Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try (Cover × ℕ) :=
  late C k up (drawn k up) (fun set => repicked k (read up set)) fun x d n =>
    unlocked C k.zMatrix (if n < i then unif _ else if n = i then pure b else unlockKeys.bind (unlockMasks C.bits k.zMatrix))
      x d (if Released x d then n else n + 1)
/-- The solver for the unlock key asks once for (M, b), takes M as the key's matrix, and draws the number i uniformly
below the cap on attempts. -/
def toUnlock [NeZero C.tries] : Layer Given InReply Output Unit (fun _ : Unit => ZMatrix × Masks C.bits) Bool :=
  let code (k : Holder × Fin C.tries × Masks C.bits) := unlocking C k.1 (fun z => call (Sum.inr z)) k.2.1 k.2.2
  { σ := (Holder × Fin C.tries × Masks C.bits) × Tries PlainBlock Try × Cover × ℕ, Z := Inner, V := Inner.Ans, ν := Inner.dist
    first _ := do
      let y ← call (Sum.inl ()); let k ← sample (holder y.1); let i ← sample (unif (Fin C.tries))
      pure (k.toGiven, (k, i, y.2), .start, fun _ => none, 0)
    host := hosting C code (·.1.pk)
    last o s := (code s.1).forges s.1.1.pk o s.2 }
end Graupel.Flat.Signer
