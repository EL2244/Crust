import Graupel.Statement.Reductions.SignSolvers
/-! # Graupel's reductions: attempts on fresh blocks

The file gives the code of an attempt on fresh blocks, where the 16 candidate hash values are drawn first and then
written into H at the inputs that μ and w give. It has two uses. `locking` runs the real steps over the lock's game at
`setup`. `simulated` holds no key, and the key-only forger runs it. In the code `set` holds the values written into H,
`o` the 16 candidates, `T` is t, and `Z` is the simulated response. -/
open Common Graupel.Lock Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Layer Nothing)
open Common.Hop (lower)
variable {Q β σ : Type} {R : Q → Type} (C : Caps) (E : Engine) (up : (z : Inner) → Prog Q R z.Ans)

/-- Values written into H. -/
abbrev Cover := Bytes → Option Out
/-- Writes 16 values at 16 inputs. A later value replaces an earlier one at the same input. -/
def Cover.put (set : Cover) (y : Fin 16 → Bytes) (o : Fin 16 → Out) : Cover :=
  (List.finRange 16).foldl (fun T j => update T (y j) (some (o j))) set
/-- H with the written values first. -/
def read (set : Cover) (y : Bytes) : Prog Q R Out := (set y).elim (up (.inl (.h y))) pure
/-- The oracles of `Inner`, with the written values of H first. -/
def reading (set : Cover) : (z : Inner) → Prog Q R z.Ans | .inl (.h y) => read up set y | z => up z
/-- Within the cap on blocks, draws `nb + 1` fresh blocks. -/
def fresh (nb : Fin 8) (n : ℕ) (s : σ) : Prog Q R (Option (Unit × List E.Block × σ)) :=
  if n + nb < C.blocks then (fun b => some ((), List.ofFn b, s)) <$> sample (each (nb + 1) fun _ => E.dist) else pure none
/-- Sixteen uniform hash values. -/
def values : PMF (Fin 16 → Out) := each 16 fun _ => unif Out
/-- The rest of a real opening, once the 16 values `o` and the pick `a` are fixed. It draws the noisy nonce y, shows w = A
y₁ + y₂, keeps z after a pick, and writes the values at the inputs that μ and w give. -/
def written (k : Holder) (x : Open) (mu : Bytes) (b : E.Block) (set : Cover) (o : Fin 16 → Out) (a : Option Picked) :
    Prog Q R (Vec 6 Fq × Option Held × Cover) := do
  let y ← sample (dither E x b); let w := Common.image k.pk.A y
  (w, ·, set.put (x.cells k.pk.A mu w) o) <$> keep (read up set) k.s y o a

/-- The setting of the lock's games for these attempts. The data of an attempt are the written values, the block, the
position, s and Γ. A fresh value is a uniform hash value, its first 48 bytes are the commitment hash, and `arm`
selects the challenge by at most 16 calls of H. -/
abbrev setup : Setting where
  Attempt := Name
  Data := Cover × E.Block × Fin 7 × Pair × Gamma
  Value := Out
  Other := Base
  Ans := Base.Ans
  law := Base.dist
  fresh := unif Out
  hash := short
  select d := arm E (fun y => (d.1 y).elim (call (Base.h y)) pure) d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  cap := C.tries
  bits := C.bits
/-- The replies of the lock's games at `setup`, with no private oracle. -/
abbrev LockReply := Two (Lock.Call.Reply (setup C E)) Nothing
/-- The real steps on fresh blocks over the lock's game, which answers all oracle calls but those at written values. An
opening with a message asks the game for the 16 values and the pick, and goes on by `written`. A call `lock` draws the
unlock string, asks the game for the symbols and adds the masked z. The holder's lock secrets are not read. A refusal
by the game would be read as zeros and no pick. It does not occur under `Code.serve`, which makes each of the two
calls once for an attempt, in this order and within the game's cap. -/
def locking (k : Holder) : Code (LockReply C E) Inner.Ans E.Block (Fin 8) Unit Cover :=
  let up (z : Inner) : Prog _ (LockReply C E) z.Ans := call (Sum.inl (Call.oracle (S := setup C E) z))
  { ora := reading up, hash := read up, more := fresh C E, split x b := Common.image k.pk.A <$> sample (dither E x b)
    opens x mu b set := .ask (.inl (.challenge x.τ (set, b, x.k, k.s, k.γ))) fun r =>
      written E up k x mu b set (r.getD (0, none)).1 (r.getD (0, none)).2
    closes x h := .draw (unif Key) fun sd => .ask (.inl (.lock x.τ (x.ask sd))) fun y =>
      (y.getD 0, ·) <$> covered up x h.2.2 sd }

/-- The lock opens: the reported value v' is v, and the accept bit at its range is true. -/
def Released (x : Close) (h : Held) : Prop := h.2.1.delta x.l' = 0 ∧ h.2.1.rejected x.l' = 0
/-- The reply to `lock` with no lock secrets. It draws the unlock string. If the lock opens, the symbols carry no mask,
and otherwise they are uniform. The masked z is that of `covered`, for the z that the attempt kept, but it is uniform
if `hidden` is set and the lock does not open. -/
def unlocked (hidden : Bool) (x : Close) (h : Held) : Prog Q R x.Value := do
  let sd ← sample (unif Key); let y ← sample (if Released x h then placed C (x.ask sd) 0 else unif _)
  (y, ·) <$> if hidden ∧ ¬ Released x h then sample (unif Fine) else covered up x h.2.2 sd
/-- The w that the simulator shows: A Z₁ + Z₂ - c t on accept with the response Z, and a uniform vector on reject. -/
def shownW (A : Mat) (T : Vec 6 Fq) (c : Challenge) (Z : Option Pair) : PMF (Vec 6 Fq) :=
  Z.elim (unif _) fun Z => pure (Common.image A Z - scale c T)
/-- Attempts in which the challenge and the outcome come before w. An opening with no message shows a uniform w. An
opening with a message draws 16 hash values, reads H 16 times for their challenges, takes the first good one, gets v
and the response from `shoot`, and shows the w of `shownW`, or a uniform w if no challenge is good. After a pick it
keeps Z₁ modulo q as z (0 on reject) with one accept bit for all ranges. In each case it writes the 16 values at the
inputs that μ and w give. A call `lock` is answered by `unlocked` with `hidden` set. -/
def soon (more : Fin 8 → ℕ → Cover → Prog Q R (Option (Unit × List β × Cover))) (shoot : Open → β → Challenge → Prog Q R Outcome)
    (A : Mat) (T : Vec 6 Fq) : Code R Inner.Ans β (Fin 8) Unit Cover where
  ora := reading up
  hash := read up
  more := more
  split _ _ := sample (unif _)
  opens x mu b set := do
    let o ← sample values; let c ← balls (read up set) o
    let r ← (firstGood c).elim ((·, none) <$> sample (unif _)) fun j => do
      let v ← shoot x b (c j); let w ← sample (shownW A T (c j) v.2)
      pure (w, some (short (o j), ⟨j, v.1, fun _ => v.2.isSome⟩, modq (v.2.getD 0).1))
    pure (r.1, r.2, set.put (x.cells A mu r.1) o)
  closes := unlocked C up true
/-- What the simulator holds: the public key, t, and a vector `r` that stands for the rounding error of Γ. -/
structure Plain where (pk : PK) (T : Vec 6 Fq) (r : Fin 128 → ℝ)
/-- The simulator of all attempts, which holds no signing key, no Γ and no lock secret. It is `soon` on fresh blocks, with
outcomes from `Engine.mock`, which reads the two public functions `P0` and `g` on the P ^ 4 values of v. -/
def simulated (k : Plain) : Code R Inner.Ans E.Block (Fin 8) Unit Cover :=
  soon C up (fresh C E) (fun x b c => sample (E.mock k.r b x.k c x.dev x.u)) k.pk.A k.T
/-- The simulator's data for given (A, t): a uniform ρ, and `r` Gaussian of width 2 on the grid 2 ^ -bits. Used in the
proof alone. -/
def plains (i : Mat × Vec 6 Fq) : PMF Plain :=
  (unif Key).bind fun rho => (gridGaussian C.bits).map fun r => ⟨⟨rho, i.1, high i.2⟩, i.2, r⟩
/-- The public data (ρ, A, t). Used in the proof alone. -/
def Plain.given (k : Plain) : Given := (k.pk.rho, k.pk.A, k.T)
/-- A layer whose input is (A, t). It draws its data by `plains`, shows the caller (ρ, A, t) and answers by `simulated`.
`up` routes its oracle calls, and `last` turns the output into its answer. Used in the proof alone: the claims name
`toForger`, which runs the same simulator. -/
def simulating {α : Type} (up : (z : Inner) → Prog (Q ⊕ Inner) (Two R Inner.Ans) z.Ans)
    (last : Output → Plain × Tries E.Block × Cover → Prog (Q ⊕ Inner) (Two R Inner.Ans) α) :
    Layer Given InReply Output (Mat × Vec 6 Fq) R α where
  σ := Plain × Tries E.Block × Cover
  Z := Inner
  V := Inner.Ans
  ν := Inner.dist
  first i := (fun k => (k.given, k, .start, fun _ => none)) <$> sample (plains C i)
  host := hosting C (simulated C E up) (·.pk)
  last := last
/-- A distinguisher for decision MLWE on the key, made from `simulating`. Used in the proof alone. -/
def toKey := simulating C E (R := Nothing) (fun z => call (Sum.inr z)) fun o s =>
  (simulated C E (fun z => call (Sum.inr z)) s.1).forges s.1.pk o s.2
/-- Sends the calls of H below, and keeps the other oracles as private ones. -/
def outer : (z : Inner) → Prog (Bytes ⊕ Inner) (Two (fun _ => Out) Inner.Ans) z.Ans
  | .inl (.h y) => call (Sum.inl y)
  | z => call (Sum.inr z)
/-- A solver of SelfTargetMSIS, made from `simulating`. Used in the proof alone. -/
def toSis := simulating C E outer fun o s => o.elim (pure ([], 0, 0)) fun f =>
  (fun x => (x.1, x.2.1, f.2.z)) <$> recompute (read outer s.2.2) s.1.pk f.1 f.2
end Graupel.Proof.Sign
