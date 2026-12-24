import Graupel.Flat.Proof.Plan.Lower
import Graupel.LockHides.Proof.Rows
import Graupel.LockHides.Proof.Layer
import Common.Tools.Law
import Common.Tools.Prog
/-! # The last lock secret: the hosts of the proof

All games of this step run the same steps on the oracles other than the last stream. They differ in three acts alone. -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable {Q' σ ω : Type} {R : Q' → Type} (C : Caps) (k : Holder)

abbrev Point := Seed × Fin 7 × Report
abbrev Values := (z : Inner) → z.Ans
abbrev Trials := Tries Named Try
/-- The real steps with given answers to oracle calls, to requests for blocks and for the symbols of the lock. -/
def shaped (up : (z : Inner) → Prog Q' R z.Ans) (ora : (z : Inner) → σ → Prog Q' R (z.Ans × σ))
    (more : Fin 8 → ℕ → σ → Prog Q' R (Option ((Fin 8 → Seed) × List Named × σ)))
    (lock : (x : Close) → Try → σ → Held → Prog Q' R (x.Symbols × σ)) :
    Code R Inner.Ans Named (Fin 8) (Fin 8 → Seed) Try σ :=
  { real C k up ora more with closes x d s := closing C x d (lock x d s) (unlockMasks C.bits k.zMatrix d.uk) s }
/-- Fresh blocks, which the state notes. -/
def noting (note : σ → List Named → σ) (nb : Fin 8) (n : ℕ) (s : σ) :
    Prog Q' R (Option ((Fin 8 → Seed) × List Named × σ)) :=
  Option.map (fun y => (y.1, y.2.1, note s y.2.1)) <$> fresh C named nb n s
/-- The steps fix, opens and tell, which call H alone. -/
def quiet (u : Use) (t : Trials) : Prog Bytes (fun _ => Out) (Option u.Value × Trials) :=
  let up : (z : Inner) → Prog Bytes (fun _ => Out) z.Ans | .inl (.H y) => call y | z => sample z.dist
  (fun r => (r.1, r.2.1)) <$> (shaped C k up (fun z s => (·, s) <$> up z) (fun _ _ _ => pure none)
    fun _ _ s _ => pure (0, s)).serve C k.pk (.use u) (t, ())

/-! ## The three acts -/
inductive Act | last (z : Point) | note (l : List Named) | lock (x : Close) (d : Try) (h : Held)
abbrev Act.Reply : Act → Type | last _ => LastStream | note _ => Unit | lock x .. => x.Symbols
abbrev Host (σ : Type) := (a : Act) → σ → PMF (a.Reply × σ)
def closed (t : Trials) (x : Close) (μ : Bytes) (d : Try) : Trials :=
  { t.put x.τ .over with freed := if Released x d then μ :: t.freed else t.freed }
def grown (t : Trials) (l : List Named) : Trials := { t with blocks := t.blocks ++ l }
def newBlocks (nb : Fin 8) (ids : Fin 8 → Seed) : PMF (Fin (nb + 1) → Named) :=
  each (nb + 1) fun b => named (ids (b.castLE nb.2))
def cover (x : Close) (d : Try) (h : Held) : PMF Fine := (unlockMasks C.bits k.zMatrix d.uk).bind (covered C x h.2.2)
variable (G : Values)
def hashes (y : Bytes) : PMF Out := .pure (G (.inl (.H y)))
/-- One step at the fixed values G, as a program on the three acts. -/
def outline : (x : Call Inner (Fin 8)) → Trials → Prog Act Act.Reply (InReply x × Trials)
  | .ora (.inl (.last id p r)), t => (·, t) <$> call (Act.last (id, p, r))
  | .ora z, t => pure (G z, t)
  | .more nb, t => if t.blocks.length + nb < C.blocks then do
      let ids ← sample (unif (Fin 8 → Seed)); let b ← sample (newBlocks nb ids)
      (fun _ => (some ids, grown t (List.ofFn b))) <$> call (Act.note (List.ofFn b))
    else pure (none, t)
  | .use (.close x), t => match t.stage x.τ with
    | .told μ d => d.held.elim (pure (some 0, closed t x μ d)) fun h => do
      let y ← if x.agreed then call (Act.lock x d h) else pure 0
      (fun z => (some (y, z), closed t x μ d)) <$> sample (cover C k x d h)
    | _ => pure (none, t)
  | .use u, t => sample (told (hashes G) (quiet C k u t))
def verdict (o : Output) (t : Trials) : ℝ≥0∞ := told (hashes G) (forges k.pk call t.freed o) true
/-- The chance of a forgery when the host answers the acts. -/
def worth (a : Host σ) (p : Prog (Call Inner (Fin 8)) InReply Output) (t : Trials) (s : σ) : ℝ≥0∞ :=
  val (under a (outline C k G)) (fun o s => verdict k G o s.1) p (t, s)
/-- The acts of a code with the state σ, in a world with the state ω. -/
def acts (world : (y : Q') → ω → PMF (R y × ω)) (ora : (z : Inner) → σ → Prog Q' R (z.Ans × σ))
    (note : σ → List Named → σ) (lock : (x : Close) → Try → σ → Held → Prog Q' R (x.Symbols × σ)) : Host (σ × ω)
  | .last z, s => (lawWith world (ora (.inl (.last z.1 z.2.1 z.2.2)) s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  | .note l, s => .pure ((), note s.1 l, s.2)
  | .lock x d h, s => (lawWith world (lock x d s.1 h) s.2).map fun r => (r.1.1, r.1.2, r.2)

/-! ## The symbols -/
/-- The terms of the first four secrets. -/
def firstTerms (x : Close) (d : Try) (h : Held) : LockPlace → ℝ :=
  digitsMask (fun j => G (.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩)) k.g x h
def spot (d : Try) : Point := (d.id, d.k, d.report)
/-- The symbols that the solver forms from the mask M and the samples y. -/
def symbols (x : Close) (d : Try) (h : Held) (M : LockPlace → ℝ) (y : Pairs C) : PMF x.Symbols :=
  let q := x.ask d.uk
  each q.n fun π =>
    let y := y (.ofNat 6 (π / 256)); let y := if h.2.1.rejected x.value ≠ 0 then y.1 else y.2
    Lock.noisyMod q.width (M (q.place π) + q.offset π + (gridPoint (y.2.1 (.ofNat 256 π)) + (y.2.2 (.ofNat 256 π)).val) / P)
/-- The symbols where the last secret D leads: under the whole mask, or uniform. -/
def led (b : Bool) (D : LockSecret) (x : Close) (d : Try) (h : Held) (M : LockPlace → ℝ) (X : LastStream) : PMF x.Symbols :=
  if b then placed C (x.ask d.uk) (M + lastTerm X D (h.2.1.rejected x.value) (d.gk - d.report.key)) else unif _

/-! ## The games, with the last streams in a table of their own -/
abbrev Kept := Point → Option LastStream
def peek (S : Kept) (z : Point) : PMF (LastStream × Kept) :=
  (S z).elim ((unif LastStream).map fun X => (X, update S z (some X))) fun X => .pure (X, S)
/-- The last stream is read only where the last secret leads. -/
def kept (b : Bool) (D : LockSecret) : Host Kept
  | .last z, S => peek S z
  | .note _, S => .pure ((), S)
  | .lock x d h, S => if Shut x d h then
      (peek S (spot d)).bind fun y => (led C b D x d h (firstTerms k G x d h) y.1).map (·, y.2)
    else (placed C (x.ask d.uk) (firstTerms k G x d h)).map (·, S)

/-! ## The solver, with the part b of each sample drawn at its use -/
/-- The matrices of two samples for each line, and the errors or uniform values that complete them. -/
abbrev Halves := Fin 6 → LockRow ZP × LockRow ZP
instance : Fintype Halves := inferInstance
abbrev Rest := Fin 6 → (Fin 256 → Fin (2 ^ C.bits) × ZP) × (Fin 256 → Fin (2 ^ C.bits) × ZP)
def rests (b : Bool) : PMF (Rest C) := each 6 fun _ =>
  (each 256 fun _ => coin (2 ^ C.bits) b).bind fun w => (each 256 fun _ => coin (2 ^ C.bits) b).map (w, ·)
def paired (b : Bool) (D : LockSecret) (y : Halves) (w : Rest C) : Pairs C := fun l =>
  (joined b (y l).1 D (w l).1, joined b (y l).2 D (w l).2)
abbrev KeyMap := Seed → Option (Fin 7 → GateKey)
def noted (K : KeyMap) (l : List Named) : KeyMap :=
  l.foldl (fun K b => update K b.1 (some ((K b.1).getD (gateKey b.2.1)))) K
structure Late where (keys : KeyMap) (read : Point → Option (LastStream × Option Halves))
def sown (d : GateKey) (U : LastStream) (y : Halves) : LastStream := fun l => plantLine d (y l).1 (y l).2 (U l)
/-- A stream at its first read. -/
def first (K : Option (Fin 7 → GateKey)) (z : Point) : PMF (LastStream × Option Halves) :=
  (unif LastStream).bind fun U => match K with
    | some gk => if z.2.2.Formed then (unif Halves).map fun y => (sown (gk z.2.1 - z.2.2.key) U y, some y) else .pure (U, none)
    | none => .pure (U, none)
def Late.look (s : Late) (z : Point) : PMF ((LastStream × Option Halves) × Late) :=
  (s.read z).elim ((first (s.keys z.1) z).map fun y => (y, { s with read := update s.read z (some y) })) fun y => .pure (y, s)
def Late.spend (s : Late) (z : Point) (X : LastStream) : Late := { s with read := update s.read z (some (X, none)) }
def deferred (b : Bool) (D : LockSecret) : Host Late
  | .last z, s => (s.look z).map fun y => (y.1.1, y.2)
  | .note l, s => .pure ((), ⟨noted s.keys l, s.read⟩)
  | .lock x d h, s => if Shut x d h then (s.look (spot d)).bind fun y =>
      (y.1.2.elim (unif _) fun a => (rests C b).bind fun w => symbols C x d h (firstTerms k G x d h) (paired C b D a w)).map
        (·, y.2.spend (spot d) y.1.1)
    else (placed C (x.ask d.uk) (firstTerms k G x d h)).map (·, s)
/-- The solver's world: samples on the secret D, and the fixed values. -/
def solverWorld (b : Bool) :
    (y : Unit ⊕ Inner) → LockSecret → PMF (Two (fun _ => GridSample (2 ^ C.bits)) Inner.Ans y × LockSecret)
  | .inl _, D => (gridSample (2 ^ C.bits) b D).map (·, D)
  | .inr z, D => .pure (G z, D)
def solverNote (s : Streamed C) (l : List Named) : Streamed C := ⟨noted s.keys l, s.read⟩
def solverLock (x : Close) (d : Try) (s : Streamed C) (h : Held) : Solving C (x.Symbols × Streamed C) := do
  let B ← each 4 fun j => call (Sum.inr (Sum.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩))
  if Shut x d h then do
    let y ← s.look C (spot d)
    (·, { y.2 with read := update y.2.read (spot d) (some (y.1.1, none)) }) <$>
      sample (y.1.2.elim (unif _) (symbols C x d h (digitsMask B k.g x h)))
  else (·, s) <$> sample (placed C (x.ask d.uk) (digitsMask B k.g x h))
theorem lasting_eq : lasting C k =
    shaped C k (fun z => call (Sum.inr z)) (lasting C k).ora (noting C (solverNote C)) (solverLock C k) := rfl
def solver (b : Bool) : Host (Streamed C × LockSecret) :=
  acts (solverWorld C G b) (lasting C k).ora (solverNote C) (solverLock C k)
/-- The streams alone. -/
def Late.streams (s : Late) : Kept := fun z => (s.read z).map (·.1)
/-- The matrices of the samples are those that the last secret meets on a rejection and on a false key. -/
def Fits (d : GateKey) (X : LastStream) (y : Halves) : Prop := ∀ l,
  (y l).1 = X l 0 + ∑ n, d n • X l n.succ ∧ (d ≠ 0 → (y l).2 = ∑ n, d n • X l n.succ)
end Graupel.Flat.Signer.Fifth
