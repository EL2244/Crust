import Graupel.Flat.Proof.Floods.Serve
/-! # Flat Graupel: the calls to the ideal signer, at a fixed table of the oracles -/
noncomputable section
namespace Graupel.Flat.Known
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Held Yields placed)
open Graupel.Proof.Up (beside host_on val_call val_yields still fixed_still)
open Graupel.Flat.Signer (Holder Named Try TopReply holderOf signing)
open Graupel.Flat.Sums (Reads below blocksAt matricesAt)
open scoped ENNReal
variable (C : Caps) (name : Published → Digest) (g : (z : Top) → z.Ans) (d : Dealt)

abbrev Inside := (Holder × GeneratorSeed) × Signer.Tries Named Try × Unit
/-- The ideal signer at the table g. -/
def boxed : (y : Signer.Call Top Signer.Batch ⊕ Empty) → Inside → PMF (Two TopReply Nothing y × Inside) :=
  beside (V := Nothing) (fun e => e.elim) ((Signer.sign C name).fix g).host
theorem reads_below : Reads g (boxed C name g) fun z => below (.ora z) := fun _ _ =>
  (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
theorem reads_still : Reads g (still g) call := fun _ _ => PMF.pure_bind ..
/-- What the signer holds of the dealer's keys. -/
def inside : Holder × GeneratorSeed := (holderOf (d.κ, d.table), seedOf d.κ.sk)
/-- What an attempt keeps of the pick o. -/
def heldAt (e : Try) (o : Pick) : Held :=
  let v := rejectionTest e.block e.k o.2 d.κ.s d.κ.Γ; (o.1, ⟨0, v.1, v.2⟩, modq (e.y.1 + scale o.2 d.κ.s.1))
/-- The pick for the key gk. -/
abbrev pickFor (μ : Bytes) (W : Rounded) (gk : GateKey) : Option Pick := pickAt g d.table μ (unmasked d.table.wMatrix W gk)
/-- The attempt after the call fix. -/
def fixedTry (τ : Name) (b : Named) (y : Pair) : Try :=
  { τ := τ, id := b.1, block := b.2.1, gk := gateKey b.2.1 τ.2.position, uk := unlockKey b.2.2 τ.2.position, y := y }
def openedTry (e : Try) (μ : Bytes) (W : Rounded) : Try :=
  { e with μ := μ, W := W, held := (pickFor g d μ W e.gk).map (heldAt d e) }
def toldTry (e : Try) (r : Report) (o : Pick) : Try := { e with report := r, held := some (heldAt d e o) }
/-- The symbols of the lock, or zeros if the lock is not agreed. -/
def symbols (x : Signer.Close) (e : Try) (h : Held) : PMF x.Symbols := let B := matricesAt g e.τ e.id h.1 e.report x.value
  if x.agreed then placed C (x.ask e.uk) (Signer.digitsMask B.1 d.κ.g x h +
    lastTerm B.2 (d.κ.g 4) (h.2.1.rejected x.value) (e.gk - e.report.key)) else .pure 0
variable {d} {u : Signer.Tries Named Try} {τ : Name} {e : Try} {μ : Bytes}
theorem val_below (x fin) : val (boxed C name g) fin (below x) (inside d, u, ()) = val (still g)
    (fun r _ => fin r.1 (inside d, r.2)) ((signing C (inside d)).serve C d.table.pk x (u, ())) () :=
  (val_call (boxed C name g) (Sum.inl x) _ _).trans ((congrArg (avg · _) (host_on ..)).trans ((fixed_still ..).trans (val_map ..)))
theorem yields_first {δ X : Type} {ev : Prog Top Top.Ans δ → X} (y : ∀ z, Yields ev (call z) (g z)) (o : Fin 16 → Out) :
    Yields ev (firstPick (fun x => call (Top.inner (.inl (.H x)))) o) (let c j := sampleInBall (shakeAt g (take 48 (o j)))
      (firstGood c).map fun j => (fun i => o j (i.castLE (by decide)), c j)) :=
  (Yields.each fun _ => (Sums.yields_shake y _).map _).bind (.pure _)
theorem yields_picked {δ X : Type} {ev : Prog Top Top.Ans δ → X} (y : ∀ z, Yields ev (call z) (g z)) (e : Try) (μ W gk) :
    let H (x : Bytes) : Prog Top Top.Ans Out := call (Top.inner (.inl (.H x)))
    Yields ev (each 16 (fun j => H (Signer.points (inside d).1.toGiven μ W gk j)) >>= Signer.picked (inside d).1 H e)
      ((pickFor g d μ W gk).map (heldAt d e)) :=
  (Yields.each (w := fun j => shakeAt g (rankedPoints d.table.A μ (unmasked d.table.wMatrix W gk) j)) fun _ => y _).bind
    ((yields_first g y _).map _)
theorem box_more {x : Signer.Batch} (h : u.blocks.length + x.extra < C.blocks) (fin) :
    val (boxed C name g) fin (below (.more x)) (inside d, u, ()) = avg (unif Digest) fun v => fin (some v) (inside d,
      { u with blocks := u.blocks ++ List.ofFn fun b => ((blocksAt g x v b).1, d.clear (blocksAt g x v b).2) }, ()) := by
  refine (val_below ..).trans ((val_map ..).trans ((congrArg (val _ _ · _) (if_pos h)).trans ((val_bind ..).trans ?_)))
  refine (val_sample ..).trans (congrArg _ (funext fun v => ?_))
  have y {δ} (f : δ → Unit → ℝ≥0∞) := (reads_still g).yields f ()
  refine (y _ _ _).trans (Eq.trans (Yields.each (w := fun b => ((blocksAt g x v b).1, d.clear (blocksAt g x v b).2))
    (fun b => (y _ _).bind ((y _ _).map _)) _) (val_pure ..))
theorem box_fix {x : Signer.Fix} {b} (a : u.blocks[x.no]? = some b) (n : u.stage x.τ = .new)
    (room : (x.no, x.k) ∉ u.used ∧ u.used.length < C.tries) (fin) :
    val (boxed C name g) fin (below (.use (.fix x))) (inside d, u, ()) =
      avg (Signer.dither (inside d).1.toGiven x b.2.1 (gateKey b.2.1 x.k)) fun y =>
        fin (some (Common.image d.table.A y + wMask d.table.wMatrix (gateKey b.2.1 x.k))) (inside d,
          { u.put x.τ (.fixed (fixedTry x.τ b y)) with used := (x.no, x.k) :: u.used }, ()) := by
  refine (val_below ..).trans ?_
  simp only [Signer.Code.serve, a, n, if_pos room]
  exact (val_map ..).trans ((val_map ..).trans (val_sample ..))
theorem box_opens (s : u.stage τ = .fixed e) (msg W fin) :
    val (boxed C name g) fin (below (.use (.opens τ msg W))) (inside d, u, ()) = let μ := muOf (shakeAt g) d.table.pk msg
      fin (some e.gk) (inside d, u.put τ (.opened μ (openedTry g d e μ W)), ()) := by
  refine (val_below ..).trans ?_
  have y {δ} (f : δ → Unit → ℝ≥0∞) := (reads_still g).yields f ()
  simp only [Signer.Code.serve, s]
  exact (Sign.yields_digest (Sums.yields_shake (y _)) _ _ _).trans (val_yields (((yields_picked g (y _) e _ W e.gk).map _).map _))
theorem box_tell {W o} {r : Report} (s : u.stage τ = .opened μ (openedTry g d e μ W)) (f : r.Formed)
    (p : pickFor g d μ W r.key = some o) (fin) : val (boxed C name g) fin (below (.use (.tell τ r))) (inside d, u, ()) =
      fin (some (heldAt d e o).2.1.v) (inside d, u.put τ (.told μ (toldTry d (openedTry g d e μ W) r o)), ()) := by
  refine (val_below ..).trans ?_
  have y {δ} (f : δ → Unit → ℝ≥0∞) := (reads_still g).yields f ()
  simp only [Signer.Code.serve, s, if_pos f]
  refine (val_map ..).trans ?_
  by_cases n : r.Names e.gk
  · have k : r.key = e.gk := funext fun i => by rw [Report.key, n, ZMod.natCast_zmod_val]
    refine (congrArg (val _ _ · _) (if_pos n)).trans ((val_pure ..).trans ?_)
    simp only [openedTry, toldTry, ← k, p]; rfl
  · refine (congrArg (val _ _ · _) (if_neg n)).trans ((yields_picked g (y _) _ μ W r.key _).trans ((val_pure ..).trans ?_))
    rw [p]; rfl
theorem box_close {x : Signer.Close} {h} (s : u.stage x.τ = .told μ e) (a : e.held = some h) (fin) :
    val (boxed C name g) fin (below (.use (.close x))) (inside d, u, ()) = avg (symbols C g d x e h) fun y =>
      avg ((unlockMasks C.bits d.table.zMatrix e.uk).bind (Signer.covered C x h.2.2)) fun z => fin (some (y, z)) (inside d,
        { u.put x.τ .over with freed := if Signer.Released x e then μ :: u.freed else u.freed }, ()) := by
  refine (val_below ..).trans ?_
  have y {δ} (f : δ → Unit → ℝ≥0∞) := (reads_still g).yields f ()
  simp only [Signer.Code.serve, s]
  refine (val_map ..).trans ?_
  simp only [signing, Signer.real, Signer.closing, a, Option.elim, symbols]
  by_cases n : x.agreed
  · simp only [if_pos n]
    refine (val_bind ..).trans ((val_map ..).trans ((Sums.yields_matrices (y _) _ _ _ _ _ _).trans ((val_sample ..).trans ?_)))
    exact congrArg _ (funext fun _ => (val_map ..).trans (val_sample ..))
  · simp only [if_neg n, avg_pure]
    exact (val_bind ..).trans ((val_pure ..).trans ((val_map ..).trans (val_sample ..)))
end Graupel.Flat.Known
