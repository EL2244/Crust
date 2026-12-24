import ExactSeeds.Proof.ReduceLedger
import ExactSeeds.Proof.RulesMarks
import Common.Tools.OracleTable
/-! # The steps from the true values to the online game

Three ways to answer the calls lie between the true values and the simulator. `taped` keeps each draw in a cell of a table that is
filled as it is read. `mid` keeps the nonces alone, and draws all else at the moment of its one read. `eager` draws the hidden
summand of a gate whole, for each attempt. -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx}

/-! ## Answers as functions of the nonces -/

/-- The nonce of each attempt. -/
abbrev Nonces := Name → Vec 5 ℤ
/-- The nonces after batch `b` has gone on. -/
def withBatch (y : Nonces) (b : ℕ) {n : ℕ} (ys : Fin n → Vec 5 ℤ) : Nonces :=
  fun a => if h : a.1 = b ∧ a.2 < n then ys ⟨a.2, h.2⟩ else y a
/-- The values of batch `b`, from the nonces of its attempts and values for the parts that they do not name. -/
def madeFrom {N : ℕ} (b : ℕ) (r : BatchReq N) (y : Nonces) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) : Made :=
  let nonces (i : ℕ) : Vec 5 ℤ := if i < r.attempts.length then y (b, i) else 0
  let used (kind : Item) (i : ℕ) := i < newOf r kind ∧ (b, i) ∈ partsOf r kind
  ⟨fun i => if used .kept i then keptOf (nonces ((partsOf r .kept).idxOf (b, i))) else k i,
    fun i => if used .fresh i then freshOf (nonces ((partsOf r .fresh).idxOf (b, i))) else f i, nonces, g⟩
namespace Ctx
variable (X : Ctx)
/-- `A y`. -/
abbrev w (y : Vec 5 ℤ) : Vec 6 Fq := X.a.2.app (modq y)
/-- The marks of one side, from the leaks, the errors `δ`, the values `v` of Shift and the replies `v'`. -/
def marks (y : Vec 5 ℤ) (side : Bool) (c : Chal) (δ : PerSlot (ℕ → Fp)) (v v' : PerSlot Fp) : PerSlot (ZMod 2) :=
  onSlots X.Γ.σ side fun
    | .low, j => markOf X.Γ.σ.low 64 (leakW (X.w y) (scale c X.s.2)) j (δ .low j) (v' .low j - v .low j)
    | .kept, j => markOf X.Γ.σ.kept 32 (keptOf (leakY y (scale c X.s.1))) j (δ .kept j) (v' .kept j - v .kept j)
    | .fresh, j => markOf X.Γ.σ.fresh 32 (freshOf (leakY y (scale c X.s.1))) j (δ .fresh j) (v' .fresh j - v .fresh j)
/-- `u = κ + e`. -/
def u (y : Vec 5 ℤ) (c : Chal) : Vec 6 ℤ := fun k => kappa (X.w y k) + scale c X.s.2 k
/-- The response. -/
def z (y : Vec 5 ℤ) (c : Chal) : Vec 5 Fq := modq y + scale c (modq X.s.1)
/-- What Shift adds to the mask, where `p` gives the places of slots that are not live. -/
def offsets (y : Vec 5 ℤ) (c : Chal) (δ : PerSlot (ℕ → Fp)) (p : PerSlot (Option ℕ × Option ℕ)) : PerSlot Fp
  | .low, j => offset X.Γ.σ.low 64 (spotsW (X.w y)) j (p .low j) .low (shiftsOf X.s c .low) (δ .low j)
  | .kept, j => offset X.Γ.σ.kept 32 (spotsY (keptOf y)) j (p .kept j) .kept (shiftsOf X.s c .kept) (δ .kept j)
  | .fresh, j => offset X.Γ.σ.fresh 32 (spotsY (freshOf y)) j (p .fresh j) .fresh (shiftsOf X.s c .fresh) (δ .fresh j)
end Ctx
/-- The answer to Mark. -/
def Ledger.markAns (L : Ledger X) (y : Nonces) (a : Name) (side : Bool) (c : Chal) (v' : PerSlot Fp) : PerSlot (ZMod 2) :=
  (L.shift a side).elim 0 fun e => X.marks (y a) side c e.2.1 e.2.2 v'
/-- The answer to Low, where `m` is the hidden summand. It is read at the new places only. -/
def Ledger.lowAns (L : Ledger X) (y : Nonces) (a g : Name) (w : Tops) (c : Chal) (P : Finset Place) (m : Gate) :
    Vec 6 Fq × Vec 6 Fq :=
  let v : Vec 6 Fq := fun k => if k ∈ P ∧ L.shown a k = none then (X.u (y a) c k + (m k).val + L.named g k : ℤ) else 0
  let V := L.merged a P v
  (v, if P = univ ∧ L.whole a = none then fun k => if k ∈ L.doubtOf a w c V then V k - (X.u (y a) c k : ℤ) else 0 else 0)

/-! ## Answers with no table -/

/-- The distribution of `several`. -/
def severalP {α : Type} (n : ℕ) (p : PMF α) (d : α) : PMF (ℕ → α) := LowerBounds.Exact.law (several n p d)
/-- Each draw comes at the moment of its one read. -/
def mid (X : Ctx) : Op X Nonces
  | .go b r _ _, L, y => (each r.attempts.length fun i => do
      let k ← (L.owner r.attempts[i].1).elim (nonce 3) fun a => pure (keptOf (y a))
      pure (join k (← nonce 2))).map fun ys => ((), withBatch y b ys)
  | .spoil b r, L, y => (L.batch b).elim (.pure (none, y)) fun e => do
      let k ← severalP r.kept (nonce 3) 0; let f ← severalP r.fresh (nonce 2) 0; let g ← severalP r.gates (unif Gate) 0
      let ω ← X.ρ.coins e.2.1 (madeFrom b r y k f g)
      pure (some (madeFrom b r y k f g, ← LowerBounds.Exact.law (masks X.Γ.σ r), ω), y)
  | .settle a _, _, y => .pure (tops (X.w (y a)), y)
  | .shift _ side _ _, _, y => (LowerBounds.Exact.law (uniformSlots X.Γ.σ (OnSide side))).map (·, y)
  | .mark a side _ c v', L, y => .pure (L.markAns y a side c v', y)
  | .low a g w c P, L, y => (each (6 * 256) fun k => if k ∈ P ∧ L.shown a k = none then unif (Fin 1024) else pure 0).map
      fun m => (L.lowAns y a g w c P m, y)
  | .release a c, _, y => .pure (X.z (y a) c, y)
/-- The same, but an attempt draws its hidden summand whole at its first Low. -/
def eager (X : Ctx) : Op X (Nonces × (Name → Option Gate))
  | .low a g w c P, L, t => ((t.2 a).elim (unif Gate) pure).map fun m =>
      (L.lowAns t.1 a g w c P m, t.1, update t.2 a (some m))
  | x, L, t => (mid X x L t.1).map fun r => (r.1, r.2, t.2)

/-! ## Answers from a table -/

/-- The cells of the table. -/
inductive Cell (X : Ctx)
  | kept (x : Name) | fresh (x : Name) | gate (x : Name) (k : Place) | mask (x : Name) (P : Part) (j : ℕ)
  | coins (b : ℕ) (z : X.ρ.Z) (made : Made)
abbrev Cell.V : Cell X → Type
  | .kept _ => Vec 3 ℤ | .fresh _ => Vec 2 ℤ | .gate .. => Fin 1024 | .mask .. => Fp | .coins .. => X.ρ.Coins
/-- The distribution of each cell. -/
def Cell.law : (c : Cell X) → PMF c.V
  | .kept _ => nonce 3 | .fresh _ => nonce 2 | .gate .. => unif (Fin 1024) | .mask .. => unif Fp
  | .coins _ z made => X.ρ.coins z made
/-- A program that reads cells. -/
abbrev Taped (X : Ctx) := Prog (Cell X) Cell.V
/-- Reads one cell. -/
abbrev cell (c : Cell X) : Taped X c.V := call (R := Cell.V) c
/-- `n` values in order, and a fixed value at the other indices. -/
def readMany {Q α : Type} {R : Q → Type} (n : ℕ) (p : ℕ → Prog Q R α) (d : α) : Prog Q R (ℕ → α) :=
  (fun v i => if h : i < n then v ⟨i, h⟩ else d) <$> each n fun i => p i
/-- The hidden summands of the gates of a batch. -/
def gatesT (b n : ℕ) : Taped X (ℕ → Gate) := readMany n (fun i => each (6 * 256) fun k => cell (.gate (b, i) k)) 0
/-- The values of a batch. -/
def madeT (b : ℕ) (r : BatchReq X.Γ.N) (y : Nonces) : Taped X Made := do
  let k ← readMany r.kept (fun i => if (b, i) ∈ partsOf r .kept then pure 0 else cell (.kept (b, i))) 0
  let f ← readMany r.fresh (fun i => if (b, i) ∈ partsOf r .fresh then pure 0 else cell (.fresh (b, i))) 0
  pure (madeFrom b r y k f (← gatesT b r.gates))
/-- The masks of the slots of one part. -/
def maskT (x : Name) (P : Part) : Taped X (ℕ → Fp) := readMany (X.Γ.σ.count P) (fun j => cell (.mask x P j)) 0
/-- The masks of a batch, in the form of `masks`. -/
def masksT (b : ℕ) (r : BatchReq X.Γ.N) : Taped X (ℕ → PerSlot Fp) :=
  readMany (max r.attempts.length (max r.kept r.fresh)) (fun i => do
    let l ← maskT (b, i) .low; let k ← maskT (b, i) .kept; let f ← maskT (b, i) .fresh
    pure fun
      | .low => if i < r.attempts.length then l else 0
      | .kept => if i < r.kept then k else 0
      | .fresh => if i < r.fresh then f else 0) 0
/-- The places of the slots of `x` that are not live, from the coins of its batch. -/
def placesT (L : Ledger X) (y : Nonces) (x : Name) (P : Part) : Taped X (ℕ → Option ℕ × Option ℕ) :=
  (L.batch x.1).elim (pure fun _ => (none, none)) fun e => do
    pure (X.ρ.place (← cell (.coins x.1 e.2.1 (← madeT x.1 e.1 y))) x.2 P)
/-- The same for the three parts of an attempt. -/
def allPlacesT (L : Ledger X) (y : Nonces) (a : Name) : Taped X (PerSlot (Option ℕ × Option ℕ)) := do
  let l ← placesT L y a .low; let k ← placesT L y (L.parts a).1 .kept; let f ← placesT L y (L.parts a).2 .fresh
  pure fun | .low => l | .kept => k | .fresh => f
/-- The masks that Shift reads on one side of an attempt. -/
def sideT (L : Ledger X) (a : Name) : Bool → Taped X (PerSlot Fp)
  | false => (fun l => fun | .low => l | _ => 0) <$> maskT a .low
  | true => do
    let k ← maskT (L.parts a).1 .kept; let f ← maskT (L.parts a).2 .fresh
    pure fun | .low => 0 | .kept => k | .fresh => f
/-- The nonces of the attempts of a batch. -/
def noncesT (L : Ledger X) (y : Nonces) (b : ℕ) (r : BatchReq X.Γ.N) : Taped X Nonces :=
  withBatch y b <$> each r.attempts.length fun i => do
    let k ← (L.owner r.attempts[i].1).elim (cell (.kept r.attempts[i].1)) fun a => pure (keptOf (y a))
    pure (join k (← cell (.fresh r.attempts[i].2)))
/-- Each call reads only the cells that its answer needs. -/
def lazily : (x : VCall X) → Ledger X → Nonces → Taped X (x.Ans × Nonces)
  | .go b r _ _, L, y => ((), ·) <$> noncesT L y b r
  | .spoil b r, L, y => (L.batch b).elim (pure (none, y)) fun e => do
      let made ← madeT b r y
      let ω ← cell (.coins b e.2.1 made)
      pure (some (made, ← masksT b r, ω), y)
  | .settle a _, _, y => pure (tops (X.w (y a)), y)
  | .shift a side c δ, L, y => do
      let p ← allPlacesT L y a
      let ζ ← sideT L a side
      pure (onSlots X.Γ.σ side fun P j => ζ P j + X.offsets (y a) c δ p P j, y)
  | .mark a side _ c v', L, y => pure (L.markAns y a side c v', y)
  | .low a g w c P, L, y => (fun m => (L.lowAns y a g w c P m, y)) <$>
      each (6 * 256) fun k => if k ∈ P ∧ L.shown a k = none then cell (.gate g k) else pure 0
  | .release a c, _, y => pure (X.z (y a) c, y)
/-- The same, but a batch fills all its cells as it goes on, in the order of the true values. -/
def ahead : (x : VCall X) → Ledger X → Nonces → Taped X (x.Ans × Nonces)
  | .go b r z named, L, y => do
      let _ ← readMany r.kept (fun i => cell (.kept (b, i))) 0
      let _ ← readMany r.fresh (fun i => cell (.fresh (b, i))) 0
      let _ ← gatesT b r.gates
      let out ← lazily (.go b r z named) L y
      let _ ← cell (.coins b z (← madeT b r out.2))
      let _ ← masksT b r
      pure out
  | x, L, y => lazily x L y
/-- Programs on cells as a way to answer calls, with the table in the state. -/
def taped {Z τ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : (x : VCall X) → Ledger X → τ → Prog Z V (x.Ans × τ)) :
    Op X (τ × Tab V) := fun x L t => (lawWith (ro ν) (p x L t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)

/-! ## The two ends -/

/-- The host for programs with no calls. -/
def noHost : (x : Empty) → Unit → PMF (Unit × Unit) := fun x => x.elim
/-- The true values. -/
abbrev Ctx.truth (X : Ctx) : Values Empty (fun _ => Unit) X.Γ.N X.ρ (Held X.ρ) := trueValues X.Γ.N X.ρ X.Γ.σ X.a.2 X.s
/-- The simulator's values. -/
abbrev Ctx.sim (X : Ctx) (e : Rho → Mat) := simValues (LowerBounds.Exact.plainWorld X.H e) X.Γ.N X.ρ X.Γ.σ
/-- The online game with the true answers. -/
def Ctx.online (X : Ctx) (y : Empty ⊕ Online.Ask) (o : Online.State Online.Truth) :
    PMF (Two (fun _ => Unit) Online.Ask.Reply y × Online.State Online.Truth) :=
  LowerBounds.Exact.law (Online.host X.Γ.setting (fun y => call y)
    (Online.real (LowerBounds.Exact.fixedHash X.H) X.Γ.setting X.a X.s) y o)
/-- The log of the online game holds only messages on which an attempt settled, and signatures on responses that showed. -/
def Ledger.Covers (L : Ledger X) (log : Online.Log) : Prop :=
  (∀ m ∈ log.map Prod.fst, ∃ a w, L.settled a = some (m, w)) ∧ ∀ m σ, (m, some σ) ∈ log → ∃ a w z,
    L.settled a = some (m, w) ∧ L.response a = some z ∧ σ = assemble X.a.2 X.pk.2 w (X.chal m w).1 (X.chal m w).2 z

/-! ## The steps -/

/-- Admitted calls keep the ledger well formed. -/
def Orderly : Prop := ∀ X : Ctx, (Ledger.empty X).Wf ∧ ∀ (L : Ledger X) x y, L.Wf → L.Allowed x → (L.record x y).Wf
/-- The true values repeat what they have shown. -/
def TrueStable : Prop := ∀ X : Ctx, ∃ Ag, Stable X.truth noHost Ag ∧ Ag (Ledger.empty X) (Held.empty X.ρ, ())
/-- So do the simulator's, and the log of the online game stays within the ledger. -/
def SimStable : Prop := ∀ (X : Ctx) (e : Rho → Mat), X.Ok → ∃ Ag, Stable (X.sim e) X.online Ag ∧
  Ag (Ledger.empty X) (Sim.empty X.ρ, ⟨[], []⟩) ∧ ∀ L t, L.Wf → Ag L t → L.Covers t.2.log
/-- The true values, with each draw kept in a cell. -/
def ToTape : Prop := ∀ X : Ctx,
  Under (opOf X.truth noHost) (Held.empty X.ρ, ()) (taped Cell.law (ahead (X := X))) (0, fun _ => none)
/-- A cell may be filled when it is first read, and a cell that is read once is a draw. -/
def OffTape : Prop := ∀ X : Ctx, Under (taped Cell.law (ahead (X := X))) (0, fun _ => none) (mid X) 0
/-- A hidden summand may be drawn whole. -/
def ToEager : Prop := ∀ X : Ctx, Under (mid X) 0 (eager X) (0, fun _ => none)
/-- The simulator and the online game give the same answers. -/
def ToSim : Prop := ∀ (X : Ctx) (e : Rho → Mat), X.Ok →
  Under (eager X) (0, fun _ => none) (opOf (X.sim e) X.online) (Sim.empty X.ρ, ⟨[], []⟩)
end ExactSeeds.Proof.Reduce
