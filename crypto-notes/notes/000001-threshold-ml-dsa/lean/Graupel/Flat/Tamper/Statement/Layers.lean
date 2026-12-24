import Graupel.Flat.Statement.Claim
import Graupel.Flat.Statement.Reductions.Key
import Graupel.Flat.Tamper.Statement.Keygen
/-! # Flat Graupel after a choice and a change: the layers

Each layer is a layer of the claim for a dealt key that also takes the choice and the change. The layers above the ideal
signer pass the choice below and store the halves c0 of the reply. At the change they move their own copies of the table,
the shares and the keys, and they read the new M_w from the oracle. Once the table is uniform, the coset of Γ, its move and
the new M_w go below together. No layer tests M_w.

At the change, s is the state of the layer for a dealt key. At the choice, s holds the mark of the change in front of it, so s.2 is
that state. -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Sign (Caps)
open Graupel.Tamper (Change Named Near Short any late wider)
open Graupel.IdealKeygen (Choice Coset Drawn drawn relayed)
open Graupel.Flat.Signer hiding late drawn Named
open Keygen (hide fill blank Reply)

/-- The layer L, which runs move at the change and then sends the value that move gives below. -/
def sending {I Q α I' Q' α' D D' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool)
    (no : (x : Q) → R x) (lost : α') (move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (D' × L.σ)) :
    Layer I (Named R D) α I' (Named R' D') α' :=
  late (wider L D') o no lost fun d s => (move d s).via Graupel.Tamper.widen >>= fun y =>
    (fun _ => (true, y.2)) <$> call (Sum.inl (Sum.inr y.1))
instance (z : Base) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
instance (z : Inner) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
instance (z : Mid) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
instance (z : Top) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
instance (z : Oracle) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
instance {E : Evaluator} (x : Op E) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Sums.Call) : Nonempty x.Reply := by cases x <;> infer_instance
instance {Z γ ρ : Type} {V : Z → Type} [∀ z, Nonempty (V z)] (x : Signer.Call Z γ) : Nonempty (x.Reply V ρ) := by
  cases x <;> infer_instance

variable (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-! ## The reductions to the PRF and to the hash -/
section
variable {Q' α σ Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
  (ora : (z : Oracle) → Prog (Q' ⊕ Z) (Two R' V) z.Ans) (lost : α)
  (answer : Secrets → (x : Flat.Call E) → σ → Prog (Q' ⊕ Z) (Two R' V) (x.Ans × σ)) (start : σ)
  (last : Forgery types → Config (scheme F T N) → σ → Prog (Q' ⊕ Z) (Two R' V) α)
/-- The layer playing of Outer. It draws the values at the choice, and it tests the errors at the change. -/
def replaying := let L := playing F T N C ν ora answer start last
  drawn (late L Move.isOracle (refusal F T N) lost fun (d : Change) s =>
      (fun W => (decide (Short (d.moved s.2.1)), board F T N C d (ringElement s.2.1.ok) W s.1, d.moved s.2.1, s.2.2)) <$>
        ora (.inl (.inr (place d F.name s.1.1.pub))))
    (onBelow Move.isOracle) (Keygen.refusal F T N) (fun i => (fun y => (hide y.1, (), none, y.2)) <$> L.first i) fun (c : G.X) _ s =>
      (fun y => (y.1, s.1, ({ s.2.1.1 with pub := fill y.1 s.2.1.1.pub }, s.2.1.2), put s.2.2.1 y, s.2.2.2)) <$>
        sample (G.draw c s.2.2.1)
end
/-- The reduction to the PRF. -/
def toPrf : Layer (Given E) (Reply G F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  let ora (z : Oracle) : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) z.Ans := call (Sum.inr z)
  replaying G F T N C Oracle.dist ora false (fun p x u => (·, u) <$> match x with
    | .oracle z => ora z
    | .hash x => pure (F.hash x)
    | .prf j x => keyed F C (fun c => call (Sum.inl c)) p j x) () fun f g _ => verdict F T N ora f g
/-- The search for a collision of the hash. -/
def toCollision : Layer (Given E) (Reply G F T N) (Forgery types) Unit Nothing (Option (HashInput E × HashInput E)) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  replaying G F T N C Cell.dist ora none (listing F C ora fun c => call (Sum.inr (Sum.inr c))) [] fun _ _ l =>
    pure ((l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)

/-! ## Down to the ideal signer -/
/-- At the change, toSteps moves the table, the handle and the keys of pairs. It holds no share of an honest party. -/
def toSteps := relayed (D := G.X) (sending (Flat.toSteps F T N C) Move.isOracle (refusal F T N) none fun (d : Change) s =>
    (fun W => (d, board F T N C d 0 W s.1, s.2)) <$> op (.ora (.inl (.inr (place d F.name s.1.1.pub)))))
  (onBelow Move.isOracle) (Keygen.refusal F T N) hide id
  fun (b : Bodies) s => (s.1, ({ s.2.1.1 with pub := fill b s.2.1.1.pub }, s.2.1.2), s.2.2)
/-- toSums passes the choice and the change on. -/
def toSums := relayed (D := G.X) (sending (Flat.toSums F C) Op.isOra any none fun (d : Change) s => pure (d, s))
  (onBelow Op.isOra) any id id fun (_ : Bodies) s => s
/-- What the ideal signer reads of the change: the point of M_w, and the moves of the generator's seed and of Γ. -/
structure Shift where (place : Digest) (seed : GeneratorSeed) (gamma : Near)
variable (E) in
/-- toSigner moves the table and its sharing of 0. -/
def toSigner (K : Caps) (name : Published → Digest) :=
  relayed (D := G.X) (sending (Sums.toSigner E K T C name) Sums.Call.isOra any none fun (d : Change) s =>
    (fun W => ((⟨name (d.table s.1.1.toTable).toPublished, seedOf (0, d.seed), d.gamma⟩ : Shift),
      (changed d s.1.1 W, fun j => d.share C 0 j (s.1.2 j)), s.2)) <$> Sums.below (.ora (.inr (place d name s.1.1))))
  (onBelow Sums.Call.isOra) any (Prod.map blank id) id fun (b : Bodies) s => (s.1, (fill b s.2.1.1, s.2.1.2), s.2.2)

/-! ## The solvers on the table -/
variable (K : Caps) {Q' : Type} {R : Q' → Type}
/-- The table's A, halves c1 and M as written values, and other at all other points. M_w is not written. -/
def kept (t : Table) (other : (z : Fixed) → Prog Q' R z.Ans) : (z : Fixed) → Prog Q' R z.Ans
  | .wMatrix h => other (.wMatrix h)
  | z => written (fun _ => 0) t other z
/-- The holder and the seed after the change, for the matrix W. -/
def Shift.move (d : Shift) (W : WMatrix) (k : Holder × GeneratorSeed) : Holder × GeneratorSeed :=
  ({ k.1 with Γ := k.1.Γ + d.gamma, wMatrix := W }, k.2 + d.seed)
/-- The real steps with private oracles, where these written values answer first. -/
def planted (k : Table × Holder × GeneratorSeed) : Signer.Code (Two R Top.Ans) Top.Ans Signer.Named Signer.Batch Digest Try Unit :=
  { Signer.planted K (fun _ => 0) k with ora := fun z s => (·, s) <$> match z with
      | .inl z => call (Sum.inr (Sum.inl z))
      | .inr z => kept k.1 (fun z => call (Sum.inr (Sum.inr z))) z }
/-- A solver that plays the ideal signer with planted halves c1. start gives these halves and a value for the holder, and
finish gives the generator's seed and the halves c0 for the choice and the holder with its new Γ. -/
def tabled {τ : Type} (start : Holder → Prog Q' R (Bodies × τ)) (finish : G.X → Holder → τ → PMF (GeneratorSeed × Bodies)) :=
  let L : Layer Published TopReply Signer.Output Unit R Bool := { Signer.tabled K (fun _ => 0) (R := R) (fun _ => pure 0) with
    host := Signer.hosting K (planted K) (·.2.1.pk), last o s := (planted K s.1).forges s.1.2.1.pk o s.2 }
  drawn (I'' := Unit) (late L Signer.Call.isOra any false fun (d : Shift) s =>
      (fun W => (true, (s.1.1, d.move W s.1.2), s.2)) <$> call (Sum.inr (Sum.inr (Fixed.wMatrix d.place))))
    (onBelow Signer.Call.isOra) any (fun _ => do
      let k ← sample holders; let seed ← sample (unif Key); let r ← (start k).via fun x => call (Sum.inl x)
      let t := k.table seed ((r.1.1, 0), r.1.2, 0)
      pure (t.toPublished, r.2, none, (t, k, 0), .start, ()))
    fun (c : G.X) t s => do
      let k := { s.2.1.2.1 with Γ := ← sample (gammas (G.coset c) s.2.1.2.1.s) }; let r ← sample (finish c k t)
      pure (r.2, s.1, (s.2.1.1, k, r.1), s.2.2)
/-- The reduction to ring-LWE under the opening key draws sk and makes the rows under sk itself. The problem's errors are
those of the rows under ok. -/
def toOpening := tabled G K (R := fun _ : Unit => openingRows.R × openingRows.R)
  (fun k => do let S ← sample (partsOf sparseTernary); let a ← sample (unif rowsSk.R); let y ← call ()
               pure ((a, arrangeOk y.1 + payloadOkMoved k.g), S, a, y.2))
  fun c k t => do
    let x := (t.1, ← G.seeds c); let b ← Rows.body { rowsSk with noise := G.noiseSk } t.2.1 x (payloadSk x k.s k.Γ)
    pure (seedOf x, b, arrangeOk t.2.2 + (payloadOkKey x k.s.1 + payloadOkLock k.g))
/-- The reduction to circular security draws the part v of the seed values from rests, and adds the payloads that read no
sk. The rows under ok are uniform. -/
def toCircular (rests : G.X → PMF (Fin 3 → Parts)) := tabled G K (R := fun _ : Unit => circularRows.R × circularRows.R)
  (fun _ => do let y ← call (); let r ← sample (unif (rowsOk.R × rowsOk.R)); pure ((y.1, r.1), y.2, r.2))
  fun c k t => (rests c).map fun v => (seedOf (0, v), t.1 + payloadSk (0, v) k.s k.Γ, t.2)

/-! ## Below the table -/
/-- The coset of Γ, its move, and the new M_w. -/
structure Turn where (coset : Option Coset) (gamma : Near) (wMatrix : WMatrix)
/-- The holder with a new Γ, moved, and the new M_w. -/
def Turn.move (d : Turn) (k : Holder) : PMF Holder :=
  (gammas d.coset k.s).map fun Γ => { k with Γ := Γ + d.gamma, wMatrix := d.wMatrix }
/-- The amount by which the centre of Γ has moved. -/
def Turn.drift (d : Turn) (i : Fin 128) : ℝ := d.coset.elim 0 (·.1 i) + d.gamma.1 i
/-- The table becomes uniform. The layer shows its halves c0 at the choice and keeps the coset. At the change it reads
M_w from its private oracle. -/
def toCore :=
  let L : Layer Published TopReply Signer.Output Signer.Given MidReply Signer.Output :=
    { σ := Table × Option Coset, Z := Fixed, V := Fixed.Ans, ν := Fixed.dist
      first y := (fun x : Key × Rowed => let t := y.table x.1 x.2; (t.toPublished, t, none)) <$> sample (unif _)
      host
        | .ora (.inr z), s => (·, s) <$> kept s.1 (fun z => call (Sum.inr z)) z
        | x, s => (fun r => (r.1, s)) <$> (Signer.toCore fun _ => 0).host x s.1
      last o _ := pure o }
  let M := sending L Signer.Call.isOra any none fun (d : Shift) s =>
    (fun W => ((⟨s.2, d.gamma, W⟩ : Turn), s)) <$> call (Sum.inr (Fixed.wMatrix d.place))
  drawn M (onBelow Signer.Call.isOra) any
    (fun i => (fun y => ({ y.1 with bodiesSk := 0, bodiesOk := 0 }, (y.1.bodiesSk, y.1.bodiesOk), y.2)) <$> M.first i)
    fun (c : G.X) (b : Bodies) s => pure (b, s.1, s.2.1, G.coset c)
def toInner := sending Signer.toInner Signer.Call.isOra any none fun (d : Turn) s => pure (d, s)
/-- The solvers of the generator, the lock and the unlock key draw Γ at the change, and take the new M_w. -/
def toBlocks := late (Signer.toBlocks K) Signer.Call.isOra any false fun (d : Turn) s => (true, ·, s.2) <$> sample (d.move s.1)
def toLast := late (Signer.toLast K) Signer.Call.isOra any false fun (d : Turn) s => (true, ·, s.2) <$> sample (d.move s.1)
def toLock := late (Signer.toLock K) Signer.Call.isOra any false fun (d : Turn) s => (true, ·, s.2) <$> sample (d.move s.1)
def toUnlock [NeZero K.tries] := late (Signer.toUnlock K) Signer.Call.isOra any false
  fun (d : Turn) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1)
/-- The public data with the new M_w, and the vector that stands for the rounding error of Γ, moved. -/
def Turn.plain (d : Turn) (k : Signer.Given × (Fin 128 → ℝ)) : Signer.Given × (Fin 128 → ℝ) :=
  ({ k.1 with wMatrix := d.wMatrix }, fun i => k.2 i + d.drift i)
/-- The key-only forger and the solver for MLWE hold no key. -/
def toForger := late (Signer.toForger K) Signer.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Turn) s => pure (true, d.plain s.1, s.2)
def toKey := late (Signer.toKey K) Signer.Call.isOra any False fun (d : Turn) s => pure (true, d.plain s.1, s.2)
end Graupel.Flat.Tamper
