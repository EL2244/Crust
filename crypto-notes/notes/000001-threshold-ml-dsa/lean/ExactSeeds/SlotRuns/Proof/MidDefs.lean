import ExactSeeds.SlotRuns.Proof.Base
import ExactSeeds.SlotRuns.Proof.BoxDefs
import ExactSeeds.SlotRuns.Proof.VaultDefs
/-! The two middle games: the parties over the host of pads, and the simulator whose draws at masked places are calls. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open scoped ENNReal

/-- Two hosts side by side. -/
def beside {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → τ → PMF (R' x × τ)) :
    (x : Q ⊕ Q') → σ × τ → PMF (Two R R' x × σ × τ)
  | .inl x, s => (h x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => (h' x s.2).map fun r => (r.1, s.1, r.2)

namespace Setup
variable (X : Setup) (μ : X.G.Streams)
/-- The calls of a program. -/
abbrev In := (Empty ⊕ X.G.Hash) ⊕ X.G.Ask X.ρ
abbrev In.Ans : X.In → Type := Two (Two (fun _ => Unit) Hash.Ans) fun _ => X.G.Answer X.ρ
abbrev Caller := Prog X.In (In.Ans X)
/-- The values of all wires, and the streams with the hidden masks of `μ`. -/
def vals (m : X.Mem) (st : X.St) : X.Vals := ⟨Wire.value X.A X.s st.values, μ.mix X.C m.streams⟩

/-! ## The parties over the host of pads -/

/-- The streams with the hidden masks of `μ`, and zeros for hidden pads, blinds, MACs and covers. -/
def bare (m : X.Mem) : X.G.Streams := Streams.mix X.C ⟨μ.mask, 0, 0, 0, 0, 0⟩ m.streams
def points (m : X.Mem) (st : X.St) (j : X.G.H) : X.G.Wires := wires (Wire.value X.A X.s st.values) m.named (some j)
def frame (u : X.G.Sight) : Frame X.G :=
  ⟨(u.round + 1 : ℕ), fun a y => if y.Packed then ∅ else u.senders X.t a y, u.req.O, u.Tests X.t,
    ((u.check X.t).map fun y => ((u.seen y.2).tag, position y.1)).getD (Classical.arbitrary _),
    fun c n => (u.bundle X.t c n).Nonempty⟩
def own (m : X.Mem) (st : X.St) (u : X.G.Sight) (j : X.G.H) : Own X.G where
  t := (message X.A X.t (X.points m st j) (X.bare μ m) u j).1
  b v := toward X.A X.t (X.points m st j) (X.bare μ m) u v j
  κ c i := ((u.check X.t).map fun y => ∑ n, (X.G.ptsK c).weight (X.G.slotK c n) u.req.O j *
    ((if j ∈ X.G.plus.1 then 0 else (X.G.ptsK c).phi (X.G.slotK c n) X.G.plus.1 ((X.G.ptsK c).x j)) * (u.seen y.2).tested X.A
      (hand (X.points m st j) (X.bare μ m) (u.seen y.2).tag (some j)) u.one y.1 u.last c i n)).getD 0
  p := packet X.A X.t (X.points m st j) (X.bare μ m) u j
abbrev Left := BoxCall X.G ⊕ X.G.Hash
abbrev Left.Ans : X.Left → Type := Two BoxCall.Ans Hash.Ans
def box (x : BoxCall X.G) : Prog X.Left (Left.Ans X) x.Ans := call (R := Left.Ans X) (Sum.inl x)
def boxed : X.G.Side X.ρ X.Left (Left.Ans X) X.St where
  rules := memory X.ρ X.C X.cap (fun y => pure (X.H y)) X.a X.s
  macs m i u st := (fun y => (fun v => if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then (if v ∈ X.C then m.streams.mac u.g i v else y v)
    else 0, st)) <$> X.box (.mac u.g i (if i ∈ u.req.S then u.req.O.erase i \ X.C else ∅))
  admits m i u y st := (·, st) <$> X.box (.admit u.g i (u.req.S.erase i \ X.C) (y - ∑ j ∈ u.req.S.erase i ∩ X.C, m.streams.mac u.g j i))
  passes m i u y st := (·, st) <$> X.box (.test u.g i (X.frame u) (X.own μ m st u i) y)
  sends m j u _ st := (·, st) <$> X.box (.send u.g j (X.frame u) (X.own μ m st u j))
def leftFront := front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => call (R := Left.Ans X) (Sum.inr z))
  (fun y => pure (X.H y)) X.pk (X.boxed μ)
abbrev LeftSt := (X.Mem × X.St) × BoxLog X.G × X.Tb
/-- The first middle game. -/
def mid : (x : X.In) → X.LeftSt → PMF (In.Ans X x × X.LeftSt) := under (beside (boxIdeal X.C) (ro X.G.uniform)) (X.leftFront μ)
def leftStart : X.LeftSt := ((Mem.start _ _, .start (Held.empty _)), .start, fun _ => none)

/-! ## The simulator with calls at masked places -/

/-- Fetch, the levels and Open. -/
def Masked : X.G.Spot → Prop | .plain .short (.fetch ..) | .level .. | .opened .. => True | _ => False
/-- A call for the true replies of some places on a view. -/
structure Reveal where (m : X.Mem) (u : X.G.Sight) (S : Fin X.G.most → X.G.Spot → Prop)
abbrev Right := (Protocol.Ask X.Γ.N X.ρ ⊕ X.Reveal) ⊕ X.G.Hash
abbrev Right.Ans : X.Right → Type := Two (Two (fun _ => Protocol.Answer X.ρ) fun _ => X.G.Msg) Hash.Ans
def asks (y : Protocol.Ask X.Γ.N X.ρ) : Prog X.Right (Right.Ans X) (Protocol.Answer X.ρ) := call (R := Right.Ans X) (.inl (.inl y))
def revealer : X.G.Side X.ρ X.Right (Right.Ans X) X.G.Log :=
  { simulator X.C X.A X.t X.asks with
    sends := fun m j u last x => do
      let shown ← each X.G.most fun a => shows X.C X.t x u X.asks j last a
      let S (a : Fin X.G.most) (y : X.G.Spot) := x.Ends X.C X.t u j a y ∧ X.Masked y
      let o : X.G.Msg ← call (R := Right.Ans X) (.inl (.inr ⟨m, u, S⟩))
      let d ← sample (unif X.G.Msg); let d' ← sample (unif X.G.Msg); let d'' ← sample (unif (X.G.H → X.G.Ver))
      let d₃ ← sample (unif X.G.Packet)
      pure (forms X.C X.A X.t m x u j (fun a => truth (shown a) fun y => if S a y then o a y else d a y) d' d'' d₃) }
def rightFront := front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => call (R := Right.Ans X) (Sum.inr z))
  (fun y => pure (X.H y)) X.pk X.revealer
/-- The ideal engine as a host. -/
def engine (y : Protocol.Ask X.Γ.N X.ρ) (st : X.St) : PMF (Protocol.Answer X.ρ × X.St) :=
  LowerBounds.Exact.law (Protocol.host (Q₀ := Empty) (R₀ := fun _ => Unit) X.Γ X.ρ X.C X.cap (·.elim) (fun y => pure (X.H y)) X.pk
    (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s) (.inr y) st)
/-- The call to the host of masks. Known streams and values come from the state, and the hidden masks under the label are the argument. -/
def showing (y : X.Reveal) (st : X.St) : Show X.G :=
  ⟨fun a => (y.u.seen a).tag, y.S, fun a w =>
    Vals.truth ⟨Wire.value X.A X.s st.values, Streams.mix X.C ⟨fun _ _ => w, 0, 0, 0, 0, 0⟩ y.m.streams⟩ (y.u.seen a) y.u.one⟩
/-- The ideal engine beside a host `vault` of masks. -/
def inner (vault : Show X.G → VaultLog X.G → PMF (X.G.Msg × VaultLog X.G)) : (y : Protocol.Ask X.Γ.N X.ρ ⊕ X.Reveal) →
    X.St × VaultLog X.G → PMF (Two (fun _ => Protocol.Answer X.ρ) (fun _ => X.G.Msg) y × X.St × VaultLog X.G)
  | .inl y, s => (X.engine y s.1).map fun r => (r.1, r.2, s.2)
  | .inr y, s => (vault (X.showing y s.1) s.2).map fun r => (r.1, s.1, r.2)
abbrev RightSt := (X.Mem × X.G.Log) × (X.St × VaultLog X.G) × X.Tb
/-- The second middle game, with true values at masked places. -/
def shown : (x : X.In) → X.RightSt → PMF (In.Ans X x × X.RightSt) :=
  under (beside (X.inner (vaultReal μ)) (ro X.G.uniform)) X.rightFront
def rightStart : X.RightSt := ((Mem.start _ _, Log.start _), (.start (Held.empty _), .start), fun _ => none)

/-- The digest that an offer drew. -/
def drew : (x : X.In) → In.Ans X x → Option X.G.Dg
  | .inr _, .digest g => some g
  | _, _ => none
/-- A bad step of the first middle game. -/
def Breaks (x : X.In) (s : X.LeftSt) (r : In.Ans X x × X.LeftSt) : Prop :=
  X.Break s.1.1 s.2.2 (X.drew x r.1) r.2.1.1 r.2.2.2 (X.vals μ r.2.1.1 r.2.1.2)
end Setup
end ExactSeeds.SlotRuns.Proof
