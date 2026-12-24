import ExactSeeds.Robust.Proof.Base
import ExactSeeds.Robust.Proof.VaultDefs
import ExactSeeds.SlotRuns.Proof.MidDefs
/-! The middle games: parties with simulated accounts, parties over drawn words and entries, and the simulator whose draws at masked
places are calls. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open RobustTools (Wording Tallying Committing Shape holding)
open Shares (Rg Seat Place Wire)
open SlotRuns.Proof (beside)
open scoped ENNReal

namespace Setup
variable (X : Setup) (μ : X.G.Streams)
/-- The calls of a program. -/
abbrev In := (Empty ⊕ X.G.Hash) ⊕ X.G.Ask X.ρ
abbrev In.Ans : X.In → Type := Two (Two (fun _ => Unit) Hash.Ans) fun _ => X.G.Answer X.ρ
abbrev Caller := Prog X.In (In.Ans X)
/-- The values of all wires, and the streams with the hidden parts of `μ`. -/
def vals (m : X.Mem) (st : X.St) : X.Vals := ⟨Shares.Wire.value X.A X.s st.values, μ.mix m.streams⟩
/-- The state behind the parties of the middle games: items and runs, tallies, and the answers on summaries. -/
abbrev Party := (X.St × X.G.tallies.State) × X.G.accounts.veils.Said
/-- A side with the accounts and answers of the simulator. -/
def withAccounts {Q : Type} {R : Q → Type} (oracle : (z : X.G.Hash) → Prog Q R z.Ans)
    (side : X.G.Side X.ρ Q R (X.St × X.G.tallies.State)) : X.G.Side X.ρ Q R X.Party :=
  let sim : X.G.Side X.ρ Q R X.G.Log := simulator X.A X.t (fun _ => pure .refused) oracle
  let keep {α : Type} (d) (p : Prog Q R (α × X.St × X.G.tallies.State)) : Prog Q R (α × X.Party) := (fun r => (r.1, r.2, d)) <$> p
  { rules y x := keep x.2 (side.rules y x.1)
    sends m j u last x := keep x.2 (side.sends m j u last x.1)
    commits m j u y x := keep x.2 (side.commits m j u y x.1)
    reveals j g root x := keep x.2 (side.reveals j g root x.1)
    passes j g E x := keep x.2 (side.passes j g E x.1)
    proves m j st S x := (fun r => (r.1, x)) <$> sim.proves m j st S Log.start
    answers m l y sm x := (fun r => (r.1, x.1, r.2.said)) <$> sim.answers m l y sm { Log.start with said := x.2 } }

/-! ## The parties with simulated accounts -/

def firstFront := front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => call (R := Hash.Ans) z) (fun y => pure (X.H y)) X.pk
  (X.withAccounts (fun z => call z) (parties X.ρ X.cap (fun z => call z) (fun y => pure (X.H y)) X.a X.s μ))
abbrev FirstSt := (X.Mem × X.Party) × X.Tb
/-- The first middle game. -/
def first : (x : X.In) → X.FirstSt → PMF (In.Ans X x × X.FirstSt) := under (ro X.G.uniform) (X.firstFront μ)
def partyStart : X.Party := ((.start (Held.empty _), .start _), fun _ _ _ => none)
def firstStart : X.FirstSt := ((Mem.start _ _, X.partyStart), fun _ => none)

/-! ## The parties over drawn words and entries -/

abbrev words : Wording X.G.H X.Γ.f :=
  { Label := ZMod (2 ^ 16) × X.G.Dg, Pos := (c : Rg) × X.G.Elem c, S := X.G.Sl, R := fun p => p.2.P, pts := fun p => p.2.pts
    slots := fun p => p.2.slots, corrupt := X.C, hidden := holding X.Γ.f X.C }
abbrev entering : Tallying X.G.H X.Γ.f :=
  { Key := X.G.Dg, Blind := X.G.Tag × Fin 4, Rg := Rg, Salt := X.G.Salt, Dg := X.G.Dg, S := X.G.Sl, K := X.G.K
    I := fun _ => Option X.G.Sl, pts := X.G.ptsK, slots := X.G.slotsK, base := 0, corrupt := X.C, hidden := holding X.Γ.f X.C
    least := X.G.least, large := X.G.tallies.large, plain := True }
/-- The streams with the hidden masks of `μ`, and zeros for all other hidden parts. -/
def bare (m : X.Mem) : X.G.Streams := Streams.mix ⟨μ.mask, 0, 0, 0, 0, 0⟩ m.streams
/-- The store of `j` on these streams. -/
def points (m : X.Mem) (st : X.St) (j : X.G.H) : X.G.Store := store (wires (Shares.Wire.value X.A X.s st.values) m.named j) (X.bare μ m) j
variable {X} in
/-- The element is a bare point. -/
def IsBare {c : Rg} (e : X.G.Elem c) : Prop := ∃ x, e = .bare x
def label (u : X.G.Sight) : X.words.Label := ((u.round + 1 : ℕ), u.g)
def frame (u : X.G.Sight) : X.words.Pos → Shape X.G.H X.G.Sl := fun p =>
  if u.Sends X.t p.2 ∧ ¬ IsBare p.2 then ⟨u.O, match p.2 with | .packed _ => .inl (u.zone X.t p.2) | _ => .inr 0⟩ else ⟨∅, .inr 0⟩
/-- The message without the hidden parts of words. -/
def own (m : X.Mem) (st : X.St) (u : X.G.Sight) (j : X.G.H) : X.G.Packet := u.message X.A X.t j (X.points μ m st j)
/-- The entry without hidden words and blinds, and the factors of the hidden blinds. -/
def ownEntry (m : X.Mem) (st : X.St) (u : X.G.Sight) (x : X.G.Test) (j : X.G.H) : X.entering.Own :=
  ⟨u.entry X.A x j (X.points μ m st j),
    fun c i => RobustTools.factor (X.G.slotsK c) u.O X.G.plus (x.tested X.A (X.points μ m st j) u.last c i) j⟩
/-- A call for an entry. -/
structure Enter where (g : X.G.Dg) (j : X.G.H) (a : X.entering.Frame) (d : X.entering.Own)
/-- A drawn entry, and whether it fixes the honest sum. -/
def entries (x : X.Enter) (L : X.entering.Log) : PMF ((X.G.tallies.Entry × Prop) × X.entering.Log) :=
  (Tallying.ideal (.enter x.g x.j x.a x.d) L).map fun r =>
    ((r.1, L.Others x.g x.a.P x.j ∧ (L.goal x.g x.a x.d).Tight x.a.rings), r.2)
abbrev Left := (X.words.Send ⊕ X.Enter) ⊕ X.G.Hash
abbrev Left.Ans : X.Left → Type := Two (Two (fun _ => X.words.Msg) fun _ => X.G.tallies.Entry × Prop) Hash.Ans
def leftCall (z : X.G.Hash) : Prog X.Left (Left.Ans X) z.Ans := call (R := Left.Ans X) (Sum.inr z)
def boxed : X.G.Side X.ρ X.Left (Left.Ans X) X.Party :=
  let code {α : Type} (p : X.G.tallies.Code α) : Prog X.Left (Left.Ans X) α := p.via fun z => X.leftCall (.tally z)
  X.withAccounts X.leftCall
    { parties X.ρ X.cap X.leftCall (fun y => pure (X.H y)) X.a X.s μ with
      sends := fun m j u _ x => do
        let y : X.words.Msg ← call (R := Left.Ans X) (.inl (.inl ⟨X.label u, j, X.frame u, fun p => X.own μ m x.1 u j p.1 p.2⟩))
        pure (fun c e => if IsBare e then X.own μ m x.1 u j c e else y ⟨c, e⟩, x)
      commits := fun m j u y x => if x.2.Open u.g j (u.frame y) then do
          let z : X.G.tallies.Entry × Prop ← call (R := Left.Ans X) (.inl (.inr ⟨u.g, j, u.frame y, X.ownEntry μ m x.1 u y j⟩))
          (fun r => (r.1, x.1, r.2)) <$> code (Committing.State.commitTo { x.2 with tight := update x.2.tight u.g z.2 } u.g j (u.frame y) z.1)
        else pure (none, x)
      passes := fun j g E x => (fun r => (r.1, x.1, r.2)) <$> code (x.2.test g True j E) }
def leftFront := front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) X.leftCall (fun y => pure (X.H y)) X.pk (X.boxed μ)
/-- The logs of words and of entries. -/
abbrev BoxLog := X.words.Log × X.entering.Log
abbrev leftHost := beside (beside (Wording.ideal (G := X.words)) X.entries) (ro X.G.uniform)
abbrev LeftSt := (X.Mem × X.Party) × X.BoxLog × X.Tb
/-- The second middle game. -/
def mid : (x : X.In) → X.LeftSt → PMF (In.Ans X x × X.LeftSt) := under X.leftHost (X.leftFront μ)
def leftStart : X.LeftSt := ((Mem.start _ _, X.partyStart), (.start _, .start), fun _ => none)
variable {X} in
def BoxLog.foul (L : X.BoxLog) : Prop := L.1.foul ∨ L.2.foul

/-! ## The simulator with calls at masked places -/

/-- Fetch, the levels and Open. -/
def Masked : X.G.Spot → Prop | .plain .short (.fetch ..) | .level .. | .opened .. => True | _ => False
/-- A call for the true replies of some places on a view. -/
structure Reveal where (m : X.Mem) (u : X.G.Sight) (S : Fin X.G.most → X.G.Spot → Prop)
abbrev Right := (Robust.Ask X.Γ X.ρ ⊕ X.Reveal) ⊕ X.G.Hash
abbrev Right.Ans : X.Right → Type := Two (Two (fun _ => Robust.Answer X.ρ) fun _ => X.G.Msg) Hash.Ans
def asks (y : Robust.Ask X.Γ X.ρ) : Prog X.Right (Right.Ans X) (Robust.Answer X.ρ) := call (R := Right.Ans X) (.inl (.inl y))
def rightCall (z : X.G.Hash) : Prog X.Right (Right.Ans X) z.Ans := call (R := Right.Ans X) (Sum.inr z)
def revealer : X.G.Side X.ρ X.Right (Right.Ans X) X.G.Log :=
  { simulator X.A X.t X.asks X.rightCall with
    sends := fun m j u last x => do
      let shown ← each X.G.most fun a => x.shows X.t u j X.asks last a
      let S (a : Fin X.G.most) (y : X.G.Spot) := x.Ends X.t u j a y ∧ X.Masked y
      let o : X.G.Msg ← call (R := Right.Ans X) (.inl (.inr ⟨m, u, S⟩))
      let d ← sample (unif X.G.Msg); let d' ← sample (unif X.G.Packet)
      pure (x.forms X.A X.t m u j (truth shown fun a y => if S a y then o a y else d a y) d') }
def rightFront := front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) X.rightCall (fun y => pure (X.H y)) X.pk X.revealer
/-- The ideal engine as a host. -/
def engine (y : Robust.Ask X.Γ X.ρ) (st : X.St) : PMF (Robust.Answer X.ρ × X.St) :=
  LowerBounds.Exact.law (host (Q₀ := Empty) (R₀ := fun _ => Unit) X.Γ X.ρ X.C X.cap (·.elim) (fun y => pure (X.H y)) X.pk
    (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s) (.inr y) st)
/-- The call to the host of masks. Known streams and values come from the state, and the hidden masks are the argument. -/
def showing (y : X.Reveal) (st : X.St) : Show X.G :=
  ⟨fun a => (y.u.seen a).tag, y.S, fun a w =>
    Vals.truth ⟨Shares.Wire.value X.A X.s st.values, Streams.mix ⟨fun x _ => w x, 0, 0, 0, 0, 0⟩ y.m.streams⟩ y.u a⟩
/-- The ideal engine beside a host `vault` of masks. -/
def inner (vault : Show X.G → VaultLog X.G → PMF (X.G.Msg × VaultLog X.G)) : (y : Robust.Ask X.Γ X.ρ ⊕ X.Reveal) →
    X.St × VaultLog X.G → PMF (Two (fun _ => Robust.Answer X.ρ) (fun _ => X.G.Msg) y × X.St × VaultLog X.G)
  | .inl y, s => (X.engine y s.1).map fun r => (r.1, r.2, s.2)
  | .inr y, s => (vault (X.showing y s.1) s.2).map fun r => (r.1, s.1, r.2)
abbrev rightHost := beside (X.inner (vaultReal μ)) (ro X.G.uniform)
abbrev RightSt := (X.Mem × X.G.Log) × (X.St × VaultLog X.G) × X.Tb
/-- The third middle game, with true values at masked places. -/
def shown : (x : X.In) → X.RightSt → PMF (In.Ans X x × X.RightSt) := under (X.rightHost μ) X.rightFront
def rightStart : X.RightSt := ((Mem.start _ _, Log.start), (.start (Held.empty _), .start), fun _ => none)

/-- The digest that an offer drew. -/
def drew : (x : X.In) → In.Ans X x → Option X.G.Dg
  | .inr _, .digest g => some g
  | _, _ => none
/-- A bad step of the second middle game. -/
def Breaks (x : X.In) (s : X.LeftSt) (r : In.Ans X x × X.LeftSt) : Prop :=
  X.Break s.1.1 s.2.2 (X.drew x r.1) r.2.1.1 r.2.2.2 (X.vals μ r.2.1.1 r.2.1.2.1.1)
end Setup
end ExactSeeds.Robust.Proof
