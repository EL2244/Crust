import Stateless.Steps.Proof.Realizes.Claims
import Stateless.Steps.Proof.Realizes.HopTools
/-! # How the table of `ahead` is read from the ideal state

The two tables agree on the oracles, but at the calls that name the salt of a hidden view or chain (`Pub`). Each value under a
hidden key belongs to one *record* of the ideal state, and `Piece` says how the record gives it. A step that touches some records
leaves the pieces of all others as they are (`Tied.step`). -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (replay Extends extends_refl extends_trans replayMono)

variable (P : Setup)
/-- The table of `ahead`, a table of the oracles alone, what the ideal answers keep, and the salts of hidden views and chains. -/
abbrev PTab := Tab (Plain.Reply P)
abbrev CTab := Tab (Call.Reply P)
abbrev Mem := Log P × Kept P
abbrev Salts := (Place × B64) ⊕ B64 → Option Salt
/-- The records of the ideal state. -/
inductive Rec
  | stream (V : B64) | salt (x : Salt) | mac (x : Mac P) | pad (i l : Party) (V : B64) | eta (V : B64)
  | view (y : Place) (V : B64) | proof (VP : B64)
variable {P}
/-- The record of a draw, of a point of the main table and of a cell. -/
def drawRec : Draw P → Rec P
  | .adder _ V => .stream V | .proofOne _ VP => .proof VP | .proofTwo _ VP => .proof VP | .pad i l V => .pad i l V
  | .etaKey _ V => .eta V | .salt k V => .salt (k, V) | .link i l V x => .mac (.link i l V x)
  | .cookie i mu f => .mac (.cookie i mu f) | .directed i l mu f => .mac (.directed i l mu f)
def ptRec : Pt P → Option (Rec P)
  | .pub _ => none | .vp y V => some (.view y V) | .hs VP _ => some (.proof VP) | .u i l V => some (.pad i l V)
  | .zk VP => some (.proof VP) | .vh VP => some (.proof VP) | .tag V => some (.eta V)
def cellRec : Cell P → Rec P | .salt x => .salt x | .mac x => .mac x | .delta V => .eta V

/-! ## The oracles -/
/-- The part of the table of `ahead` that holds the oracles. -/
def pubOf (T : PTab P) : CTab P := fun x => T (.inl x)
/-- The call names the salt of a hidden view or chain. -/
def Covered (N : Salts) (T : Table P) (C : Tab (Cell.Reply P)) (x : Call P) : Prop := ∃ s nm, C (.salt nm) = some s ∧
  ((∃ y V sh, x = .prover y V (some (s, sh)) ∧ N (.inl (y, V)) = some nm) ∨ (∃ VP, x = .start s VP ∧ N (.inr VP) = some nm) ∨
   (∃ h m VP i, x = .chain s h m ∧ T (.hs VP i) = some h ∧ N (.inr VP) = some nm))
theorem hit_of_covered {L : Log P} {T : Table P} {C : Tab (Cell.Reply P)} {x : Call P} (h : Covered L.names T C x)
    (e : T (.pub x) ≠ none) : Hit L T C := by
  obtain ⟨s, nm, hs, ⟨y, V, sh, rfl, h⟩ | ⟨VP, rfl, h⟩ | ⟨h', m, VP, i, rfl, h⟩⟩ := h
  exacts [⟨s, nm, hs, .inl ⟨y, V, sh, e, h⟩⟩, ⟨s, nm, hs, .inr (.inl ⟨VP, e, h⟩)⟩, ⟨s, nm, hs, .inr (.inr ⟨h', m, VP, i, e, h⟩)⟩]
/-- Each name of `N` is one of `N'`. -/
def Salts.Le (N N' : Salts) : Prop := ∀ n nm, N n = some nm → N' n = some nm
theorem Salts.le_update {N : Salts} {n} (h : N n = none) (nm : Salt) : N.Le (update N n (some nm)) := fun m a e => by
  rwa [update_of_ne (by rintro rfl; simp [h] at e)]
theorem Covered.mono {N N' : Salts} {T T' : Table P} {C C' : Tab (Cell.Reply P)} {x : Call P} (h : Covered N T C x)
    (hN : N.Le N') (hT : Extends T T') (hC : Extends C C') : Covered N' T' C' x := by
  obtain ⟨s, nm, hs, ⟨y, V, sh, e, h⟩ | ⟨VP, e, h⟩ | ⟨h', m, VP, i, e, h₁, h⟩⟩ := h
  exacts [⟨s, nm, hC _ _ hs, .inl ⟨y, V, sh, e, hN _ _ h⟩⟩, ⟨s, nm, hC _ _ hs, .inr (.inl ⟨VP, e, hN _ _ h⟩)⟩,
    ⟨s, nm, hC _ _ hs, .inr (.inr ⟨h', m, VP, i, e, hT _ _ h₁, hN _ _ h⟩)⟩]
/-- The oracles agree at the calls that are not covered. -/
def Pub (N : Salts) (U : CTab P) (T : Table P) (C : Tab (Cell.Reply P)) : Prop := ∀ x, ¬ Covered N T C x → U x = T (.pub x)
theorem Pub.more {N N' : Salts} {U U' : CTab P} {T T' : Table P} {C C' : Tab (Cell.Reply P)} (h : Pub N U T C) (hN : N.Le N')
    (hT : Extends T T') (hC : Extends C C') (e : ∀ x, ¬ Covered N' T' C' x → U' x = U x ∧ T' (.pub x) = T (.pub x)) :
    Pub N' U' T' C' := fun x hx => by
  rw [(e x hx).1, (e x hx).2]; exact h x fun c => hx (c.mono hN hT hC)

/-! ## The records -/
section Tied
variable (J : Party) (held : Held P)
/-- An operation as `ahead` runs it. -/
abbrev onPlain (x : Core P) : Prog (Plain P) (Plain.Reply P) (Core.Reply P x) := x.run (along plainRo) (plainDraw J held)
/-- The table fixes a kept proof: the prover's values, and the pair of the verifier that `J` is not. -/
structure Replays (T : PTab P) (VP : B64) (ρ : Proof P) : Prop where
  prove : replay T (onPlain J held (.proveD ρ.k₁ ρ.k₂ ρ.V₀ VP ρ.T₁ ρ.T₂)) = some (ρ.ms, ρ.c)
  first : ¬ ρ.k₁.HeldBy J → replay T (onPlain J held (.first ρ.k₁ VP ρ.c ρ.T₁)) = some ρ.pair
  second : ¬ ρ.k₂.HeldBy J → replay T (onPlain J held (.secondD ρ.k₂ ρ.V₀ VP ρ.ms ρ.T₂)) = some (ρ.pair, ρ.c)
/-- No point of a proof from the view `VP` is drawn. -/
structure Unproved (T : PTab P) (σ : St P) (VP : B64) : Prop where
  one : ∀ k, T (.inr (.proofOne k VP)) = none
  two : ∀ k, T (.inr (.proofTwo k VP)) = none
  zk : σ.2.T (.zk VP) = none
  vh : σ.2.T (.vh VP) = none
  hs : ∀ i, σ.2.T (.hs VP i) = none
  names : σ.1.1.names (.inr VP) = none
/-- How a record gives the values of `ahead`. -/
def Piece (T : PTab P) (σ : St P) : Rec P → Prop
  | .stream V => T (.inr (.adder J V)) = σ.2.S V
  | .salt x => T (.inr (.salt x.1 x.2)) = σ.2.C (.salt x)
  | .mac x => x.read (M := Option) (fun d => T (.inr d)) = σ.2.C (.mac x)
  | .pad i l V => (σ.1.2.chan (i, l, V) = none → σ.2.T (.u i l V) = none ∧ T (.inr (.pad i l V)) = none) ∧
      ∀ b, σ.1.2.chan (i, l, V) = some b → ∃ u, σ.2.T (.u i l V) = some u ∧ T (.inr (.pad i l V)) = some (u - b)
  | .eta V => (σ.1.1.etas V = none → σ.2.T (.tag V) = none ∧ σ.2.C (.delta V) = none ∧ T (.inr (.etaKey J V)) = none) ∧
      ∀ η, σ.1.1.etas V = some η → ∃ t Δ, σ.2.T (.tag V) = some t ∧ σ.2.C (.delta V) = some Δ ∧
        T (.inr (.etaKey J V)) = some (Δ, t - P.mac (Δ, 0) η)
  | .view y V => (σ.1.1.names (.inl (y, V)) = none → σ.1.2.prov (y, V) = none → σ.2.T (.vp y V) = none) ∧
      ∀ nm sh, σ.1.1.names (.inl (y, V)) = some nm → σ.1.2.prov (y, V) = some sh → ∃ s VP, σ.2.C (.salt nm) = some s ∧
        σ.2.T (.vp y V) = some VP ∧ T (.inl (.prover y V (some (s, sh)))) = some VP
  | .proof VP => (σ.1.2.prf VP = none → Unproved T σ VP) ∧ ∀ ρ, σ.1.2.prf VP = some ρ → Replays J held T VP ρ
/-- **The invariant.** -/
structure Tied (T : PTab P) (σ : St P) : Prop where
  pub : Pub σ.1.1.names (pubOf T) σ.2.T σ.2.C
  piece : ∀ r, Piece J held T σ r
variable {J held}
theorem Replays.mono {T T' : PTab P} {VP : B64} {ρ : Proof P} (h : Replays J held T VP ρ) (e : Extends T T') :
    Replays J held T' VP ρ :=
  ⟨replayMono _ _ _ _ e h.prove, fun k => replayMono _ _ _ _ e (h.first k), fun k => replayMono _ _ _ _ e (h.second k)⟩
theorem tied_init : Tied J held (fun _ => none) St.init := by
  refine ⟨fun _ _ => rfl, fun r => ?_⟩
  cases r with
  | mac x => cases x <;> rfl
  | proof VP => exact ⟨fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl⟩, fun _ h => nomatch h⟩
  | pad i l V => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
  | eta V => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => nomatch h⟩
  | view y V => exact ⟨fun _ _ => rfl, fun _ _ h => nomatch h⟩
  | _ => rfl

/-! ## Steps within some records -/
variable (A : Rec P → Prop)
/-- The table of `ahead` grows, and its draws change in the records of `A` alone. -/
structure InPlain (T T' : PTab P) : Prop where
  ext : Extends T T'
  off : ∀ d, ¬ A (drawRec d) → T' (.inr d) = T (.inr d)
/-- The same for the ideal tables. -/
structure InTabs (β β' : Tabs P) : Prop where
  extT : Extends β.T β'.T
  extC : Extends β.C β'.C
  offT : ∀ x r, ptRec x = some r → ¬ A r → β'.T x = β.T x
  offC : ∀ c, ¬ A (cellRec c) → β'.C c = β.C c
  offS : ∀ V, ¬ A (.stream V) → β'.S V = β.S V
/-- The same for what the ideal answers keep. -/
structure InMem (g g' : Mem P) : Prop where
  chan : ∀ i l V, ¬ A (.pad i l V) → g'.2.chan (i, l, V) = g.2.chan (i, l, V)
  etas : ∀ V, ¬ A (.eta V) → g'.1.etas V = g.1.etas V
  view : ∀ y V, ¬ A (.view y V) → g'.1.names (.inl (y, V)) = g.1.names (.inl (y, V)) ∧ g'.2.prov (y, V) = g.2.prov (y, V)
  proof : ∀ VP, ¬ A (.proof VP) → g'.1.names (.inr VP) = g.1.names (.inr VP) ∧ g'.2.prf VP = g.2.prf VP
variable {A}
theorem InPlain.refl (T : PTab P) : InPlain A T T := ⟨extends_refl T, fun _ _ => rfl⟩
theorem InPlain.trans {T T' T'' : PTab P} (a : InPlain A T T') (b : InPlain A T' T'') : InPlain A T T'' :=
  ⟨extends_trans a.ext b.ext, fun d h => (b.off d h).trans (a.off d h)⟩
theorem InPlain.mono {B : Rec P → Prop} {T T' : PTab P} (a : InPlain A T T') (h : ∀ r, A r → B r) : InPlain B T T' :=
  ⟨a.ext, fun d n => a.off d fun e => n (h _ e)⟩
/-- A new draw. -/
theorem InPlain.draw {T : PTab P} {d : Draw P} (h : T (.inr d) = none) (hA : A (drawRec d)) (v : Draw.Reply P d) :
    InPlain A T (put T (.inr d) v) :=
  ⟨extends_put h v, fun _ n => put_ne _ (fun e => n (by cases e; exact hA)) _⟩
/-- A new value of an oracle. -/
theorem InPlain.call {T : PTab P} {x : Call P} (h : T (.inl x) = none) (v : Call.Reply P x) :
    InPlain A T (put T (.inl x) v) := ⟨extends_put h v, fun _ _ => put_ne _ (by simp) _⟩
theorem InTabs.refl (β : Tabs P) : InTabs A β β :=
  ⟨extends_refl _, extends_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem InTabs.trans {β β' β'' : Tabs P} (a : InTabs A β β') (b : InTabs A β' β'') : InTabs A β β'' :=
  ⟨extends_trans a.extT b.extT, extends_trans a.extC b.extC, fun x r e h => (b.offT x r e h).trans (a.offT x r e h),
    fun c h => (b.offC c h).trans (a.offC c h), fun V h => (b.offS V h).trans (a.offS V h)⟩
theorem InTabs.mono {B : Rec P → Prop} {β β' : Tabs P} (a : InTabs A β β') (h : ∀ r, A r → B r) : InTabs B β β' :=
  ⟨a.extT, a.extC, fun x r e n => a.offT x r e fun c => n (h _ c), fun c n => a.offC c fun e => n (h _ e),
    fun V n => a.offS V fun e => n (h _ e)⟩
/-- A new point of the main table, with any mark. -/
theorem InTabs.pt {β : Tabs P} {x : Pt P} (h : β.T x = none) (hA : ∀ r, ptRec x = some r → A r) (v : Pt.Reply P x) (b : Prop) :
    InTabs A β { β with T := put β.T x v, bad := b } :=
  ⟨extends_put h v, extends_refl _, fun _ r e n => put_ne _ (by rintro rfl; exact n (hA r e)) _, fun _ _ => rfl, fun _ _ => rfl⟩
/-- A new mark. -/
theorem InTabs.mark (β : Tabs P) (b : Prop) : InTabs A β { β with bad := b } :=
  ⟨extends_refl _, extends_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
/-- A new cell. -/
theorem InTabs.cell {β : Tabs P} {c : Cell P} (h : β.C c = none) (hA : A (cellRec c)) (v : Cell.Reply P c) :
    InTabs A β { β with C := put β.C c v } :=
  ⟨extends_refl _, extends_put h v, fun _ _ _ _ => rfl, fun _ n => put_ne _ (by rintro rfl; exact n hA) _, fun _ _ => rfl⟩
theorem InMem.refl (g : Mem P) : InMem A g g := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The frame rule.** -/
theorem Piece.frame {T T' : PTab P} {g g' : Mem P} {β β' : Tabs P} (a : InPlain A T T') (b : InTabs A β β') (c : InMem A g g')
    {r : Rec P} (n : ¬ A r) (h : Piece J held T (g, β) r) : Piece J held T' (g', β') r := by
  cases r with
  | stream V => exact (a.off (.adder J V) n).trans (h.trans (b.offS V n).symm)
  | salt x => exact (a.off (.salt x.1 x.2) n).trans (h.trans (b.offC (.salt x) n).symm)
  | mac x =>
    refine Eq.trans ?_ (h.trans (b.offC (.mac x) n).symm)
    cases x
    exacts [a.off (.link ..) n, a.off (.cookie ..) n, a.off (.directed ..) n]
  | pad i l V =>
    simp only [Piece, c.chan i l V n, b.offT (.u i l V) _ rfl n, a.off (.pad i l V) n]
    exact h
  | eta V =>
    simp only [Piece, c.etas V n, b.offT (.tag V) _ rfl n, b.offC (.delta V) n, a.off (.etaKey J V) n]
    exact h
  | view y V =>
    simp only [Piece, (c.view y V n).1, (c.view y V n).2, b.offT (.vp y V) _ rfl n]
    refine ⟨h.1, fun nm sh e e' => ?_⟩
    obtain ⟨s, VP, h₁, h₂, h₃⟩ := h.2 nm sh e e'
    exact ⟨s, VP, b.extC _ _ h₁, h₂, a.ext _ _ h₃⟩
  | proof VP =>
    simp only [Piece, (c.proof VP n).2]
    refine ⟨fun e => ?_, fun ρ e => (h.2 ρ e).mono a.ext⟩
    have u := h.1 e
    exact ⟨fun k => (a.off (.proofOne k VP) n).trans (u.one k), fun k => (a.off (.proofTwo k VP) n).trans (u.two k),
      (b.offT (.zk VP) _ rfl n).trans u.zk, (b.offT (.vh VP) _ rfl n).trans u.vh, fun i => (b.offT (.hs VP i) _ rfl n).trans (u.hs i),
      (c.proof VP n).1.trans u.names⟩
theorem Tied.step {T T' : PTab P} {g g' : Mem P} {β β' : Tabs P} (h : Tied J held T (g, β)) (a : InPlain A T T')
    (b : InTabs A β β') (c : InMem A g g') (hp : Pub g'.1.names (pubOf T') β'.T β'.C)
    (hA : ∀ r, A r → Piece J held T' (g', β') r) : Tied J held T' (g', β') :=
  ⟨hp, fun r => if n : A r then hA r n else (h.piece r).frame a b c n⟩
/-- A step within one record. -/
theorem Tied.one {T T' : PTab P} {g g' : Mem P} {β β' : Tabs P} (h : Tied J held T (g, β)) (r : Rec P) (a : InPlain (· = r) T T')
    (b : InTabs (· = r) β β') (c : InMem (· = r) g g') (hp : Pub g'.1.names (pubOf T') β'.T β'.C)
    (hr : Piece J held T' (g', β') r) : Tied J held T' (g', β') := h.step a b c hp fun _ e => e ▸ hr
end Tied

/-! ## The two simulated proofs -/
/-- What the ideal answers keep after a proof, and after the salt of its chain. -/
def kept (g : Mem P) (VP : B64) (ρ : Proof P) : Mem P := (g.1, { g.2 with prf := update g.2.prf VP (some ρ) })
def salted (g : Mem P) (VP : B64) (nm : Salt) : Mem P := ({ g.1 with names := update g.1.names (.inr VP) (some nm) }, g.2)
/-- **Toward a corrupt second verifier**, the prover on a new stream and the simulator run in step. -/
def TwoTied : Prop := ∀ (P : Setup) (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop) (k₁ k₂ : KeyName) (V₀ VP : B64)
    (T₁ T₂ : Side) (T : PTab P) (g : Mem P) (β : Tabs P), ¬ k₁.HeldBy J → k₂.HeldBy J → Fine T₁ T₂ → Holds T₁ T₂ →
  Tied J held T (g, β) → g.2.prf VP = none →
  Cp (fun r r' => St.Dead (kept g VP r'.1, r'.2) ∨ (r.1 = (r'.1.ms, r'.1.c) ∧ Tied J held r.2 (kept g VP r'.1, r'.2)))
    (lawWith (ro (Plain.law P)) (onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂)) T) (lawWith (base Cl) (simTwo held k₁ k₂ V₀ VP T₁ T₂) β)
/-- **Under a hidden salt**, the prover on a new pad and the simulator run in step. -/
def OneTied : Prop := ∀ (P : Setup) (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop) (k₁ k₂ : KeyName) (V₀ VP : B64)
    (T₁ T₂ : Side) (T : PTab P) (g : Mem P) (β : Tabs P), k₁.HeldBy J → ¬ k₂.HeldBy J → Fine T₁ T₂ → Holds T₁ T₂ →
  Tied J held T (g, β) → g.2.prf VP = none →
  Cp (fun r r' => St.Dead (kept (salted g VP (k₂, V₀)) VP r'.1, r'.2) ∨
      (r.1 = (r'.1.ms, r'.1.c) ∧ Tied J held r.2 (kept (salted g VP (k₂, V₀)) VP r'.1, r'.2)))
    (lawWith (ro (Plain.law P)) (onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂)) T) (lawWith (base Cl) (simOne held k₁ k₂ V₀ VP T₁ T₂) β)
end Stateless.Steps.Ops.Hop
