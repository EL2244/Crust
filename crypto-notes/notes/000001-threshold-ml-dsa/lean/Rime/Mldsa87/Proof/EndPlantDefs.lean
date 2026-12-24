import Rime.Mldsa87.Proof.EndPlantCells
import Rime.Mldsa87.Proof.EndPlantEngine
import Rime.Mldsa87.Proof.ToolSpec
open Rime.Constants Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

abbrev Pt (ρ : Row) := Dig × Vec 8 (ZMod 16)
def ptB (x : Pt ρ) : Bytes := x.1.bytes ++ w1Encode x.2
def pointOf (y : Bytes) : Option (Pt ρ) := if h : ∃ x : Pt ρ, ptB x = y then some h.choose else none
abbrev Tag (ρ : Row) (T : ℕ) := Whole × Fin T × Data ρ
abbrev Ent (ρ : Row) := (Fin ρ.K → Digits ρ × Offsets) × Coins ρ
def spotAt (d : Data ρ) (mu : Dig) (e : Ent ρ) (y : Bytes) : Option (Fin ρ.K) :=
  spot d e.2 (pointsOf d mu (fun k => (e.1 k).2) (fun k => (e.1 k).1)) y
def claimOf (ω : Whole) (tk : Fin T) (d : Data ρ) (x : Pt ρ) (e : Ent ρ) : Option (Fin ρ.K) :=
  if Lat.Good ρ.V d.A ∧ Named tk x.1 (ω.1 (head x.1)) then spotAt d x.1 e (ptB x) else none
abbrev PCall (ρ : Row) (T : ℕ) := Plant.Call (Tag ρ T) (Pt ρ) Dig (Ent ρ) (Fin ρ.K)
abbrev PReply (ρ : Row) (T : ℕ) := Plant.Call.Reply (T := Tag ρ T) (X := Pt ρ) (C := Dig) (E := Ent ρ) (K := Fin ρ.K) Out

inductive PQ (ρ : Row) (T : ℕ) | ask (x : Pt ρ) | read (t : Tag ρ T) (c : Dig) | side (y : Bytes)
abbrev PQ.Rep : PQ ρ T → Type | .ask _ => Out | .read .. => Option (Ent ρ) | .side _ => Out
abbrev PProg (ρ : Row) (T : ℕ) := Prog (PQ ρ T) PQ.Rep
def pEntry (ω : Whole) (tk : Fin T) (d : Data ρ) (mu : Dig) : PProg ρ T (Ent ρ) :=
  (fun o => o.getD (Classical.arbitrary _)) <$> (Common.call (PQ.read (ω, tk, d) mu) : PProg ρ T (Option (Ent ρ)))
def plantSrc (ω : Whole) : Src ρ T (PQ ρ T) PQ.Rep where
  γ h := pure (ω.1 h)
  read _ y := if y.length = 64 then pure (ω.2 (toB64 y)) else
    (pointOf y).elim (Common.call (PQ.side y) : PProg ρ T Out) fun x => (Common.call (PQ.ask x) : PProg ρ T Out)
  hit s y := if y.length = 1088 then (named ω.1 s (toDig y)).elim (pure false) fun a =>
      if Lat.Good ρ.V a.2.A then (fun e => decide (spotAt a.2 (toDig y) e y ≠ none)) <$> pEntry ω a.1 a.2 (toDig y)
      else pure false
    else pure false
  u d tk mu := (fun e k => (e.1 k).1) <$> pEntry ω tk d mu
  offs d tk mu := (fun e k => (e.1 k).2) <$> pEntry ω tk d mu
  coins d tk mu := (·.2) <$> pEntry ω tk d mu
  halt _ _ _ l := (fun f => decide (l ∧ ∃ k, f k)) <$> sample (each ρ.K fun _ => coin O.φ)
  sums d tk mu p := pEntry ω tk d mu >>= fun e => sample (lateSums O d (fun k => (e.1 k).1) p)
  opens _ _ := pure ()
  stops := True
def pVia : (y : PQ ρ T) → Prog (PCall ρ T ⊕ Bytes) (Two (PReply ρ T) fun _ => Out) (y.Rep)
  | .ask x => Common.call (Sum.inl (Plant.Call.ask x) : PCall ρ T ⊕ Bytes)
  | .read t c => Common.call (Sum.inl (Plant.Call.read t c) : PCall ρ T ⊕ Bytes)
  | .side y => Common.call (Sum.inr y : PCall ρ T ⊕ Bytes)
variable (T) in
def startOf {Q : Type} {R : Q → Type} (real guard : Bool) : Prog Q R ((Key × Mat) × Whole × State ρ T) := do
  let ω ← sample (unif Whole); let i ← sample (unif (Key × Mat))
  let t ← sample (if real then ρ.dist.exact.map (image i.2) else unif _)
  pure (i, ω, blank i.1 i.2 (fun _ => t) (guard && decide (¬ Lat.Good ρ.V i.2)))
variable (T) in
def toPlant (real guard : Bool) (w : Win) :
    Layer (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) Unit (PReply ρ T) Bool where
  σ := Whole × State ρ T
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first _ := startOf T real guard
  host
    | .plant tk a, s => match s.2.dealt, s.2.plant O tk a with
      | some t, (true, s') => (fun _ => (true, (s.1, s'))) <$>
          Common.call (Sum.inl (Plant.Call.open (s.1, tk, ⟨s.2.A, t.1, a⟩) (claimOf s.1 tk ⟨s.2.A, t.1, a⟩)) : PCall ρ T ⊕ Bytes)
      | _, r => pure (r.1, (s.1, r.2))
    | x, s => (fun r => (r.1, (s.1, r.2))) <$> (engine O (plantSrc O s.1) x s.2).via pVia
  last o s := (close (plantSrc O s.1) w o s.2).via pVia

def chalW (ω : Whole) (d : Data ρ) (c : Coins ρ) (o : Fin ρ.K → Out) (k : Fin ρ.K) : Option Challenge :=
  chal d (fun y => ω.2 (toB64 y)) c o k
def Fit (d : Data ρ) : Prop :=
  Lat.Good ρ.V d.A ∧ d.a.fits ∧ d.a.lead ∈ d.a.H ∧ #d.a.H ≤ ρ.t ∧ ∀ k, O.serves (d.a.d k)
abbrev EntV (ρ : Row) := Mixes ρ × (Fin ρ.K → Offsets) × Coins ρ × (Fin ρ.K → Out) × (Fin ρ.K → Option (Option Pair))
def openLaw (a : Place ρ T) : PMF (EntV ρ) :=
  (unif (Fin ρ.K → Digits ρ × Offsets)).bind fun s => (unif (Coins ρ)).bind fun c => (unif (Fin ρ.K → Out)).bind fun o =>
    (unif (Fin ρ.K → Cn)).map fun r => let d := a.2.1
      let op (k : Fin ρ.K) := (chalW a.1 d c o k).map fun ch => O.sum d.A #d.a.H ch d.a.e (d.offset k ch) (d.a.d k) (r k)
      (fun k => (op k).elim (s k).1 (·.1), fun k => (s k).2, c, o, fun k => (op k).map (·.2))
def lateLaw (a : Place ρ T) : PMF (EntV ρ) :=
  (unif (Fin ρ.K → Digits ρ × Offsets)).bind fun s => (unif (Coins ρ)).bind fun c => (unif (Fin ρ.K → Out)).bind fun o =>
    (each ρ.K fun _ => coin O.φ).bind fun fl => let d := a.2.1
      (each ρ.K fun k => (chalW a.1 d c o k).elim (pure 0) fun ch => d.law O k (s k).1 ch).map fun Z =>
        (fun k => (s k).1, fun k => (s k).2, c, o, fun k => (chalW a.1 d c o k).map fun _ => if fl k then none else some (Z k))
def entLaw (b : Bool) (a : Place ρ T) : PMF (EntV ρ) := if b ∧ Fit O a.2.1 then lateLaw O a else openLaw O a
def keptZ (d : Data ρ) (fz : Fin ρ.K → Option (Option Pair)) (p : Fin ρ.K → Option Pick) : PMF (Fin ρ.K → Option (Vec 7 Fq)) :=
  each ρ.K fun k => (p k).elim (pure none) fun y => (fun Z => some (value d y.c Z)) <$> pure ((fz k).join.getD 0)
abbrev EQ (ρ : Row) (T : ℕ) := Place ρ T ⊕ Bytes
abbrev EProg (ρ : Row) (T : ℕ) := Prog (EQ ρ T) (Two (fun _ : Place ρ T => EntV ρ) fun _ : Bytes => Out)
def eEntry (ω : Whole) (tk : Fin T) (d : Data ρ) (mu : Dig) : EProg ρ T (EntV ρ) := Common.call (Sum.inl (ω, d, tk, mu) : EQ ρ T)
def eSide (y : Bytes) : EProg ρ T Out := Common.call (Sum.inr y : EQ ρ T)
def spotE (d : Data ρ) (mu : Dig) (e : EntV ρ) (y : Bytes) : Option (Fin ρ.K) := spot d e.2.2.1 (pointsOf d mu e.2.1 e.1) y
def entSrc (ω : Whole) : Src ρ T (EQ ρ T) (Two (fun _ : Place ρ T => EntV ρ) fun _ : Bytes => Out) where
  γ h := pure (ω.1 h)
  read s y := if y.length = 64 then pure (ω.2 (toB64 y)) else if y.length = 1088 then
      (named ω.1 s (toDig y)).elim (eSide y) fun a => eEntry ω a.1 a.2 (toDig y) >>= fun e =>
        (spotE a.2 (toDig y) e y).elim (eSide y) fun k => pure (e.2.2.2.1 k)
    else eSide y
  hit s y := if y.length = 1088 then (named ω.1 s (toDig y)).elim (pure false) fun a =>
      (fun e => decide (spotE a.2 (toDig y) e y ≠ none)) <$> eEntry ω a.1 a.2 (toDig y)
    else pure false
  u d tk mu := (·.1) <$> eEntry ω tk d mu
  offs d tk mu := (·.2.1) <$> eEntry ω tk d mu
  coins d tk mu := (·.2.2.1) <$> eEntry ω tk d mu
  halt d tk mu l := eEntry ω tk d mu >>= fun e =>
    (fun fail => decide (l ∧ ∃ k, (e.2.2.2.2 k).elim (fail k) Option.isNone)) <$> sample (each ρ.K fun _ => coin O.φ)
  sums d tk mu p := eEntry ω tk d mu >>= fun e => sample (keptZ d e.2.2.2.2 p)
  opens _ _ := pure ()
  stops := True
variable (T) in
def toEntries (real guard : Bool) (w : Win) :
    Layer (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) Unit (fun _ : Place ρ T => EntV ρ) Bool where
  σ := Whole × State ρ T
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first _ := startOf T real guard
  host x s := (fun r => (r.1, (s.1, r.2))) <$> engine O (entSrc O s.1) x s.2
  last o s := close (entSrc O s.1) w o s.2
def entRoute (b : Bool) (a : Place ρ T) : Y ρ T Cn (EntV ρ) := do
  let s ← deep (.seed a); let c ← deep (.coins a); let o ← each ρ.K fun k => deep (.own a k); let d := a.2.1
  if b ∧ Fit O d then do
    let fl ← deep (.fail a)
    let Z ← each ρ.K fun k => (chalW a.1 d c o k).elim (pure 0) fun ch => deep (.zed a k (s k).1 ch)
    pure (fun k => (s k).1, fun k => (s k).2, c, o, fun k => (chalW a.1 d c o k).map fun _ => if fl k then none else some (Z k))
  else do
    let r ← deep (.dice a)
    let op (k : Fin ρ.K) := (chalW a.1 d c o k).map fun ch => O.sum d.A #d.a.H ch d.a.e (d.offset k ch) (d.a.d k) (r k)
    pure (fun k => (op k).elim (s k).1 (·.1), fun k => (s k).2, c, o, fun k => (op k).map (·.2))
end Rime.Mldsa87.Ideal
