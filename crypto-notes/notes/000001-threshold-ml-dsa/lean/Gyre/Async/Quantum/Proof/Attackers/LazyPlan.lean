import Gyre.Async.Proof.Keys.LuckSize
import Gyre.Async.Quantum.Proof.Attackers.SimReal
import Gyre.Async.Quantum.Proof.Lemmas.Reads
import Gyre.Async.Quantum.Statement.Reads
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Tools.Prog
open Gyre.Async.Game Gyre.Async.Hashed Gyre.Async.Rule Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical

variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
abbrev C (L : Type) [Field L] [Algebra Fq L] := Ctx Fq (V L) ℕ
def tab (c d : C L) : C L :=
  { c with
    strm := d.strm, colW := d.colW, coefW := d.coefW, masked := d.masked, forms := d.forms, digestW := d.digestW
    chkMasked := d.chkMasked, chkForms := d.chkForms, weight := d.weight, mulMasked := d.mulMasked
    mulForms := d.mulForms, pad := d.pad }
structure Sized (c : C L) (u w : ℕ) (s : Sd L) : Prop where
  (n : s.n ≤ 128) (f : s.f ≤ 63) (layout : ∀ prev, (c.layout s prev).length < u)
  (step : ∀ pub st pt, c.modeOn .none s pub st = .mul → (c.stepVals .none s pub st pt).length ≤ w)
structure Rds (ok : Sd L → Prop) (c : C L) (μ₀ μ : ℕ) (o : ((i : ι) → X i) → C L) : Prop where
  strm : ∀ s b i h κ v, Rd 1 fun t => (o t).strm s b i h κ v
  pad : ∀ q s j r k, Rd 2 fun t => (o t).pad q s j r k
  colW : ∀ s i prev N ro, Rd μ₀ fun t => (o t).colW s i prev N ro
  coefW : ∀ s i prev N ro, Rd μ₀ fun t => (o t).coefW s i prev N ro
  digestW : ∀ dg, Rd μ₀ fun t => (o t).digestW dg
  weight : ∀ s ds st j hs, Rd μ₀ fun t => (o t).weight s ds st j hs
  masked : ∀ s i prev N ro x, ok s → Rd μ₀ fun t => (o t).masked s i prev N ro x
  forms : ∀ s i prev N ro ms e, ok s → N.length ≤ 128 →
    Rd (if c.honest s i then μ else μ₀) fun t => (o t).forms s i prev N ro ms e
  chkMasked : ∀ s η pub st j dg v x, ok s → Rd μ₀ fun t => (o t).chkMasked s η pub st j dg v x
  chkForms : ∀ s η pub st j pf e, ok s → Rd μ₀ fun t => (o t).chkForms s η pub st j pf e
  mulMasked : ∀ s ys pub st j hs ts x, ok s → Rd μ₀ fun t => (o t).mulMasked s ys pub st j hs ts x
  mulForms : ∀ s ys pub st j pf e, ok s → Rd μ₀ fun t => (o t).mulForms s ys pub st j pf e
  maskedDealt : ∀ t s i prev N ro (x y : Val → V L), (∀ v ∈ .mask 60 :: c.layout s prev, x v = y v) →
    (o t).masked s i prev N ro x = (o t).masked s i prev N ro y
  formsDealt : ∀ t s i prev N ro ms e (x y : Val → V L), (∀ v ∈ .mask 60 :: c.layout s prev, x v = y v) →
    ((o t).forms s i prev N ro ms e).lin x = ((o t).forms s i prev N ro ms e).lin y
structure Held (ok : Sd L → Prop) (x : Proc ℕ (V L)) : Prop where
  (joined : ∀ s y, x.joinedAt s = some y → ok s) (decoded : ∀ s v, x.decodedAt s = some v → v.length ≤ 3)
  (dealt : ∀ s keys H, .dealt s keys H ∈ x.mem → ok s ∧ H.N.length ≤ 63)
  (made : ∀ s l H key item, .made s l (.deal H key item) ∈ x.mem → ok s)
variable (L)
def OnFamilies (P : {ι : Type} → {X : ι → Type} → (Sd L → Prop) → C L → (((i : ι) → X i) → C L) → (u w μ₀ μ : ℕ) → Prop) :
    Prop := ∀ (ι : Type) (X : ι → Type) ok c (o : ((i : ι) → X i) → C L) u w μ₀ μ,
  Rds ok c μ₀ μ o → (∀ s, ok s → Sized c u w s) → 1 ≤ μ₀ → μ₀ ≤ μ → P ok c o u w μ₀ μ

def Dealing : Prop := OnFamilies L fun ok c o u _ μ₀ μ => ∀ au x a, Held ok x →
  Rd (256 * u + 4 * μ + 512 * μ₀) fun t => (tab c (o t)).actDealing .none au x a
def Mine : Prop := OnFamilies L fun ok c o u _ μ₀ _ => ∀ x s, ok s →
  Rd (2 ^ 14 * (5 * u + 16 * μ₀)) fun t => Game.mine (tab c (o t)) x s

def flags (b : Local ℕ (V L)) : Faults := if b matches .join _ then .only .joinAnyShare else .none
def Others : Prop := OnFamilies L fun ok c o _ w μ₀ _ => ∀ au x pid b ℓ, Held ok x → ¬ b matches .deal _ → short ℓ (.loc pid b) →
  Rd (2 ^ 14 * w + 256 * μ₀ + 6 + 2 * ℓ) (fun t => (tab c (o t)).act (flags L b) au x b) ∧
  ∀ s st, b = .arith (.toKings s st) ∨ b = .arith (.showPts s st) → Rd 0 fun t => (tab c (o t)).act .none au x b
variable {L} in
structure RdD (D : ((i : ι) → X i) → Digs ℕ (V L)) : Prop where
  (leaf : ∀ z d, Rd 1 fun t => (D t).leaf z d) (list : ∀ z, Rd 1 fun t => (D t).list z)
  (node : ∀ a b, Rd 1 fun t => (D t).node a b) (vec : ∀ s st j k e, Rd 1 fun t => (D t).vec s st j k e)
def RealMul : Prop := OnFamilies L fun ok c o _ _ μ₀ _ => ∀ D, RdD D → ∀ x s st, Held ok x →
  (∀ salts, Rd (128 + 2 * μ₀) fun t => mulSend (D t) (tab c (o t)) x s st salts) ∧
  ∀ js m, Rd (128 * (1 + μ₀)) fun t => mulKing (D t) (tab c (o t)) x s st js m

variable {L}
def Ranged (p : Game.Setup L) (s : Sd L) : Prop := Coupling.Luck.Ranges p s ∧ s.n ≤ 128
def Moved (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (z : Circ Fq (V L) ℕ) : Prop :=
  z = p.circuit u H ∨ ∃ (m : Rec L) (c : C L) (s y a b : _), c.circ = p.circuit u H ∧ z = m.circ u c s y a b
def Flat {Y β : Type} (τ : ((i : ι) → X i) → Y → β) : Prop := ∀ y, Rd 1 fun t => τ t y
variable (L)
def Fields : Prop := ∀ (p : Game.Setup L) u H z, p.Ok → Moved p u H z → let c := p.own u 0 0 0 0 z
  (∀ s, Ranged p s → Sized c (2 ^ 34) (2 ^ 23) s) ∧ ∀ (ι : Type) (X : ι → Type) τ τ' π, Flat (X := X) τ → Flat τ' → Flat π →
    (∀ υ, Flat υ → let o t := p.own u (τ t) (τ' t) (υ t) (π t) z
      (∀ t, o t = tab c (o t)) ∧ Rds (Ranged p) c 64 (2 ^ 41) o) ∧
    ∀ h h' σ, Flat h → Flat h' → let o t := Hashed.own p u (h t) (τ t) (τ' t) (π t) σ z
      (∀ t, o t = tab c (o t)) ∧ Rds (Ranged p) c (2 ^ 11) (2 ^ 43) o ∧ RdD fun t => digs p (h t) (h' t)

variable {L} in
def sees : Fact ℕ (V L) → Option (Sd L) | .dealt s .. | .made s _ (.deal ..) => some s | _ => none
def Kept : Prop := ∀ (p : Game.Setup L), p.Ok → ∃ I : State ℕ (V L) → Prop, I .init ∧
  (∀ σ, I σ → ∀ x ∈ σ.procs, Held (Ranged p) x) ∧ ∀ u H σ σ' m a τ τ' ς π, I σ →
    (∃ υ, p.move τ ς (p.play u H τ τ' υ π m) a σ = some σ') ∨
      (∃ h h' way, move p τ ς (play p u H h h' τ τ' π m way) a σ = some σ') →
    I σ' ∧ ∃ new : List (Fact ℕ (V L) × Option (ℕ × Share (V L))), new.length ≤ 129 ∧
      new.countP (·.1 matches .dealt ..) ≤ 1 ∧ (¬ a matches .loc _ (.deal _) → new = []) ∧
      ∀ x' ∈ σ'.procs, ∀ y ∈ x'.mem, ∀ s, sees y = some s → (y, x'.joinedAt s) ∈ new ∨
        ∃ x ∈ σ.procs, y ∈ x.mem ∧ x.joinedAt s = x'.joinedAt s

def RealDealing : Prop := OnFamilies L fun ok c o u _ μ₀ μ => ∀ D, RdD D → ∀ au x way a, Held ok x →
  Rd (256 * u + 4 * μ + 512 * μ₀ + 2 ^ 18) fun t => dealing (D t) (tab c (o t)) au x way a

variable [Fintype L]
def AboveIdeal : Prop := ∀ (p : Game.Setup L) H S u a ℓ, p.Ok → ∀ sim ∈ [p.sim H S, Strong.marker p H S],
  Above (Ideal.kept p S a) Rule.oracle (· matches .hash _) 1 ((1792 + p.NC) * a) ((2 ^ 53 + 4 * ℓ) * a)
    (Brief L Rule.oracle (oldAct L) a ℓ) (fun 𝒜 u => ofCoins (𝒜 u)) fun 𝒜 => ofCoins (sim (Digests.wrap p 𝒜) u)
def AboveReal : Prop := ∀ (p : Game.Setup L) H S u a ℓ, p.Ok →
  Above (Real.kept S a) Hashed.oracle (· matches .hash _) 1 ((1792 + p.NC) * a) ((2 ^ 47 + 4 * ℓ) * a)
    (Brief L Hashed.oracle (realAct L) a ℓ) (fun 𝒜 u => ofCoins (𝒜 u)) fun 𝒜 => ofCoins (sim p H S 𝒜 u)
end Gyre.Async.Quantum.Lazy
