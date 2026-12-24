import Refine.GyreHelpedBatch.Statement.Engine
/-! # A passed batch is true

Honest helpers follow the specification of `Statement/Engine`, one process for each helper, each on any messages of its own. Let
no echo be false, no two inputs of the digest clash and no coin be bad. Then once one honest helper has passed, the plan of every
honest helper has reached its last echo under one name (the helper may have stopped since), with points of the outputs of the
circuit run in the clear. The bad coins are fixed by the helpers' sharings alone, before the oracles and the messages.

The three events are premises, and no theorem bounds their chance in this form. `Statement/Play/Oracle` pays for such events in its game.
`Authentic` fails if a MAC is forged, and also if a helper runs two processes under one name. Nothing here gives two helpers one pair
key, or one matrix. A batch above the cap of `2^24` sharings and shows (70 groups with one lane, 61 with more) never passes. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial

variable (O : Oracles) {g : Geometry} {α : Type}
/-- The helper after some messages. -/
def Part.after (w : Part g α) (l : List Bytes) : Helper g := l.foldl (fun y b => (y.round O w b).2) (.new g)
/-- The helper has sent its MACs of the stage `s` and waits for those of the others. -/
def Helper.Echoes (w : Part g α) (y : Helper g) (s : ℕ) : Prop :=
  y.stage = .running ∧ ∃ k, y.node O w = .echo k ∧ y.echoStage (.echo k) = s
/-- The helper stands at its last echo, or has passed, with the result `o`. -/
def Helper.Keeps (w : Part g α) (y : Helper g) (o : α) : Prop := y.node O w = .echo (.pass o) ∨ y.node O w = .pass o

variable (Ch : Finset (Fin g.M)) (w : Fin g.M → Part g α) (l : Fin g.M → List Bytes)
/-- Each echo that an honest helper accepted was made by every honest helper, at that stage and on that name and digest. -/
def Authentic : Prop := ∀ a ∉ Ch, ∀ l₀ b s, l₀ ++ [b] <+: l a → ((w a).after O l₀).Echoes O (w a) s →
  (((w a).after O l₀).round O (w a) b).1.isOk → ∀ c ∉ Ch, ∃ l₁, l₁ <+: l c ∧ ((w c).after O l₁).Echoes O (w c) s ∧
    ((w c).after O l₁).rid = ((w a).after O l₀).rid ∧ ((w c).after O l₁).dg = ((w a).after O l₀).dg
/-- The inputs under which an honest helper may hash a message. -/
def Hashed (x : Bytes × List Bytes) : Prop := ∃ a ∉ Ch, ∃ l₀ b, l₀ ++ [b] <+: l a ∧
  (x = (label "batch", [(w a).kid, (w a).task, b]) ∨ x = (label "common", [((w a).after O l₀).dg, b]))
def Clash : Prop := ∃ x y, Hashed O Ch w l x ∧ Hashed O Ch w l y ∧ x ≠ y ∧ O.digest x.1 x.2 = O.digest y.1 y.2
/-- The polynomial through the honest helpers' points `v` has degree at most `d` and the lanes `x`. -/
def Shares (d : ℕ) (v : Fin g.M → Fq) (x : Fin g.κ → Fq) : Prop :=
  (Lagrange.interpolate (univ \ Ch) helperPt v).natDegree ≤ d ∧ toLanes g.κ (Lagrange.interpolate (univ \ Ch) helperPt v) = x

/-- The lanes of the polynomials through the honest helpers' points. -/
def lanesThrough {ι : Type} (v : Fin g.M → ι → Fq) (i : ι) : Fin g.κ → Fq :=
  toLanes g.κ (Lagrange.interpolate (univ \ Ch) helperPt fun a => v a i)
/-- For the counts `n` and `nC`, the circuits `c` and the tapes `τ` and `τ'` of the honest helpers, some sets of at most `2^25` bad coins
make each run that passes end with results `o` that meet `P`. -/
def PassesTrue (n nC : ℕ) (c : Fin g.M → (ℕ → Fq) → Circ g.κ Fq α) (τ τ' : Fin g.M → ℕ → Fq) (P : (Fin g.M → α) → Prop) : Prop :=
  ∃ bad : List (Input g.κ) → Finset (Ext Fq), (∀ V, #(bad V) ≤ 2 ^ 25) ∧ ∀ O (w : Fin g.M → Part g α) l,
    (∀ a ∉ Ch, (w a).me = a ∧ (w a).z.randoms = n ∧ (w a).z.covers = nC ∧ (w a).c = c a ∧
      (((w a).after O (l a)).held O (w a) 0).1 = τ a ∧ (((w a).after O (l a)).held O (w a) 1).1 = τ' a) →
    Authentic O Ch w l → ¬ Clash O Ch w l → ∀ j ∉ Ch, ((w j).after O (l j)).stage = .passed →
    (∀ V r, V ++ [.coin r] <+: ((w j).after O (l j)).view → r ∉ bad V) →
    ∃ o, (∀ a ∉ Ch, ((w a).after O (l a)).Keeps O (w a) (o a) ∧ ((w a).after O (l a)).rid = ((w j).after O (l j)).rid) ∧ P o

/-- The honest helpers' outputs `o` of `B` groups are points of the outputs in the clear, on the lanes of their tapes `τ`. -/
def TrueGroups {B : ℕ} (A : Mat) (τ : Fin g.M → ℕ → Fq) (o : Fin g.M → Fin B → Circuit.Out g.κ Fq) : Prop :=
  let clear := (Circuit.groups LinearMap.id B A (lanesThrough Ch τ)).run.2
  ∀ b, (∀ a ∉ Ch, (o a b).d = (clear b).d ∧ (o a b).void = (clear b).void) ∧
    (∀ k, Shares Ch g.D₀ (fun a => (o a b).xi k) ((clear b).xi k)) ∧ (∀ k, Shares Ch g.D₀ (fun a => (o a b).x k) ((clear b).x k)) ∧
    (∀ k, Shares Ch g.D₀ (fun a => (o a b).e k) ((clear b).e k)) ∧
    ∀ k, Shares Ch (g.D₀ + g.κ - 1) (fun a => ((o a b).m k).value) ((clear b).m k).value

/-- **A batch of `B` groups.** -/
def Sound : Prop := ∀ g, Valid g → ∀ Ch : Finset (Fin g.M), #Ch ≤ g.h → ∀ (B : ℕ) (A : Mat) (τ τ' : Fin g.M → ℕ → Fq),
  PassesTrue Ch (B * Circuit.size g.κ) (B * Circuit.shows g.κ) (fun a => Circuit.groups (At g.κ (helperPt a)) B A) τ τ' (TrueGroups Ch A τ)
/-- **The two batches of key generation.** The first is void at all honest helpers, or leaves shares of degree `h` of one key, seed and
coin. The second leaves shares of the products of the values that the honest points of `K` and `base` fix. -/
def SoundKey : Prop := ∀ M h, Valid (Key.geo M h) → ∀ Ch : Finset (Fin M), #Ch ≤ h → ∀ τ τ' : Fin M → ℕ → Fq,
  PassesTrue (g := Key.geo M h) Ch Key.tapeLen Key.showLen (fun a => Key.circuit (At 1 (helperPt a))) τ τ' (fun o =>
    match (Key.circuit LinearMap.id (lanesThrough (g := Key.geo M h) Ch τ)).run.2 with
    | none => ∀ a ∉ Ch, o a = none
    | some x => ∃ y : Fin M → Key.Out1 Fq, (∀ a ∉ Ch, o a = some (y a)) ∧
      (∀ i, Shares (g := Key.geo M h) Ch h (fun a => (y a).s1 i) (x.s1 i)) ∧ (∀ i, Shares (g := Key.geo M h) Ch h (fun a => (y a).s2 i) (x.s2 i)) ∧
      (∀ i, Shares (g := Key.geo M h) Ch h (fun a => (y a).rho i) (x.rho i)) ∧
      ∀ i, Shares (g := Key.geo M h) Ch h (fun a => (y a).coins i) (x.coins i)) ∧
  ∀ {L} (sl : Key.Slots L) N (K : Fin M → Fin N × Fin L.ℓ × Fin sl.d → Fq) (base : Fin M → Fin 256 × Fin sl.d → Fq),
    PassesTrue (g := Key.geo M h) Ch (N * 256 * sl.d) (N * 256 * sl.d)
      (fun a => Key.products (At 1 (helperPt a)) sl N (fun i e c => K a (i, e, c)) fun p c => base a (p, c)) τ τ' fun o => ∀ i p c,
      Shares (g := Key.geo M h) Ch h (fun a => o a i p c) ((Key.products LinearMap.id sl N
        (fun i e c => lanesThrough (g := Key.geo M h) Ch K (i, e, c)) (fun p c => lanesThrough (g := Key.geo M h) Ch base (p, c))
        (lanesThrough (g := Key.geo M h) Ch τ)).run.2 i p c)
end Refine.GyreHelpedBatch
