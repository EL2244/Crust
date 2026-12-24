import Graupel.Statement.Strong.Release.Points
import Graupel.Statement.Tamper.Release.Game
/-! # Graupel after a key generation that the adversary steers: the strong form by points, and the first layers

The games after a tampered key generation and after the ideal key generation run from the dealer's output and keep the
record of released attempts. This file reads such a run with the goal by points of Strong.Release.Points. The first layers
and the reduction to MSIS are those of that claim, written once for both games. -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer Nothing)
open Graupel.Release (Entry)
open Graupel.Release.Marks (Mark)
open Graupel.OneMore (marked pack planted)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {Q α β : Type} {R : Q → Type}

/-- A game from the dealer's output on. start gives the view and the first state, and answer gives the replies. A state
says whether the keys passed the tests of the game, and it holds the parties with the log and the record. -/
structure Course (R : Q → Type) where
  σ : Type
  start : Given E × Keys × Config (scheme F T N) → Given E × σ
  answer : (x : Q) → σ → Prog Oracle Oracle.Ans (R x × σ)
  passed : σ → Prop
  config : σ → Config (scheme F T N)
  record : σ → List Entry
/-- The record notes no commitment hash, so each entry gets the hash 0. The goal by points reads no hash of the record. -/
def blank (l : List Entry) : List Mark := l.map (·, some 0)
variable {F T N} in
/-- The chance that the keys pass the tests and A reaches the goal. -/
def Course.success (G : Course F T N R) (win : List Mark → Goal (scheme F T N) α) (A : Given E → Prog Q R α) : ℝ :=
  (Env.random Oracle.dist).Pr do
    let y ← G.start <$> opening F T N C
    let r ← (A y.1).serve G.answer y.2
    (fun won => G.passed r.2 ∧ won) <$> win (blank (G.record r.2)) r.1 (G.config r.2)

/-! ## The first layers -/
section
variable (E) in
/-- A layer that passes every call on and ends with last, which reads the public key. -/
def passOn (last : α → PK → Prog Q R β) : Layer (Given E) R α (Given E) R β where
  σ := PK
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1.pk)
  host x pk := (·, pk) <$> call (R := Two R Nothing) (Sum.inl x)
  last a pk := (last a pk).via fun x => call (R := Two R Nothing) (Sum.inl x)
variable (E) (hash : Bytes → Prog Q R Out) (n : ℕ)
/-- The layer keeps the valid signatures among the first n, each once. -/
def sifting := passOn E fun (a : Many) pk => (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)) <$>
  (a.2.2.take n).mapM fun s => (·, s) <$> accepts hash 55 pk a.2.1 s
/-- The layer packs the signatures into one string if all are valid and their commitments differ. -/
def packing := passOn E fun (a : Many) pk => (fun m => (⟨a.1, a.2.1, ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then
  pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩ : Forgery types)) <$> marked n hash pk a
end

/-! ## The reduction to MSIS -/
/-- The dealer's keys, for a given seed of the matrix. -/
def keysAt (ρ : Key) : Prog Oracle Oracle.Ans Keys := do
  let seed ← sample (unif Key)
  let A ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  pure ⟨⟨⟨ρ, _root_.Common.image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩
/-- The dealer's output, for a given seed of the matrix. -/
def openingAt (ρ : Key) : Prog Oracle Oracle.Ans (Given E × Keys × Config (scheme F T N)) := do
  let κ ← keysAt ρ; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  pure ((κ.table, fun i => if i ∈ C then some (state i) else none), κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩)
variable {F T N} in
/-- The reduction plays the game on the given matrix, and it subtracts two responses with one commitment. -/
def Course.toMsis (G : Course F T N R) (n : ℕ) : Layer (Given E) R Many (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := (Rho × Mat) × G.σ
  Z := Oracle
  V := Oracle.Ans
  ν := Oracle.dist
  first a := (fun y => ((G.start y).1, a, (G.start y).2)) <$> (openingAt F T N C a.1).via (planted a)
  host x s := (fun r => (r.1, s.1, r.2)) <$> (G.answer x s.2).via (planted s.1)
  last a s := (OneMore.toMsis F T N C n).last a (s.1, G.config s.2, ())
end Graupel.Tamper.Strong
