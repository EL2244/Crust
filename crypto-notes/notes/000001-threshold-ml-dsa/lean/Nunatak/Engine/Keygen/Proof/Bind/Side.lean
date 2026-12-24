import Nunatak.Engine.Keygen.Proof.Bind.Inv
import Nunatak.Engine.Keygen.Proof.Bind.Lock
/-! # The two sides of one pair

On one side the game runs with given draws `w` planted in the two instances of the pair `K`. On the other side the reduction runs
over a byte game whose one run starts on `w`. This file gives both as hosts over the oracles, with their invariants and the relation
that holds between them while the pair may still be clean. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) (K : Party → ℕ) (w : Draws κ)

/-! ## The hosts -/

/-- The draws `v` of run `k`, with those of `w` for the instances of the pair. -/
def planted (k : ℕ) (v : Draws κ) : Draws κ :=
  (fun i => if k = K i ∧ i ≠ c then w.1 i else v.1 i, fun i => if k = K i ∧ i ≠ c then w.2.1 i else v.2.1 i, v.2.2)
/-- The starts of the game with the planted draws. -/
def plant (s : Runs G κ Yb L) : OProg G κ (Draws κ) := planted c K w s.length <$> draws
/-- The runs of the byte game. -/
abbrev Wired (G : FieldQ) (κ : Kem) (Yb : Type) (L : ℕ) := List (Keygen.Run G κ (Yb × Wire.Link L))
/-- The state of the reduction with that of the byte game below it. -/
abbrev Both (G : FieldQ) (κ : Kem) (Yb : Type) (L : ℕ) := (Runs G κ Yb L × (Party → Option (Sent G κ))) × Wired G κ Yb L
/-- The first of the two runs of the pair. -/
def low : ℕ := min (K (c + 1)) (K (c + 2))
variable [Fintype Yb] [Nonempty Yb]
/-- A delivery in run 0 of the byte game. -/
def pass (i : Party) (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) (t : Wired G κ Yb L) :
    OProg G κ (Option (Sent G κ) × Wired G κ Yb L) :=
  wireOn c C nm Mac F expandA (fun _ => draws) (.inr (.deliver 0 i bad honest xs)) t
/-- An ask that the reduction answers itself. -/
def alone (x : Call G κ ⊕ Ask G κ Yb) (u : Both G κ Yb L) : OProg G κ (Two Call.Reply Ask.Reply x × Both G κ Yb L) :=
  (fun y => (y.1, (y.2, u.1.2), u.2)) <$> hostOn c C nm Mac F expandA dg (fun _ => draws) x u.1.1
/-- The reduction over the byte game, whose run starts on `new`. -/
def sideOn (new : OProg G κ (Draws κ)) : (x : Call G κ ⊕ Ask G κ Yb) → Both G κ Yb L →
    OProg G κ (Two Call.Reply Ask.Reply x × Both G κ Yb L)
  | .inl x, u => alone c C nm Mac F expandA dg (.inl x) u
  | .inr (.start ρ), u => if u.1.1.length = low c K then
      new >>= fun v => pass c C nm Mac F expandA (c + 1) none false (fun _ => none) (u.2 ++ [started ρ v]) >>= fun a =>
        pass c C nm Mac F expandA (c + 2) none false (fun _ => none) a.2 >>= fun b =>
          alone c C nm Mac F expandA dg (.inr (.start ρ)) ((u.1.1, fun i => if i = c + 1 then a.1 else b.1), b.2)
    else alone c C nm Mac F expandA dg (.inr (.start ρ)) u
  | .inr (.deliver k i bad peer d src xs), u => match u.1.1[k]? with
    | none => pure (none, u)
    | some r => if k ≠ K i ∨ i = c ∨ (r.run.party i).done then
        alone c C nm Mac F expandA dg (.inr (.deliver k i bad peer d src xs)) u else
      (if (r.run.party i).stage = 0 then pure (u.1.2 i, u.2) else
        pass c C nm Mac F expandA i (if (r.run.party i).stage = 2 ∧ ¬ Checks c u.1.1 r i d src then none else bad)
          (¬ ((r.run.party i).stage = 2 ∧ ¬ Checks c u.1.1 r i d src) ∧ ((r.run.party i).stage = 1 → peer.isSome)) xs u.2) >>= fun a =>
        (fun y => (y.1, (u.1.1.set k y.2, u.1.2), a.2)) <$> mark c dg u.1.1 r i bad peer d src a.1 (shadow r.run i a.1)
  | .inr (.share k i), u => if k = K i ∧ k < u.1.1.length then pure (shareOf c u.2 0 i, u)
      else alone c C nm Mac F expandA dg (.inr (.share k i)) u
  | .inr (.batch k i p x), u => if k = K i ∧ k < u.1.1.length then pure (batchOf c F u.2 0 i p x, u)
      else alone c C nm Mac F expandA dg (.inr (.batch k i p x)) u
  | .inr (.link k i), u => if k = K i ∧ k < u.1.1.length then pure (linkAt c u.2 0 i, u)
      else alone c C nm Mac F expandA dg (.inr (.link k i)) u
  | .inr (.opens k i), u => alone c C nm Mac F expandA dg (.inr (.opens k i)) u
omit [Fintype Yb] [Nonempty Yb]

/-! ## The invariants -/

/-- The broadcast of round 0 of party `i` on the draws `w`. -/
def greeting (i : Party) : Hello κ := hello i (w.1 i) (w.2.1 i)
/-- Its messages of round 0 and its state after them, in the roles `ρ`. -/
def ahead (ρ : Roles) (i : Party) : Outbox G κ × PState G κ := zeroth (.init i ρ (w.1 i)) (w.2.1 i)
/-- An instance of the pair has sent no broadcast of round 0, or the one of `w`. -/
def Owns (N : List (Note κ)) : Prop := ∀ i ≠ c, ∀ n h, N[K i]? = some n → n.own i = some h → h = greeting w i
/-- The pair cannot be clean any more. -/
def Broken (N : List (Note κ)) : Prop := ∃ i ≠ c, ∃ n, N[K i]? = some n ∧ (n.opened i ∨
  (∃ h, n.peer i = some h ∧ h ≠ greeting w (third i c)) ∨ (∃ a, n.passed i = some a ∧ a ≠ K (third i c)) ∨
  ∃ n', N[K (third i c)]? = some n' ∧ n'.roles ≠ n.roles)
/-- The invariant of the game with planted draws. -/
structure Left (s : List (Run G κ Y)) : Prop where
  tidy : ∀ r ∈ s, Tidy r
  owns : Owns c K w (s.map Run.note)
  seeded : ∀ i ≠ c, ∀ r, s[K i]? = some r → r.run.coins i = w.2.1 i ∧
    ((r.run.party i).stage = 0 → r.run.party i = .init i r.note.roles (w.1 i))
/-- The invariant of the reduction. -/
structure Right (u : Both G κ Yb L) : Prop where
  tidy : ∀ r ∈ u.1.1, Tidy r
  owns : Owns c K w (u.1.1.map Run.note)
  before : u.1.1.length ≤ low c K → u.2 = []
  kept : low c K < u.1.1.length → ∀ i ≠ c, ∀ ρ, u.1.2 i = some (plain c i (ahead w ρ i).1)

/-! ## The relation -/

/-- Run `k` on the two sides: one broadcast of round 1 between the honest parties, one state and coins for an instance outside
the pair, and one count of rounds for an instance of the pair. -/
def Alike (k : ℕ) (r r' : Keygen.Run G κ Y) : Prop := ∀ i ≠ c, r'.sent 1 i (third i c) = r.sent 1 i (third i c) ∧
  (r'.party i).stage = (r.party i).stage ∧ (r'.party i).stopped = (r.party i).stopped ∧
  (k ≠ K i → r'.party i = r.party i ∧ r'.coins i = r.coins i)
/-- The runs on the two sides. -/
def Twins (s s' : List (Run G κ Y)) : Prop :=
  s'.length = s.length ∧ ∀ k r r', s[k]? = some r → s'[k]? = some r' → r'.note = r.note ∧ Alike c K k r.run r'.run
/-- The run `W` of the byte game holds the two instances of the pair, each one step ahead until its round 0 is asked. -/
def Tied (s : List (Run G κ Y)) (W : Keygen.Run G κ Y) : Prop := ∀ i ≠ c, W.coins i = w.2.1 i ∧
  W.sent 0 i (third i c) = some (.hello (greeting w i)) ∧ W.sent 1 i (third i c) = (s[K i]?).bind (·.run.sent 1 i (third i c)) ∧
  (∀ r, s[K i]? = some r → r.note.roles = W.roles ∧ ((r.run.party i).stage ≠ 0 → W.party i = r.run.party i)) ∧
  ((∀ r, s[K i]? = some r → (r.run.party i).stage = 0) → W.party i = (ahead w W.roles i).2)
/-- The two sides are in step. -/
def Near (s : Runs G κ Yb L) (u : Both G κ Yb L) : Prop :=
  Twins c K s u.1.1 ∧ (low c K < s.length → ∃ W, u.2 = [W] ∧ Tied c K w s W)
variable [Fintype Yb] [Nonempty Yb] in
/-- On the ask `x` the two sides answer in step, or the pair is broken on both. -/
def InStep (x : Call G κ ⊕ Ask G κ Yb) (s : Runs G κ Yb L) (u : Both G κ Yb L) : Prop :=
  Lock (fun y y' => y.1 = y'.1 ∧ Near c K w y.2 y'.2) (hostOn c C nm Mac F expandA dg (plant c K w) x s)
      (sideOn c C nm Mac F expandA dg K (pure w) x u) ∨
    Leaves (fun y => Broken c K w (y.2.map Run.note)) (hostOn c C nm Mac F expandA dg (plant c K w) x s) ∧
      Leaves (fun y => Broken c K w (y.2.1.1.map Run.note)) (sideOn c C nm Mac F expandA dg K (pure w) x u)
end Nunatak.Engine.Keygen.Bind
