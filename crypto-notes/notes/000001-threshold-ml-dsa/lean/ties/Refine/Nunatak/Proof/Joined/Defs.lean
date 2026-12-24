import Refine.Nunatak.Statement.Joined
import Refine.Nunatak.Proof.Whole.Top
import Refine.Nunatak.Proof.Keygen.Game.Step
/-! # The model's run on fixed tables, with the honest pair's key read from its state -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 PairKey)
open _root_.Nunatak.Whole (Raw Agree BatchCall BatchReply corrupt piecesOf keyOf refusal)
open _root_.Nunatak.Whole.Bytes (RunCall RunReply realRuns)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine (b32Bytes)
open Refine.Nunatak.Engine.Exchange (padLen)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output sigOf)

section Near
variable {α β α' β' : Type}
/-- The two programs make the same draws, the second perhaps more, and end related, or the second ends bad. -/
inductive Near (R : α → β → Prop) (Bad : β → Prop) : world.Prog α → world.Prog β → Prop
  | ret {a b} : R a b → Near R Bad (.ret a) (.ret b)
  | draw {γ : Type} (l : PMF γ) {k k'} : (∀ x, Near R Bad (k x) (k' x)) → Near R Bad (.draw l k) (.draw l k')
  | right {γ : Type} (l : PMF γ) {p k'} : (∀ x, Near R Bad p (k' x)) → Near R Bad p (.draw l k')
  | bad {p q} : Leaves Bad q → Near R Bad p q
theorem Near.bind {R : α → β → Prop} {R' : α' → β' → Prop} {Bad Bad'} {p q} (h : Near R Bad p q) {f : α → world.Prog α'}
    {g : β → world.Prog β'} (ok : ∀ a b, R a b → Near R' Bad' (f a) (g b)) (stay : ∀ b, Bad b → Leaves Bad' (g b)) :
    Near R' Bad' (p >>= f) (q >>= g) := by
  induction h with
  | ret r => exact ok _ _ r
  | draw l _ ih => exact .draw l ih
  | right l _ ih => exact .right l ih
  | bad b => exact .bad (Code.leaves_bind b stay)
theorem Near.of_sim {R : α → β → Prop} {Bad p q} (h : Code.Sim R Bad p q) : Near R Bad p q := by
  induction h with
  | ret r => exact .ret r
  | draw l _ ih => exact .draw l ih
  | bad b => exact .bad b
theorem Near.of_twin {R : α → β → Prop} {Bad p q} (h : Keygen.Game.Twin R p q) : Near R Bad p q := by
  induction h with
  | ret r => exact .ret r
  | draw l _ ih => exact .draw l ih
  | right l _ ih => exact .right l ih
theorem Near.odds_le {R : α → β → Prop} {Bad p q} (h : Near R Bad p q) {E : α → Prop} {F : β → Prop}
    (i : ∀ a b, R a b → E a → F b) (j : ∀ b, Bad b → F b) : Code.odds (E <$> p) ≤ Code.odds (F <$> q) := by
  induction h with
  | @ret a b r =>
    rw [Code.odds_ret, Code.odds_ret]
    by_cases e : E a
    · rw [eq_true e, eq_true (i a b r e)]
    · rw [eq_false e]; simp
  | draw l _ ih => rw [Code.odds_draw, Code.odds_draw]; exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | @right γ l p k' _ ih =>
    rw [Code.odds_draw, ← one_mul (Code.odds _), ← l.tsum_coe, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | bad b => rw [Code.odds_of_leaves (Code.leaves_mono b j)]; exact PMF.coe_le_one _ _
end Near

variable {B : Keygen.Hashes}
abbrev Held (B : Keygen.Hashes) := Keygen.Game.Runs B (Raw padLen)
variable (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (F : Prf B) (c : Party)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
/-- The model's runs of key generation on the table. -/
def modelRuns (x : RunCall field (kem B) padLen) (rs : Held B) :
    world.Prog (RunReply field (kem B) padLen padLength x × Held B) :=
  (realRuns c (Keygen.Game.code g) (padName B) (linkMac B) F expandA x rs).via fun z => pure (T.1 z)
def keptAt (rs : Held B) (k : ℕ) (i : Party) : Option Nunatak.Engine.Keygen.Share := (rs[k]?).bind fun r => (r.party i).kept
/-- Party i's copy of the pair key K_p in run k. -/
def copyAt (rs : Held B) (k : ℕ) (i p : Party) : PairKey := (rs[k]?).elim 0 fun r => (r.party i).keys p
def pairAt (rs : Held B) (k : ℕ) (p : Party) : PairKey := copyAt rs k (if p = c + 1 then c + 2 else c + 1) p
/-- The second stage, which may not open run k. -/
def shut {α : Type} (k : ℕ) (p : Batches B α) : Batches B α := p.via fun
  | .inl y => ((Runs B).guard (· = k) y).via fun z => call (R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))) (.inl z)
  | .inr y => call (R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))) (.inr y)
def scene (rs : Held B) (k : ℕ) (u v : Nunatak.Engine.Keygen.Share) : Whole.Scene :=
  ⟨D, T.2, corrupt c, ⟨u.key.1, keyOf (piecesOf c u v), piecesOf c u v, fun p => b32Bytes (pairAt c rs k p)⟩, pairAt c rs k,
    pairAt c rs k, h⟩
/-- The answers with no batch, on the tables. -/
def refused : (y : BatchCall gfField etaMac (.plain H expandA)) → BatchReply gfField etaMac (.plain H expandA) y
  | .inl (.inl e) => Empty.elim e
  | .inl (.inr z) => T.2.1 z
  | .inr (.hash y) => T.2.2 y
  | .inr (.pass x _) => refusal x
  | .inr (.part ..) | .inr (.bytes ..) => none
/-- The model's run on the tables: whether the forger won, and whether a MAC of signing was forged with no slip and no forged body. Copies of the
honest pair's key that differ count as a win, and its seeds and pads are Fw's under that key. -/
def clean (strong : Bool) (A : Adversary B) : world.Prog (Prop × Prop) := do
  let (((k, x), opened), rs) ← (toJoined c D.O.mac A).one.serve (modelRuns T F c g) []
  if k ∈ opened then pure (False, False) else
  match keptAt rs k (c + 1), keptAt rs k (c + 2) with
  | some u, some v =>
    if Agree c expandA u v ∧ copyAt rs k (c + 1) c = copyAt rs k (c + 2) c then do
      let (r, _, z) ← (shut k (second c D.O.mac (A.rest x.1 u.key true) x.2 u.key true)).serve (fun
        | .inl y, s => (fun r => (r.1, r.2, s.2)) <$> modelRuns T F c g y s.1
        | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> (scene D T c h rs k u v).host y s.2) (rs, Whole.firstU)
      let (m, σ, lost) := (bytes r.1.msg.val, sigOf (bytes r.1.sig.val), Nunatak.Engine.Bad z.1.1 ∨ z.2)
      pure ((Accepts u.key.1 u.key.2 m σ ∧ if strong then (m, some σ) ∉ z.1.2.proto.log else m ∉ z.1.2.proto.log.map Prod.fst) ∨ lost,
        r.2.2.notes.forged = true ∧ ¬ lost)
    else pure (True, False)
  | some u, none | none, some u => do
    let (r, _) ← (shut k (second c D.O.mac (A.rest x.1 u.key false) x.2 u.key false)).serve (fun
      | .inl y, s => modelRuns T F c g y s
      | .inr y, s => pure (refused T y, s)) rs
    pure (Accepts u.key.1 u.key.2 (bytes r.1.msg.val) (sigOf (bytes r.1.sig.val)), False)
  | none, none => pure (False, False)
/-- On each table with no node as a point, a win on the code is a win or a forgery in the model's run. -/
def Tabled : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Game.Outside B)
  (D : Whole.Outside) (F : Prf B) (c : Party) (strong : Bool) (A : Adversary B) (T : Keygen.Game.Tables B × Whole.Tables),
  Keygen.Game.Takes B → Keygen.Game.Expands B F → A.Short → Keygen.Game.Points B T.1 →
  Code.odds (game C D T c strong A) ≤ Code.odds ((fun r => r.1 ∨ r.2) <$> clean D T F c h g strong A)

end Refine.Nunatak.Joined
