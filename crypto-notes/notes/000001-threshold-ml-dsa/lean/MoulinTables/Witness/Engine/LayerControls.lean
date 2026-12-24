import MoulinTables.Proof.Engine.Layer.Plan
import Common.Tools.StatDist
import Common.Tools.OracleTable

/-! # Controls for keys after a pass

The step from cells under keys and fresh bytes to ideal values is shown on a small family of oracles with one label, one draw and bits as values. -/
noncomputable section
namespace MoulinTables.Layer.Controls
open Common Finset Function Classical Scheme
open scoped ENNReal
variable (K X S : Type) [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [Fintype S] [Nonempty S]

@[reducible] def Val : K ⊕ X ⊕ S ⊕ Unit → Type | .inr (.inl _) => S | _ => Bool
/-- Keys in `K`, fresh bytes in `X` and seeds in `S`. -/
@[reducible] def small : Scheme where
  A := K ⊕ X ⊕ S ⊕ Unit
  V := Val K X S
  ν | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => unif _
  I := Unit
  K := K
  Fresh := X
  Short := S
  Use := Unit
  Out := Bool
  Spare := Unit
  T := Unit
  Co _ := Unit
  Cj _ := Unit
  Msg _ := Bool
  ix _ := ()
  weight _ := 0
  cell k _ := .inl k
  read _ _ := id
  seed x _ := .inr (.inl x)
  first _ _ s := (s, ())
  stream s := .inr (.inr (.inl s))
  out _ w _ := w
  noise _ := unif Bool
  table _ := .inr (.inr (.inr ()))
  pick _ v _ := v
  spare _ _ _ := ()
theorem small_ok : (small K X S).Ok 0 where
  pos := le_rfl
  apart := by rintro (⟨a, ⟨_, _⟩⟩ | ⟨a, ⟨_, _⟩⟩ | a | a) (⟨b, ⟨_, _⟩⟩ | ⟨b, ⟨_, _⟩⟩ | b | b) e <;> first | (cases e; rfl) | cases e
  reads _ _ := by simp [PMF.map_id]
  firsts _ _ := (statDist_eq_zero.2 (unif_map_equiv (Equiv.prodUnique S Unit).symm)).le
  outs _ _ := (statDist_eq_zero.2 (PMF.map_id _)).le
  tables _ := by convert unif_map_equiv ((Equiv.funUnique Unit Bool).symm.trans (Equiv.prodUnique (Unit → Bool) (Unit → Unit)).symm); rfl
theorem half (g : Bool → Bool → Prop) (e : ∀ a b, g a b ↔ a = b) :
    ((unif Bool).bind fun a => (unif Bool).bind fun b => PMF.pure (g a b)) True = 1 / 2 := by
  rw [← mean_ind_true, mean_bind]
  have (a : Bool) : mean ((unif Bool).bind fun b => PMF.pure (g a b)) ind = 1 / 2 := by
    rw [mean_bind, mean_unif]; cases a <;> simp [mean_pure, e, ind]
  simp only [this, mean_const]
section Steps
variable {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z : Z} {k : V z → Prog Z V α} {T : Tab V}
theorem lazy_new (h : T z = none) : lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by rw [lazy, h]
theorem lazy_old {v} (h : T z = some v) : lazy ν (.ask z k) T = lazy ν (k v) T := by rw [lazy, h]
theorem here (v : V z) : update T z (some v) z = some v := update_self ..
theorem away {y : Z} (v : V z) (h : y ≠ z) : update T z (some v) y = T y := update_of_ne h ..
theorem sure {β : Type} (μ : PMF β) {f : β → PMF Prop} (h : ∀ b, f b = .pure True) : μ.bind f = .pure True := by rw [funext h, PMF.bind_const]
theorem won {μ : PMF Prop} (h : μ = .pure True) : μ True = 1 := h ▸ PMF.pure_apply_self _
theorem halved {μ : PMF Prop} (h : μ = (unif Bool).bind fun a => (unif Bool).bind fun b => .pure (a = b)) : μ True = 1 / 2 := h ▸ half _ fun _ _ => Iff.rfl
end Steps
variable {K X S}
abbrev ask (c : (small K X S).A ⊕ (small K X S).Want) : (small K X S).Code (Two (small K X S).V (Want.Ans _) c) := call (R := Two (small K X S).V (Want.Ans _)) c

/-- Asks for the value under the label, and compares it with the cell under the one key. -/
def guessKey : (small Unit X S).Code Prop := do
  let a : Bool ← ask (.inr (.inl ⟨(), ()⟩)); let b : Bool ← ask (.inl (.inl ())); pure (a = b)
/-- **A key that is known breaks the step.** With one key, a program with one call of a cell wins always on cells and half the time on tables. -/
theorem known_key : let B := small Unit X S; let D : B.Code Prop := guessKey
    B.Ok 0 ∧ D.Calls B.onTable 0 ∧ D.Calls B.onCell 1 ∧ D.Calls B.draws 0 ∧ Once D ∅ ∧
    (∀ κ, lazy B.ν (D.via (B.real κ)) (fun _ => none) True = 1) ∧ lazy B.ν (D.via B.ideal) (fun _ => none) True = 1 / 2 := by
  refine ⟨small_ok .., ⟨by simp [onTable], fun _ => ⟨by simp [onTable], fun _ => trivial⟩⟩, ⟨by simp [onCell], fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => trivial, fun κ => ?_, ?_⟩
  · refine won ((lazy_new rfl).trans (sure _ fun a => ?_))
    refine (lazy_old (v := a) (here _)).trans ?_
    exact congrArg PMF.pure (eq_self a)
  · refine halved ((lazy_new rfl).trans (congrArg (unif Bool).bind (funext fun a => ?_)))
    exact lazy_new (away _ (by simp))

/-- Draws, and compares the value with the stream under the seed of the one string of fresh bytes. -/
def guessFresh : (small K Unit S).Code Prop := do
  let a : Bool × Unit ← ask (.inr (.inr (⟨(), ()⟩, ()))); let s : S ← ask (.inl (.inr (.inl ()))); let b : Bool ← ask (.inl (.inr (.inr (.inl s))))
  pure (a.1 = b)
/-- **Fresh bytes that are known break the step.** With one string of fresh bytes, a program with two calls of cells wins always on cells and half the time on draws. -/
theorem known_fresh : let B := small K Unit S; let D : B.Code Prop := guessFresh
    B.Ok 0 ∧ D.Calls B.onTable 0 ∧ D.Calls B.onCell 2 ∧ D.Calls B.draws 1 ∧ Once D ∅ ∧
    (∀ κ, lazy B.ν (D.via (B.real κ)) (fun _ => none) True = 1) ∧ lazy B.ν (D.via B.ideal) (fun _ => none) True = 1 / 2 := by
  refine ⟨small_ok .., ⟨by simp [onTable], fun _ => ⟨by simp [onTable], fun _ => ⟨by simp [onTable], fun _ => trivial⟩⟩⟩,
    ⟨by simp [onCell], fun _ => ⟨(Bool.toNat_le _).trans one_le_two, fun _ => ⟨(Bool.toNat_le _).trans (by have := Bool.toNat_le (onCell (small K Unit S) (.inl (.inr (.inl ())))); simp [onCell]), fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨id, fun _ _ _ => trivial⟩, fun κ => ?_, ?_⟩
  · refine won (sure _ fun x => ?_)
    refine (lazy_new rfl).trans (sure _ fun s => ?_)
    refine (lazy_new (away _ (by simp))).trans (sure _ fun w => ?_)
    refine (lazy_old (v := s) ((away _ (by simp)).trans (here _))).trans ?_
    refine (lazy_old (v := w) (here _)).trans ?_
    exact congrArg PMF.pure (eq_self w)
  · refine halved (congrArg (unif Bool).bind (funext fun a => ?_))
    refine (lazy_new rfl).trans (Eq.trans (congrArg _ (funext fun v => ?_)) (PMF.bind_const ..))
    refine (lazy_new (away _ (by simp))).trans (Eq.trans (congrArg _ (funext fun s => ?_)) (PMF.bind_const ..))
    exact lazy_new ((away _ (by simp)).trans (away _ (by simp)))

/-- Draws, and compares the value with the stream under the one seed. -/
def guessSeed : (small K X Unit).Code Prop := do
  let a : Bool × Unit ← ask (.inr (.inr (⟨(), ()⟩, ()))); let b : Bool ← ask (.inl (.inr (.inr (.inl ()))))
  pure (a.1 = b)
/-- **A seed that is known breaks the step,** for fresh bytes from any set. With one seed, a program with one draw and one call of a cell wins always on cells and half the time on draws. -/
theorem known_seed : let B := small K X Unit; let D : B.Code Prop := guessSeed
    B.Ok 0 ∧ D.Calls B.onTable 0 ∧ D.Calls B.onCell 1 ∧ D.Calls B.draws 1 ∧ Once D ∅ ∧
    (∀ κ, lazy B.ν (D.via (B.real κ)) (fun _ => none) True = 1) ∧ lazy B.ν (D.via B.ideal) (fun _ => none) True = 1 / 2 := by
  refine ⟨small_ok .., ⟨by simp [onTable], fun _ => ⟨by simp [onTable], fun _ => trivial⟩⟩,
    ⟨by simp [onCell], fun _ => ⟨(Bool.toNat_le _).trans (by simp [onCell]), fun _ => trivial⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨id, fun _ _ => trivial⟩, fun κ => ?_, ?_⟩
  · refine won (sure _ fun x => ?_)
    refine (lazy_new rfl).trans (sure _ fun s => ?_)
    refine (lazy_new (away _ (by simp))).trans (sure _ fun w => ?_)
    refine (lazy_old (v := w) (here _)).trans ?_
    exact congrArg PMF.pure (eq_self w)
  · refine halved (congrArg (unif Bool).bind (funext fun a => ?_))
    refine (lazy_new rfl).trans (Eq.trans (congrArg _ (funext fun v => ?_)) (PMF.bind_const ..))
    exact lazy_new (away _ (by simp))

end MoulinTables.Layer.Controls
