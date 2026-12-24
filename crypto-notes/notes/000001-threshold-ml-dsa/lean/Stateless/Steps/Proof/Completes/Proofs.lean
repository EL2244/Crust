import Stateless.Steps.Proof.Completes.Eval
import Stateless.Steps.Proof.Tables
import Nunatak.Engine.Proof.Check.Complete
/-! # An honest proof on fixed answers

On fixed answers, the second verifier derives the prover's coins from its levels, each coin is no node, and the final test
passes if the relations hold. -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64 LevelVals FinalPair relCap Check.Holds Check.count)
open Nunatak.Engine.Check.Field (level pair₁ pair₂ test)
open Stateless.Sessions (Index Item Poly Tag Claims)

/-- A session among three parties that follow the steps, on fixed answers: the hook's oracles and values under keys are
functions, it changes nothing at step 5, and the session follows the rules. -/
structure Scene (P : Setup) (Q : Type) (R : Q → Type) where
  (h : Hook P Q R Unit) (o : (x : Q) → R x)
  (ro : (x : Call P) → Call.Reply P x) (dr : (x : Draw P) → Draw.Reply P x)
  (tags : Dig → Party → Party → Item → Poly → Tag) (six : Ctx → Rounded → Claims)
  (A : Mat) (s : Sess) (l : Dig) (g : Index → Vec 5 (ZMod 8))
  ro_eq : ∀ x, res o (h.ro x) = some (ro x)
  dr_eq : ∀ x, res o (h.draw x) = some (dr x)
  tags_eq : ∀ l p W i, h.dealTags l p W i = pure (tags l p W i)
  unmask_eq : ∀ x V η mac, h.unmask x V η mac = pure (η, mac, ())
  settle_eq : ∀ m o, h.settle m o = o
  six_eq : ∀ x m o, h.step6 x m o = pure (six x o)
  valid : s.Valid

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R)

/-- The weights of a proof. -/
def weights (VP h₀ : B64) : ℕ → P.F.E := fun j => if hj : j < relCap then w.ro (.weights VP h₀) ⟨j, hj⟩ else 0
theorem res_weightsAt (VP h₀ : B64) : res w.o (weightsAt w.h VP h₀) = some (w.weights VP h₀) := by
  rw [weightsAt, res_bind, w.ro_eq]; rfl

/-- The state of the chain of coins: the last hash, the points and the levels so far. -/
abbrev Links (P : Setup) := B64 × (Fin 5 → P.F.E) × (Fin 5 → LevelVals P.F)
/-- One level of the chain. -/
def link (salt : B32) (lv : (Fin 5 → P.F.E) → Fin 5 → LevelVals P.F) (z : Links P) (i : Fin 5) : Links P :=
  let h' : B64 := w.ro (.chain salt z.1 (lv z.2.1 i))
  (h', update z.2.1 i (w.ro (.point h')).1, update z.2.2 i (lv z.2.1 i))
/-- The levels, coins and weights of the chain. -/
def chained (salt : B32) (VP : B64) (lv : (ℕ → P.F.E) → (Fin 5 → P.F.E) → Fin 5 → LevelVals P.F) :
    (Fin 5 → LevelVals P.F) × Coins P × (ℕ → P.F.E) :=
  let h₀ : B64 := w.ro (.start salt VP)
  let z := (List.finRange 5).foldl (w.link salt (lv (w.weights VP h₀))) (h₀, 0, 0)
  (z.2.2, (h₀, z.2.1), w.weights VP h₀)

theorem res_chain (salt : B32) (VP : B64) (lv : (ℕ → P.F.E) → (Fin 5 → P.F.E) → Fin 5 → LevelVals P.F) :
    res w.o (chain w.h salt VP lv) = some (w.chained salt VP lv) := by
  rw [chain, res_bind, w.ro_eq, Option.bind_some, res_bind, res_weightsAt, Option.bind_some, res_bind,
    res_foldlM _ _ (w.link salt (lv (w.weights VP (w.ro (.start salt VP))))) _ _ fun z i => by
      simp only [res_bind, w.ro_eq, Option.bind_some]; rfl]
  rfl

variable (salt : B32) (lv : (Fin 5 → P.F.E) → Fin 5 → LevelVals P.F)
theorem links_other (l : List (Fin 5)) (z : Links P) {i : Fin 5} (hi : i ∉ l) :
    (l.foldl (w.link salt lv) z).2.1 i = z.2.1 i ∧ (l.foldl (w.link salt lv) z).2.2 i = z.2.2 i := by
  induction l generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [List.foldl_cons, (ih _ hi.2).1, (ih _ hi.2).2]
    exact ⟨update_of_ne hi.1 .., update_of_ne hi.1 ..⟩

theorem links_again (ms : Fin 5 → LevelVals P.F) (l : List (Fin 5)) (hl : l.Nodup) (z : Links P)
    (h : ∀ i ∈ l, ms i = (l.foldl (w.link salt lv) z).2.2 i) :
    l.foldl (w.link salt fun _ => ms) z = l.foldl (w.link salt lv) z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have e : ms a = lv z.2.1 a := by
      rw [h a (by simp), List.foldl_cons, (w.links_other salt lv l _ hl.1).2]; exact update_self ..
    have e' : w.link salt (fun _ => ms) z a = w.link salt lv z a := by simp only [link]; rw [e]
    rw [List.foldl_cons, List.foldl_cons, e']
    exact ih hl.2 _ fun i hi => h i (by simp [hi])

theorem links_level (hr : ∀ p p' i, (∀ k < i, p k = p' k) → lv p i = lv p' i) (l : List (Fin 5)) (hl : l.Pairwise (· < ·))
    (z : Links P) : ∀ i ∈ l, (l.foldl (w.link salt lv) z).2.2 i = lv (l.foldl (w.link salt lv) z).2.1 i := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [List.foldl_cons, (w.links_other salt lv l _ fun h => (hl.1 _ h).false).2]
      refine (update_self ..).trans (hr _ _ _ fun k hk => ?_)
      rw [(w.links_other salt lv l _ fun h => (hl.1 _ h).asymm hk).1]
      exact (update_of_ne hk.ne ..).symm
    · exact ih hl.2 _ i hi

theorem links_point (l : List (Fin 5)) (hl : l.Nodup) (z : Links P) :
    ∀ i ∈ l, ∀ x, (l.foldl (w.link salt lv) z).2.1 i ≠ P.F.nd x := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [List.foldl_cons, (w.links_other salt lv l _ hl.1).1]
      simp only [link, update_self]
      exact Subtype.property (p := fun y => ∀ x, y ≠ P.F.nd x) _
    · exact ih hl.2 _ i hi

variable (k₁ k₂ : KeyName) (VP : B64) (T₁ T₂ : Side)
/-- The prover's chain. -/
def proof : (Fin 5 → LevelVals P.F) × Coins P × (ℕ → P.F.E) :=
  w.chained salt VP fun wt pts => level P.F T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2 wt (w.dr (.proofOne k₁ VP)) (w.dr (.proofTwo k₂ VP)) pts
/-- The prover's levels and coins. -/
def levels : Fin 5 → LevelVals P.F := (w.proof salt k₁ k₂ VP T₁ T₂).1
def coins : Coins P := (w.proof salt k₁ k₂ VP T₁ T₂).2.1
/-- The verifiers' pairs. -/
def pairOne : FinalPair P.F :=
  let c := w.coins salt k₁ k₂ VP T₁ T₂
  pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 (w.weights VP c.1) (w.dr (.proofOne k₁ VP)) c.2
def pairTwo : FinalPair P.F :=
  let c := w.coins salt k₁ k₂ VP T₁ T₂
  pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 (w.weights VP c.1) (w.levels salt k₁ k₂ VP T₁ T₂) (w.dr (.proofTwo k₂ VP)) c.2

theorem res_prove : res w.o (prove w.h k₁ k₂ salt VP T₁ T₂) = some (w.levels salt k₁ k₂ VP T₁ T₂, w.coins salt k₁ k₂ VP T₁ T₂) := by
  simp only [prove, res_bind, w.dr_eq, res_chain, Option.bind_some]; rfl

theorem ev_verifyOne : ev w.o (verifyOne w.h k₁ VP (w.coins salt k₁ k₂ VP T₁ T₂) T₁) = some (w.pairOne salt k₁ k₂ VP T₁ T₂) := by
  have hp : ∀ j x, (w.coins salt k₁ k₂ VP T₁ T₂).2 j ≠ P.F.nd x := fun j =>
    w.links_point salt _ _ (List.nodup_finRange 5) _ j (List.mem_finRange j)
  rw [verifyOne, ev_bind, ev_need _ hp]
  simp only [ev_bind, ev_lift, w.dr_eq, res_weightsAt, Option.bind_some]; rfl

theorem res_verifyTwo : res w.o (verifyTwo w.h k₂ salt VP (w.levels salt k₁ k₂ VP T₁ T₂) T₂) =
    some (w.pairTwo salt k₁ k₂ VP T₁ T₂, w.coins salt k₁ k₂ VP T₁ T₂) := by
  have e : w.chained salt VP (fun _ _ => w.levels salt k₁ k₂ VP T₁ T₂) = w.proof salt k₁ k₂ VP T₁ T₂ := by
    simp only [chained, proof]
    rw [w.links_again salt _ (w.levels salt k₁ k₂ VP T₁ T₂) _ (List.nodup_finRange 5) _ fun _ _ => rfl]
  simp only [verifyTwo, res_bind, w.dr_eq, res_chain, Option.bind_some, e]; rfl

theorem levels_eq (i : Fin 5) : w.levels salt k₁ k₂ VP T₁ T₂ i = level P.F T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2
    (w.weights VP (w.coins salt k₁ k₂ VP T₁ T₂).1) (w.dr (.proofOne k₁ VP)) (w.dr (.proofTwo k₂ VP)) (w.coins salt k₁ k₂ VP T₁ T₂).2 i :=
  w.links_level salt _ (fun p p' i h => by
    funext a
    simp only [level]
    rw [Nunatak.Engine.Check.levelReads _ _ _ _ _ _ _ _ _ _ p p' i h]) _ (List.pairwise_lt_finRange 5) _ i (List.mem_finRange i)

/-- A level has no value past its count. -/
theorem levels_fit (i : Fin 5) (p : Fin 128) (hp : ¬ (p : ℕ) < Check.count T₁.1.sum i) : w.levels salt k₁ k₂ VP T₁ T₂ i p = 0 := by
  rw [levels_eq, level, Nunatak.Engine.Check.level, if_neg hp]

open Nunatak.Engine in
/-- If the relations hold, the test passes. -/
theorem passes (he : T₂.1 = T₁.1) (hs : T₁.1.sum ≤ 2 ^ 20) (hh : Check.Holds T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2) :
    test P.F (w.pairOne salt k₁ k₂ VP T₁ T₂) (w.pairTwo salt k₁ k₂ VP T₁ T₂) := by
  obtain ⟨-, hf, hc, -⟩ := sizes_of_le hs
  have e : (fun i => Check.Field.vals P.F (w.levels salt k₁ k₂ VP T₁ T₂ i)) = _ := funext fun i => funext fun p => show _ =
      Check.level (Check.Field.ofBit P.F) (Check.Field.nodes P.F) T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2
        (w.weights VP (w.coins salt k₁ k₂ VP T₁ T₂).1) (Check.Field.stream P.F (w.dr (.proofOne k₁ VP))) (w.dr (.proofTwo k₂ VP))
        (w.coins salt k₁ k₂ VP T₁ T₂).2 i p by
    unfold Check.Field.vals
    split_ifs with hp
    · rw [levels_eq]; rfl
    · rw [Check.level, if_neg (by have := hc i i.isLt; omega)]
  simp only [pairOne, pairTwo, test, pair₁, pair₂, e, he]
  refine Check.complete _ _ (fun a ha b hb hab => ?_) _ hf _ _ _ _ hh _ _ _ _
  simp only [Set.mem_Iio] at ha hb
  simp only [Check.Field.nodes, dif_pos ha, dif_pos hb] at hab
  exact congrArg Fin.val (P.F.nd_inj hab)
end Scene
end Stateless.Steps.Honest
