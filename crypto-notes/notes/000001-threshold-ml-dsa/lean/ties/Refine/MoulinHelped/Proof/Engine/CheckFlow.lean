import Refine.MoulinHelped.Core.Statement.Readings.Fields
import Refine.MoulinHelped.Proof.Engine.Round
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Proof.BytePack
import MoulinHelped.Proof.Game.Field.Small
open Moulin MoulinMajority MoulinMajority.Check MoulinHelped
/-! # The model's check, round by round -/
noncomputable section
namespace Refine.Helped.Check
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (P : Plan) (t : MoulinHelped.Task G) (i : Party G) (seen : List OpenedRelation) (n : ℕ)

/-- The element of eight values from place n on. -/
def quadAt (v : ℕ → Fp) (n : ℕ) : Kp := ofCoords fun c => v (n + c)
/-- The check's own plain values at party i. -/
def own (o : PartyState G) (k : ℕ) : Fp := (P.points t i o false (P.signs + P.masks + k)).1
theorem quad_own (o : PartyState G) (k : ℕ) : P.quad (P.eval t i o) k = quadAt (own P t i o) k := by
  unfold Plan.quad quadAt own; congr 1; funext c; rw [Nat.add_assoc]; rfl
/-- A message that lists x from the parties s, with tags from the parties echo. -/
def lists (s echo : Finset (Party G)) (x : PartyState G → Vals) : Outgoing G (PartyState G) :=
  { body := fun o => { entry := fun _ => if i ∈ s then x o else 0 }, echo := echo, lists := i ∈ s }
/-- A message that sums the elements x. -/
def shows (n count : ℕ) (x : PartyState G → ℕ → Kp) : Outgoing G (PartyState G) := { body := fun o => { sum := o.padded t i n count (flatten (x o)) } }
def sumsOf (r : Broadcast G) : Sums := fun m => (wide (skip (8 * m, 0) r.sum)).1
/-- The coins that the entries l open, if they fit. -/
def coinOf (l : Party G → Vals) : Option (Kp × Kq) := (fit G.point t.dealers.toFinset t.f l).map fun c => wide (c 0)
/-- The tests of degree and of the last product on the entries l. -/
def Passes (l : Party G → Vals) : Prop := (∃ v ∈ fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (l j),
  (wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1) ∧ (fit G.point t.parties t.f fun j => cut (8, 16) (l j)).isSome
variable (r₀ : Kp × Kq) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp) (o : PartyState G)
def claim1 : Pairs := combined (P.eval t i o) r₀.1 seen
def claim3 : Pairs := (P.second.folded (claim1 P t i seen r₀ o) (fun m => quadAt (own P t i o) (24 + 8 * m)) τ₂ r₁).cons
  (quadAt (own P t i o) (16 * P.k1 + 8)) (quadAt (own P t i o) (16 * P.k1 + 16))
def claim5 : Pairs := P.fourth.folded (claim3 P t i seen r₀ τ₂ r₁ o) (fun m => quadAt (own P t i o) (16 * P.k1 + 24 + 8 * m)) τ₄ r₂
/-- The entry of the last list. -/
def gateOf : Vals := let c := claim5 P t i seen r₀ τ₂ r₁ τ₄ r₂ o
  cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true)) (if i ∈ t.dealers.toFinset then cut (32, 0) (ofP (flatten
    (nth ![c.x 0, c.y 0, c.z, (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))).1]))) else 0)
/-- k j is the rest of the check after the reply to step j, and c j the check from step j on. -/
def k6 (_ : Broadcast G) (l : Party G → Vals) : PreCommit G Unit := if Passes t l then .done () else .fail
def c6 : PreCommit G Unit := .send (lists i t.parties t.parties (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂)) (k6 t)
def k5 (_ : Broadcast G) (l : Party G → Vals) : PreCommit G Unit :=
  (coinOf t l).elim .fail fun r => if ∀ e ∈ Icc 1 P.k2, r.1 ≠ (e : Kp) then c6 P t i seen r₀ τ₂ r₁ τ₄ r.1 else .fail
def c5 : PreCommit G Unit := .send (lists i t.dealers.toFinset ∅ fun o => narrow (quadAt (own P t i o) 16, 0)) (k5 P t i seen r₀ τ₂ r₁ τ₄)
def k4 (r : Broadcast G) (_ : Party G → Vals) : PreCommit G Unit := c5 P t i seen r₀ τ₂ r₁ (sumsOf r)
def c4 : PreCommit G Unit := .send (shows t i (n + 3) (16 * P.k2) fun o => P.fourth.masked (claim3 P t i seen r₀ τ₂ r₁ o)
  fun m => quadAt (own P t i o) (16 * P.k1 + 24 + 8 * m)) (k4 P t i seen r₀ τ₂ r₁)
def k3 (_ : Broadcast G) (l : Party G → Vals) : PreCommit G Unit := (coinOf t l).elim .fail fun r => c4 P t i seen n r₀ τ₂ r.1
def c3 : PreCommit G Unit := .send (lists i t.dealers.toFinset ∅ fun o => narrow (quadAt (own P t i o) 8, 0)) (k3 P t i seen n r₀ τ₂)
def k2 (r : Broadcast G) (_ : Party G → Vals) : PreCommit G Unit := c3 P t i seen n r₀ (sumsOf r)
def c2 : PreCommit G Unit := .send (shows t i (n + 1) (16 * P.k1 - 16) fun o => P.second.masked (claim1 P t i seen r₀ o)
  fun m => quadAt (own P t i o) (24 + 8 * m)) (k2 P t i seen n r₀)
def k1 (_ : Broadcast G) (l : Party G → Vals) : PreCommit G Unit := (coinOf t l).elim .fail (c2 P t i seen n)
def c1 : PreCommit G Unit := .send (lists i t.dealers.toFinset ∅ fun o => narrow (quadAt (own P t i o) 0, (wide (P.points t i o false)).2))
  (k1 P t i seen n)

theorem check_eq : P.check t i seen n = c1 P t i seen n := by
  have b {α β : Type} (x : PreCommit G α) (f : α → PreCommit G β) : x >>= f = x.bind f := rfl
  have p {α : Type} (a : α) : (pure a : PreCommit G α) = .done a := rfl
  have m {α β : Type} (x : PreCommit G α) (f : α → β) : f <$> x = x.bind fun a => .done (f a) := rfl
  simp only [Plan.check, openCoin, foldRound, listing, exchange, fitted, require, b, p, m, PartySteps.bind, quad_own, c1, lists]
  congr 1; funext _ l
  unfold k1 coinOf
  cases fit G.point t.dealers.toFinset t.f l with
  | none => rfl
  | some v₀ =>
    simp only [Option.elim, Option.map, PartySteps.bind, c2, shows]
    congr 1; funext r₂ _; simp only [k2, c3, lists]; congr 1; funext _ l
    unfold k3 coinOf
    cases fit G.point t.dealers.toFinset t.f l with
    | none => rfl
    | some v₁ =>
      simp only [Option.elim, Option.map, PartySteps.bind, c4, shows]
      congr 1; funext r₄ _; simp only [k4, c5, lists]; congr 1; funext _ l
      unfold k5 coinOf
      cases fit G.point t.dealers.toFinset t.f l with
      | none => rfl
      | some v₂ =>
        simp only [Option.elim, Option.map, PartySteps.bind]
        by_cases h : ∀ e ∈ Icc 1 P.k2, (wide (v₂ 0)).1 ≠ (e : Kp)
        · rw [if_pos h, if_pos h]
          simp only [PartySteps.bind, c6, lists]
          congr 1; funext _ l
          unfold k6 Passes
          cases fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (l j) with
          | none => simp [PartySteps.bind]
          | some v =>
            cases fit G.point t.parties t.f fun j => cut (8, 16) (l j) <;> simp only [PartySteps.bind] <;> split_ifs <;>
              simp_all [PartySteps.bind]
        · rw [if_neg h, if_neg h]; rfl

/-! ## The entry of the last list as bytes -/
variable {t}
theorem gate_other : MoulinHelped.pack [(false, 8), (true, 16)] (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o) =
    MoulinHelped.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true)) :=
  Byte.pack_congr _ _ _ (fun _ hk => if_pos hk) fun _ hk => if_pos hk
theorem gate_dealer (h : i ∈ t.dealers) : let c := claim5 P t i seen r₀ τ₂ r₁ τ₄ r₂ o
    MoulinHelped.pack [(false, 8), (true, 16), (false, 24), (false, 8)] (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o) =
    MoulinHelped.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true)) ++
      (MoulinHelped.pack [(false, 24)] (ofP (flatten (nth ![c.x 0, c.y 0, c.z]))) ++
        MoulinHelped.pack [(false, 8)] (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))) := by
  intro c
  have split (v : Vals) : MoulinHelped.pack [(false, 8), (true, 16), (false, 24), (false, 8)] v = MoulinHelped.pack [(false, 8), (true, 16)] v ++
      (MoulinHelped.pack [(false, 24)] (skip (8, 16) v) ++ MoulinHelped.pack [(false, 8)] (skip (32, 16) v)) := by
    simp only [MoulinHelped.pack, List.append_nil, List.append_assoc]; rfl
  rw [split]
  refine congrArg₂ _ (Byte.pack_congr _ _ _ (fun k hk => if_pos hk) fun k hk => if_pos hk) (congrArg₂ _
    (Byte.pack_congr _ _ _ (fun k hk => ?_) fun k hk => absurd hk (Nat.not_lt_zero k))
    (Byte.pack_congr _ _ _ (fun k hk => ?_) fun k hk => absurd hk (Nat.not_lt_zero k)))
  · have hk : k < 24 := hk
    simp only [gateOf, skip, cat, cut, ofP, List.mem_toFinset, h, if_true, if_neg (show ¬ 8 + k < 8 by omega),
      Nat.add_sub_cancel_left, if_pos (show k < 32 by omega), flatten]
    interval_cases k <;> rfl
  · have hk : k < 8 := hk
    simp only [gateOf, skip, cat, cut, ofP, List.mem_toFinset, h, if_true, if_neg (show ¬ 32 + k < 8 by omega),
      if_pos (show 32 + k - 8 < 32 by omega), flatten, fitSum, wide_narrow]
    interval_cases k <;> rfl
/-! ## Entries end with their forms -/
theorem cut_narrow (y : Kp × Kq) : cut (8, 16) (narrow y) = narrow y := by rw [← narrow_wide, wide_narrow]
theorem cut_narrow_zero (y : Kp) : cut (8, 0) (narrow (y, 0)) = narrow (y, 0) := by
  funext k; have := congrFun (cut_narrow (y, 0)) k
  refine Prod.ext (show (cut (8, 16) (narrow (y, 0)) k).1 = _ by rw [this]) ?_
  simp [cut, narrow, nth]
theorem cut_gate : cut (if i ∈ t.dealers then (40, 16) else (8, 16)) (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o) =
    gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o := by
  funext k
  by_cases h : i ∈ t.dealers <;> simp only [gateOf, cut, cat, ofP, h, List.mem_toFinset, if_true, if_false] <;>
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega
end Refine.Helped.Check
