import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.CheckFit
import Refine.MoulinMajorityFull.Proof.StreamKept
import MoulinMajority.Proof.AlgVals
import MoulinMajority.Proof.Packed.Base
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (P : Plan) (t : MoulinMajority.Task G) (i : Party G) (seen : List OpenedRelation) (n : ℕ)

def own (o : PartyState G) (k : ℕ) : Moulin.Fp := (P.points t i o false (P.signs + P.masks + k)).1
theorem quad_own (o : PartyState G) (k : ℕ) : P.quad (P.eval t i o) k = quadAt (own P t i o) k := by
  unfold Plan.quad quadAt own; congr 1; funext c; rw [Nat.add_assoc]; rfl
def lists (s echo : Finset (Party G)) (x : PartyState G → Vals) : Outgoing G (PartyState G) :=
  { body := fun o => { entry := fun _ => if i ∈ s then x o else 0 }, echo := echo, lists := i ∈ s }
def shows (n count : ℕ) (x : PartyState G → ℕ → E4) : Outgoing G (PartyState G) := { body := fun o => { sum := o.padded t i n count (flatten (x o)) } }
def sumsOf (r : Broadcast G) : Sums := fun m => (wide (skip (8 * m, 0) r.sum)).1
def coinOf (l : Party G → Vals) : Option (E4 × Kq) := (fit G.point t.dealers.toFinset t.f l).map fun c => wide (c 0)
def Passes (l : Party G → Vals) : Prop := (∃ v ∈ fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (l j),
  (wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1) ∧ (fit G.point t.parties t.f fun j => cut (8, 16) (l j)).isSome
variable (r₀ : E4 × Kq) (τ₂ : Sums) (r₁ : E4) (τ₄ : Sums) (r₂ : E4) (o : PartyState G)
def claim1 : Pairs := combined (P.eval t i o) r₀.1 seen
def claim3 : Pairs := (P.second.folded (claim1 P t i seen r₀ o) (fun m => quadAt (own P t i o) (24 + 8 * m)) τ₂ r₁).cons
  (quadAt (own P t i o) (16 * P.k1 + 8)) (quadAt (own P t i o) (16 * P.k1 + 16))
def claim5 : Pairs := P.fourth.folded (claim3 P t i seen r₀ τ₂ r₁ o) (fun m => quadAt (own P t i o) (16 * P.k1 + 24 + 8 * m)) τ₄ r₂
def gateOf : Vals := let c := claim5 P t i seen r₀ τ₂ r₁ τ₄ r₂ o
  cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true)) (if i ∈ t.dealers.toFinset then cut (32, 0) (ofP (flatten
    (nth ![c.x 0, c.y 0, c.z, (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))).1]))) else 0)
def c6 : PreCommit G Unit := .send (lists i t.parties t.parties (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂)) fun _ l => if Passes t l then .done () else .fail
def c5 : PreCommit G Unit := .send (lists i t.dealers.toFinset ∅ fun o => narrow (quadAt (own P t i o) 16, 0)) fun _ l =>
  (coinOf t l).elim .fail fun r => if ∀ e ∈ Icc 1 P.k2, r.1 ≠ (e : E4) then c6 P t i seen r₀ τ₂ r₁ τ₄ r.1 else .fail
def c4 : PreCommit G Unit := .send (shows t i (n + 3) (16 * P.k2) fun o => P.fourth.masked (claim3 P t i seen r₀ τ₂ r₁ o)
  fun m => quadAt (own P t i o) (16 * P.k1 + 24 + 8 * m)) fun r _ => c5 P t i seen r₀ τ₂ r₁ (sumsOf r)
def c3 : PreCommit G Unit := .send (lists i t.dealers.toFinset ∅ fun o => narrow (quadAt (own P t i o) 8, 0)) fun _ l =>
  (coinOf t l).elim .fail fun r => c4 P t i seen n r₀ τ₂ r.1
def c2 : PreCommit G Unit := .send (shows t i (n + 1) (16 * P.k1 - 16) fun o => P.second.masked (claim1 P t i seen r₀ o)
  fun m => quadAt (own P t i o) (24 + 8 * m)) fun r _ => c3 P t i seen n r₀ (sumsOf r)
def c1 : PreCommit G Unit := .send (lists i t.dealers.toFinset ∅ fun o => narrow (quadAt (own P t i o) 0, (wide (P.points t i o false)).2))
  fun _ l => (coinOf t l).elim .fail (c2 P t i seen n)

theorem check_eq : P.check t i seen n = c1 P t i seen n := by
  have b {α β : Type} (x : PreCommit G α) (f : α → PreCommit G β) : x >>= f = x.bind f := rfl
  have p {α : Type} (a : α) : (pure a : PreCommit G α) = .done a := rfl
  have m {α β : Type} (x : PreCommit G α) (f : α → β) : f <$> x = x.bind fun a => .done (f a) := rfl
  simp only [Plan.check, openCoin, foldRound, listing, exchange, fitted, require, b, p, m, PartySteps.bind, quad_own, c1, lists, coinOf]
  congr 1; funext _ l
  cases fit G.point t.dealers.toFinset t.f l with
  | none => rfl
  | some v₀ =>
    simp only [Option.elim, Option.map, PartySteps.bind, c2, shows, c3, lists, coinOf]
    congr 1; funext r₂ _; congr 1; funext _ l
    cases fit G.point t.dealers.toFinset t.f l with
    | none => rfl
    | some v₁ =>
      simp only [Option.elim, Option.map, PartySteps.bind, c4, shows, c5, lists, coinOf]
      congr 1; funext r₄ _; congr 1; funext _ l
      cases fit G.point t.dealers.toFinset t.f l with
      | none => rfl
      | some v₂ =>
        simp only [PartySteps.bind]
        by_cases h : ∀ e ∈ Icc 1 P.k2, (wide (v₂ 0)).1 ≠ (e : E4)
        · rw [if_pos h, if_pos h]
          simp only [PartySteps.bind, c6, lists]
          congr 1; funext _ l
          unfold Passes
          cases fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (l j) with
          | none => simp [PartySteps.bind]
          | some v =>
            cases fit G.point t.parties t.f fun j => cut (8, 16) (l j) <;> simp only [PartySteps.bind] <;> split_ifs <;>
              simp_all [PartySteps.bind]
        · rw [if_neg h, if_neg h]; rfl

def Apart (ls : List (Party G)) (f : ℕ) : Prop :=
  ls.Nodup ∧ Set.InjOn G.point {j | j ∈ ls} ∧ (∀ j ∈ ls, G.point j ≤ 128) ∧ f + 1 ≤ ls.length
variable {t} {l : Party G → Vals} (hD : Apart t.dealers t.f)
include hD
theorem coin_some {s : ℕ × ℕ} (hl : ∀ j ∈ t.dealers, l j = cut s (l j)) (h1 : Cols G.point t.dealers t.f s.1 fun j k => (l j k).1)
    (h2 : Cols G.point t.dealers t.f s.2 fun j k => (l j k).2) : coinOf t l = some
      (quadAt (fun k => zeroOf G.point t.dealers t.f fun j => (l j k).1) 0,
        coordsq.symm fun k => zeroOf G.point t.dealers t.f fun j => (l j k).2) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((fit_cols G.point t.dealers t.f s hl).2 ⟨h1, h2⟩)
  rw [coinOf, hc, Option.map_some, wide, quadAt]
  simp only [zeroOf, fitted_zero_fst hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hc, fitted_zero_snd hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hc,
    Nat.zero_add]
omit hD in
theorem coin_none {s : ℕ × ℕ} (hl : ∀ j ∈ t.dealers, l j = cut s (l j)) (h : ¬ (Cols G.point t.dealers t.f s.1 (fun j k => (l j k).1) ∧
    Cols G.point t.dealers t.f s.2 fun j k => (l j k).2)) : coinOf t l = none := by
  rw [← fit_cols G.point t.dealers t.f s hl, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  rw [coinOf, h]; rfl
theorem passes_iff (hl : ∀ j ∈ t.dealers, l j = cut (40, 16) (l j)) : Passes t l ↔
    let z (k : ℕ) := zeroOf G.point t.dealers t.f fun j => (l j (8 + k)).1
    (Cols G.point t.dealers t.f 24 (fun j k => (l j (8 + k)).1) ∧ quadAt z 0 * quadAt z 8 = quadAt z 16) ∧
      Cols G.point t.dealers t.f 8 (fun j k => (l j (32 + k)).1) ∧ Cols G.point t.partyList t.f 8 (fun j k => (l j k).1) ∧
      Cols G.point t.partyList t.f 16 fun j k => (l j k).2 := by
  have e1 := fit_cols G.point t.dealers t.f (24 + 8, 0) (l := fun j => skip (8, 16) (l j)) fun j hj => by
    rw [hl j hj]; funext k; simp only [cut, skip]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega
  have e2 := fit_cols G.point t.partyList t.f (8, 16) (l := fun j => cut (8, 16) (l j)) fun j hj => by
    funext k; simp only [cut]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
  rw [show t.partyList.toFinset = t.parties by simp [Task.partyList], cols_congr (col' := fun j k => (l j k).1) _ _ _ _ (fun j k => (cut (8, 16) (l j) k).1) fun j _ k hk => if_pos hk,
    cols_congr (col' := fun j k => (l j k).2) _ _ _ _ (fun j k => (cut (8, 16) (l j) k).2) fun j _ k hk => if_pos hk] at e2
  rw [cols_add, and_iff_left (show Cols _ _ _ 0 _ from fun k hk => absurd hk (Nat.not_lt_zero k))] at e1
  simp only [skip, ← Nat.add_assoc] at e1
  rw [Passes, e2]
  cases hc : fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (l j) with
  | none => rw [hc] at e1; simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at e1; simp; tauto
  | some c =>
    rw [hc] at e1
    have hz (k : ℕ) := fitted_zero_fst hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hc k
    simp only [skip] at hz
    have := e1.1 rfl
    simp only [zeroOf, hz, this.1, this.2, Option.mem_def, Option.some.injEq, exists_eq_left', wide, skip, quadAt, true_and,
      Nat.zero_add]

omit hD
theorem gate_other : MoulinMajority.pack [(false, 8), (true, 16)] (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o) =
    MoulinMajority.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true)) :=
  Byte.pack_congr _ _ _ (fun _ hk => if_pos hk) fun _ hk => if_pos hk
theorem gate_dealer (h : i ∈ t.dealers) : let c := claim5 P t i seen r₀ τ₂ r₁ τ₄ r₂ o
    MoulinMajority.pack [(false, 8), (true, 16), (false, 24), (false, 8)] (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o) =
    MoulinMajority.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true)) ++
      (MoulinMajority.pack [(false, 24)] (ofP (flatten (nth ![c.x 0, c.y 0, c.z]))) ++
        MoulinMajority.pack [(false, 8)] (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))) := by
  intro c
  have split (v : Vals) : MoulinMajority.pack [(false, 8), (true, 16), (false, 24), (false, 8)] v = MoulinMajority.pack [(false, 8), (true, 16)] v ++
      (MoulinMajority.pack [(false, 24)] (skip (8, 16) v) ++ MoulinMajority.pack [(false, 8)] (skip (32, 16) v)) := by
    simp only [MoulinMajority.pack, List.append_nil, List.append_assoc]; rfl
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
theorem cut_narrow (y : E4 × Kq) : cut (8, 16) (narrow y) = narrow y := by rw [← narrow_wide, wide_narrow]
theorem cut_narrow_zero (y : E4) : cut (8, 0) (narrow (y, 0)) = narrow (y, 0) := by
  funext k; have := congrFun (cut_narrow (y, 0)) k
  refine Prod.ext (show (cut (8, 16) (narrow (y, 0)) k).1 = _ by rw [this]) ?_
  simp [cut, narrow, nth]
theorem cut_gate : cut (if i ∈ t.dealers then (40, 16) else (8, 16)) (gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o) =
    gateOf P t i seen r₀ τ₂ r₁ τ₄ r₂ o := by
  funext k
  by_cases h : i ∈ t.dealers <;> simp only [gateOf, cut, cat, ofP, h, List.mem_toFinset, if_true, if_false] <;>
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega
end Refine.MoulinMajorityFull.Check
