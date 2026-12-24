import Graupel.Proof.Top.MirTop
import Graupel.Turns.Whole.Proof.MirShift
import Graupel.Turns.Whole.Proof.MirTopRel
open Common.Hop Graupel.Proof Graupel.Reductions
/-! Graupel with tokens: the first step of both games, and the tables of a family. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under host_on)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α : Type}
open Graupel.Proof.Up (first_under first_on fix_comp)
open Graupel.Proof.Two.Up (start)
variable (F Z) in
def dealt (t : Table) (share : Party → RQ) (s1 : Party → Vec 5 Fq) (K : Party × Party → Key) (i : Party) : State E :=
  ⟨⟨i, Z.f + 1, Z.N, t, F.hash (.inr (.key t.toPublished Z)), share i, fun j => K (min i j, max i j)⟩, s1 i, fun _ => .idle,
    fun _ => none⟩
variable (Z) in
def shares (κ : Keys) (a : Fin Z.f → RQ) (i : Party) : RQ := ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k
variable (Z) in
/-- The dealer's shares of s1, which form 3 alone reads. -/
def parts (κ : Keys) (b : Fin Z.f → Vec 5 Fq) (i : Party) : Vec 5 Fq :=
  if Z.exact then modq κ.s.1 + ∑ k, ((i.val + 1 : ℕ) : Fq) ^ (k.val + 1) • b k else 0
variable (Z) in
/-- The layer's shares of 0. -/
def zeros (b : Fin Z.f → Vec 5 Fq) (i : Party) : Vec 5 Fq :=
  if Z.exact then ∑ k, ((i.val + 1 : ℕ) : Fq) ^ (k.val + 1) • b k else 0
/-- A shift of the coefficients turns the layer's shares of 0 into the dealer's shares of s1. -/
theorem parts_shift (few : #C ≤ Z.f) (κ : Keys) : ∃ d : Fin Z.f → Vec 5 Fq, ∀ b i,
    (Z.exact → parts Z κ (b + d) i = away C i • modq κ.s.1 + zeros Z b i) ∧ (i ∈ C → parts Z κ (b + d) i = zeros Z b i) := by
  obtain ⟨c, e⟩ := away_sum C few
  refine ⟨fun k => c k • modq κ.s.1, fun b i => ?_⟩
  have exact (u : Z.exact) : parts Z κ (b + fun k => c k • modq κ.s.1) i = away C i • modq κ.s.1 + zeros Z b i := by
    rw [parts, zeros, if_pos u, if_pos u, e, add_smul, one_smul, sum_smul, add_assoc, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [Pi.add_apply, smul_add, mul_smul, add_comm])
  refine ⟨exact, fun m => ?_⟩
  by_cases u : Z.exact
  · rw [exact u, away_bad m, zero_smul, zero_add]
  · rw [parts, zeros, if_neg u, if_neg u]
theorem avg_shift {V : Type} [Fintype V] [AddCommGroup V] (d : V) (X : V → ℝ≥0∞) :
    avg (unif V) X = avg (unif V) fun b => X (b + d) :=
  (congrArg (avg · X) (unif_equiv (Equiv.addRight d)).symm).trans (Hyb.avg_map ..)
/-- The store after the layer's first message, which adds no error. -/
def held (E : Evaluator) (Z : Sizes) (C : Finset Party) : Two.Up.Tokens.Held.State (setup E Z C) (Vec 5 Fq) :=
  (Two.Up.Tokens.Held.State.start.add (rosters E Z C) 0).2
def floor (E : Evaluator) (Z : Sizes) (C : Finset Party) : Under E Z C :=
  ⟨⟨some 0, 0, fun _ => .none, 0, fun _ _ => .new, []⟩, [], fun _ => .new, fun _ => none⟩
namespace Ground
variable (G : Ground F Z C)
/-- Graupel's oracles at the tables. -/
abbrev dealer (z : Graupel.Oracle) : z.Ans := G.ora (.inl z)
theorem fixed_ora (p : Prog Graupel.Oracle Graupel.Oracle.Ans α) :
    fixed G.cells (p.via fun z => call (Sum.inl (Sum.inl z))) = fixed G.dealer p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem left_first (X) : avg G.leftGame.first X = avg (fixed G.dealer keyGen) fun κ => avg (unif (Fin Z.f → RQ)) fun a =>
    avg (unif (Party × Party → Key)) fun K => avg (unif (Fin Z.f → Vec 5 Fq)) fun b =>
      let s := dealt F Z κ.table (shares Z κ a) (parts Z κ b) K
      X ((κ.table, fun i => if i ∈ C then some (s i) else none), ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩, []) := by
  refine (congrArg (avg · X) ((first_on ..).trans ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans
    (congrArg _ (G.fixed_ora _))))))).trans ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) (fixed_bind ..)).trans ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun κ => ?_)))
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun K =>
    (Hyb.avg_bind' ..).trans (congrArg _ (funext fun b => avg_pure ..))))))
theorem keyGen_below : (fixed G.dealer keyGen).map Keys.below = fixed G.low.top (start engine) := by
  have draw {Z β γ : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) (f : β → Prog Z V γ) :
    fixed g (sample p >>= f) = p.bind fun b => fixed g (f b) := rfl
  have ask {Z γ : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) (f : V z → Prog Z V γ) :
    fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  unfold keyGen start
  simp only [draw, ask, fixed_pure, PMF.map_bind, PMF.pure_map, Two.Sign.holder, PMF.bind_bind, PMF.bind_map]
  rfl
theorem keyGen_table {κ : Keys} (h : κ ∈ (fixed G.dealer keyGen).support) : Table.above ⟨κ.below.table.toPublic,
    G.dealer (.expandA κ.table.ρ), G.dealer (.halvesSk κ.table.seed), G.dealer (.halvesOk κ.table.seed)⟩ = κ.table := by
  iterate 9 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  rfl
theorem ops_first (Y) : avg G.low.ops.first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    let z := (rosters E Z C).targets.shared ((setup E Z C).whole κ) a
    Y ((κ.table, z.1), ((κ, (.start, z.2), []), fun _ => .new, fun _ => none), []) := by
  have reads : Up.Reads G.low.top G.low.inner fun z => Wide.Tokens.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  refine (first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ?_))
  refine (val_map ..).trans ((val_serve ..).trans ((val_bind ..).trans ((Up.val_via reads ..).trans ?_)))
  exact congrArg _ (funext fun κ => (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => val_pure ..))))
theorem below_add (κ : Up.Keys engine) (d) (Φ) : avg (G.low.beneath.host (.pass (.add 0))
      ((κ.table, ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩), ((κ, (.start, d), []), fun _ => .new, fun _ => none), [])) Φ =
    Φ (some (Two.Up.Tokens.Held.State.start (Y := Vec 5 Fq) |>.add (rosters E Z C) 0).1, (κ.table, (floor E Z C).mem),
      ((κ, (held E Z C, d), []), fun _ => .new, fun _ => none), []) := by
  refine (avg_under ..).trans ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (if_pos ⟨rfl, rfl⟩)).trans ?_))
  refine (val_map ..).trans ((val_call G.low.above (Sum.inl (.pass (.add 0))) ..).trans ?_)
  exact (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans (val_pure ..)))))
/-- The same tables with other keys. -/
def again (κ : Keys) (a : Fin Z.f → RQ) (K : Party × Party → Key) (b : Fin Z.f → Vec 5 Fq) : Ground F Z C := { G with
  keys := κ.below, store := (held E Z C, ((rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a).2), pairs := K
  offset := zeros Z b }
theorem held_e : (held E Z C).e = 0 ∧ (held E Z C).lists = 0 := by
  unfold held Two.Up.Tokens.Held.State.add; split_ifs <;> exact ⟨rfl, rfl⟩
theorem again_T (κ a K b) : (G.again κ a K b).low.T = κ.below.table := by
  show Up.Held.added κ.below.table (held E Z C).e = _
  rw [held_e.1, Up.Held.added, add_zero]
theorem again_table (κ a K b) : (G.again κ a K b).table = κ.table := congrArg Table.above (G.again_T κ a K b)
theorem again_cells (κ a K b) : (G.again κ a K b).cells = G.cells := by
  funext z; rcases z with (z | _) | ⟨_, z | z⟩ <;> first | (cases z <;> rfl) | rfl
theorem again_low (κ a K b) : (G.again κ a K b).low.cells = G.low.cells := by funext z; cases z <;> rfl
theorem again_dealt {κ : Keys} (short : (rosters E Z C).Short κ.below κ.below.table) (a K b) : (G.again κ a K b).Dealt :=
  ⟨fun _ a b => Option.isSome_iff_exists.2 ⟨_, if_pos ⟨rfl, rfl, a, b⟩⟩, held_e.2, (G.again_T κ a K b).symm ▸ short⟩
theorem rel_first (κ a K b) {s1 : Party → Vec 5 Fq} (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) :
    (G.again κ a K b).Rel ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F Z κ.table (shares Z κ a) s1 K, ()⟩ []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F Z κ.table
        ((rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a).1 (zeros Z b) K, fun _ => ⟨0, 0⟩⟩ (floor E Z C) := by
  refine ⟨rfl, (G.again_table ..).symm, fun i => ?_, fun i r x o n m => ?_, ?_, Nat.zero_le _,
    ⟨congrArg some held_e.1.symm, Nat.zero_le _, fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, nofun, nofun, nofun⟩,
    fun i hi => ⟨?_, ?_⟩, nofun⟩
  · exact ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact mem_toList.1 a, fun m => List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩⟩
  · obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  · refine (congrArg _ (Set.eq_empty_of_forall_notMem ?_)).trans_le (Set.ncard_empty _ ▸ Nat.zero_le _)
    rintro _ ⟨_, _, _, _, _, _, ⟨_, _, m⟩, -⟩
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  · exact congrArg (fun x : RQ => dealt F Z κ.table (fun _ => x) (zeros Z b) K i) (if_neg hi)
  · by_cases lt : i.val < Z.N
    · refine .inl ⟨?_, part i, fun _ => trivial, nofun, fun _ _ => False.elim, fun _ _ _ _ => False.elim⟩
      unfold secrets name
      rw [again_table]
      have e : (G.again κ a K b).store.2.disk 0 0 i = some (shares Z κ a i) := if_pos ⟨rfl, rfl, lt, hi⟩
      rw [e]; rfl
    · exact .inr ⟨Nat.not_lt.1 lt, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
/-- The adversary gets the same states of corrupt parties in both games. -/
theorem given_eq (κ : Keys) (a K b) {s1 : Party → Vec 5 Fq} (part : ∀ i ∈ C, s1 i = zeros Z b i) :
    (fun i => if i ∈ C then some (dealt F Z κ.table (shares Z κ a) s1 K i) else none) = fun i => if i ∈ C then some
      (dealt (E := E) F Z κ.table ((rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a).1 (zeros Z b) K i) else none := by
  funext i
  split_ifs with u
  · exact congrArg₂ (fun (x : RQ) y => some (dealt F Z κ.table (fun _ => x) (fun _ => y) K i)) (if_pos u).symm (part i u)
  · rfl
end Ground
end Graupel.Turns.Whole.Mirror
