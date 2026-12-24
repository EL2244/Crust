import Aggregate.Inner.Proof.GameBase.Rounds
import Aggregate.Unregistered.Statement.Inner.Bool
import Aggregate.Unregistered.Statement.Inner.Front
import Aggregate.Unregistered.Statement.Inner.Link
import Aggregate.Unregistered.Statement.Inner.Machine
open Aggregate.Iop.Inner

set_option linter.unusedSectionVars false

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.InnerGame.Any

open Aggregate.Iop.Inner hiding Rm LinkOut frontA
open Aggregate.Iop.Inner.Trees
open Aggregate.Iop.Inner.Any (Rm LinkOut frontA)

variable {E : Type} [Field E] [Fintype E] (hE : Bits E 256)
include hE

theorem runs_bases (n : ℕ) (rb tp rt : ℕ → E) (dv : E) : Runs (Any.XLink.bases n rb tp rt dv) (n + 5) :=
  runs_check <| ((runs_over (runs_eq hE _) _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_many hE (by norm_num) fun _ => runs_send fun _ => runs_check (runs_ret _)).cast
    (by simp only [List.length_range]; omega)

theorem runs_roots (n : ℕ) (g : Inner.Group) (u pp : ℕ → E) (y P : E) (om : Leaving E) :
    Runs (Any.XLink.roots n g u pp y P om)
    (layerRounds 10 (layers (n + 1)) 7 + (n + 4 + 8 + 2 * (10 + (n + 4) + 4) + 2) + (n + 5)) :=
  ((runs_dense hE (by norm_num) _ _ _).then fun _ => (runs_bot hE _ _ _).then fun _ =>
    runs_send fun _ => runs_check ((runs_bases hE _ _ _ _ _).map _)).cast (by omega)

theorem runs_xlink (n : ℕ) (g : Inner.Group) (xi : ℕ → E) (ll nl : E) : Runs (Any.XLink.xlink n g xi ll nl)
    (1 + layerRounds 6 (layers 5) 8 + 30 + layerRounds 10 (layers (n + 1)) 7 +
      (n + 4 + 8 + 2 * (10 + (n + 4) + 4) + 2) + (n + 5)) :=
  (runs_one hE fun _ => (runs_dense hE (by norm_num) _ _ _).then fun _ => runs_send fun _ =>
    runs_check <| runs_two hE fun _ => (runs_plains hE _ _).then fun _ => runs_send fun _ =>
    runs_check (runs_roots hE _ _ _ _ _ _ _)).cast (by omega)

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Any.Rm K)

theorem runs_r1 (a b : E) : Runs (M.r1 a b) (M.lr + 1) :=
  ((runs_mach (runs_poly hE _) _ _).then fun _ => runs_send fun _ =>
    runs_check (runs_ret _)).cast (by simp)

theorem runs_r2 (h : 3 ≤ M.lmc) (x : ℕ → E) (lt : E) :
    Runs (M.r2 x lt) (layerRounds (M.lmc + 1) (layers 5) 0 + M.lc + 1) :=
  runs_send fun _ => ((runs_denseWith hE (by omega) _).then fun _ =>
    (runs_mach (runs_plain hE) _ _).then fun _ => runs_send fun _ =>
    runs_check (runs_ret _)).cast (by simp only [List.length_range]; omega)

theorem runs_r3 (pc : ℕ → E) (u : E) : Runs (M.r3 pc u) (7 * (M.lc + 1) + 31 + (M.l3 + 2)) :=
  ((runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_over (runs_eq hE _) _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_one hE fun _ => (runs_mach (runs_plain hE) _ _).then fun _ => runs_send fun _ =>
    runs_check <| runs_one hE fun _ => (runs_mach (runs_plain hE) _ _).then fun _ =>
    runs_send fun _ => runs_check (runs_ret _)).cast
    (by simp only [List.length_reverse, List.length_range]; omega)

theorem runs_r45 (h : M.lck = 2) (b lo c) : Runs (M.r45 (E := E) b lo c) (M.lv1 + 2) :=
  (runs_many hE (by omega) fun _ => (runs_mach (runs_plain hE) _ _).then fun _ =>
    runs_send fun _ => runs_check (runs_ret _)).cast (by simp only [List.length_range]; omega)

theorem runs_r6 (h : 3 ≤ M.lm) (η px : ℕ → E) (uv : E) : Runs (M.r6 η px uv)
    (layerRounds M.lm (layers 7) (M.cut + 1) +
      (M.cut + 4 + 8 + 2 * (M.lm + (M.cut + 4) + 4) + 2) + 1) := by
  have e : M.cut + 4 + 4 - (M.cut + 1) = 7 := by omega
  refine (((runs_dense hE h _ _ _).then fun _ => runs_bot hE _ _ _).then fun _ => runs_check <|
    runs_send fun _ => runs_draw (hE.prod (hE.prod hE)) (by norm_num) fun _ => runs_check (runs_ret _)).cast ?_
  rw [e]; omega

attribute [local irreducible] Any.Rm.r6

variable [Algebra K E]

theorem runs_machine_of {xlink : (ℕ → E) → E → E → Prot (Any.LinkOut E)} {x a b c d : ℕ}
    (hx : ∀ u v w, Runs (xlink u v w) x) (h2 : ∀ (u : ℕ → E) v, Runs (M.r2 u v) a)
    (h3 : ∀ (u : ℕ → E) v, Runs (M.r3 u v) b) (h4 : ∀ u v w, Runs (M.r45 (E := E) u v w) c)
    (h6 : ∀ (u v : ℕ → E) w, Runs (M.r6 u v w) d) (t : Items K) :
    Runs (M.machine xlink t) (1 + (M.lr + 1) + x + a + b + c + d) := by
  unfold Any.Rm.machine
  refine Runs.cast (runs_ground (m := d + c + b + a + x + (M.lr + 1)) (hE.fin 14)
    (by norm_num) fun dr => runs_check ?_) (by omega)
  refine Runs.then (runs_r1 hE M _ _) fun _ => ?_
  refine Runs.then (hx _ _ _) fun _ => ?_
  refine Runs.then (h2 _ _) fun _ => ?_
  refine Runs.then (h3 _ _) fun _ => ?_
  refine Runs.then (h4 _ _ _) fun _ => ?_
  exact Runs.cast (Runs.then (h6 _ _ _) fun _ => runs_ret _) (Nat.zero_add _)

theorem runs_machine (h1 : 3 ≤ M.lm) (h2 : 3 ≤ M.lmc) (h3 : M.lck = 2)
    {xlink : (ℕ → E) → E → E → Prot (Any.LinkOut E)} {x : ℕ} (hx : ∀ a b c, Runs (xlink a b c) x)
    (t : Items K) : Runs (M.machine xlink t)
    (1 + (M.lr + 1) + x + (layerRounds (M.lmc + 1) (layers 5) 0 + M.lc + 1) +
      (7 * (M.lc + 1) + 31 + (M.l3 + 2)) + (M.lv1 + 2) +
      (layerRounds M.lm (layers 7) (M.cut + 1) +
        (M.cut + 4 + 8 + 2 * (M.lm + (M.cut + 4) + 4) + 2) + 1)) := by
  have := runs_machine_of hE M hx (runs_r2 hE M h2) (runs_r3 hE M) (runs_r45 hE M h3)
    (runs_r6 hE M h1) t
  with_reducible exact this

omit [Algebra (ZMod 2) K] in
theorem runs_closing (B : Bool8 K E) (n lr0 : ℕ) (l : Fin 4 → Link E) (p1w : ℕ → E) (z : E)
    (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 5 → E) :
    Runs (Any.closing B n lr0 l p1w z rt zo zt zy f cb moved) 45 :=
  (runs_many hE (by norm_num) fun _ => (runs_bool hE _ _ _).then fun _ => runs_send fun _ =>
    runs_check <| (runs_bool hE _ _ _).then fun _ => runs_send fun ⟨_, _, _, _⟩ => runs_check <|
    runs_one hE fun _ => runs_ret _).cast (by simp)

omit [Algebra (ZMod 2) K] in
theorem runs_boolean (B : Bool8 K E) {n : ℕ} (hn : n ≤ 12) (lr0 : ℕ) (l : Fin 4 → Link E) (p : ℕ → E)
    (v : E) : Runs (Any.boolean B n lr0 l p v) (n + 64) :=
  (runs_many hE (by omega) fun _ => runs_send fun _ =>
    runs_draw (hE.prod (hE.fin 5)) (by norm_num) fun _ => (runs_bool hE _ _ _).then fun _ =>
    runs_send fun _ => runs_check <| (runs_bool hE _ _ _).then fun _ =>
    (runs_bool hE _ _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_closing hE B _ _ _ _ _ _ _ _ _ _ _ _).cast
    (by simp only [List.length_reverse, List.length_range]; omega)

omit hE [Field E] [Fintype E] [Algebra K E] in
theorem runs_frontA [Fintype K] (hK : Bits K 64) (p : FrontPins) (hn : p.n ≤ 12) :
    Runs (Any.frontA (K := K) p) (p.n + 3) :=
  (runs_ground ((hK.fin 9).prod ((hK.fin 9).fin p.n)) (by omega) fun _ => runs_send fun _ =>
    runs_ground (hK.fin 9) (by norm_num) fun _ => (runs_roundsTree hK _ _ _ _ _).then fun _ =>
    runs_send fun _ => runs_ground (hK.fin 9) (by norm_num) fun _ => runs_ret _).cast (by omega)

end Aggregate.Iop.InnerGame.Any
