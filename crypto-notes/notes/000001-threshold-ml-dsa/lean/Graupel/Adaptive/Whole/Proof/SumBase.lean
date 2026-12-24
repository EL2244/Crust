import Common.Tools.Law
import Graupel.Adaptive.Whole.Proof.SumBox
import Graupel.Proof.UpSumBase
import Graupel.Proof.UpTool
/-! # Graupel under adaptive corruption: the rules on sums at a fixed table of the signer's oracles -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up (Reads hashOf tauOf streamsOf steerOf multOf val_yields yields_hash yields_streams yields_steer yields_mult)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {Z Y Y' σ τ α β : Type} {R : Z → Type}

/-! ## A host with a table of coins beside it -/
/-- The host h, and the oracle on the points of coins with its table. -/
abbrev withCoins (h : (x : Z) → τ → PMF (R x × τ)) := Common.under h (keeps (V := R) Place.law)
variable (h : (x : Z) → τ → PMF (R x × τ))
theorem val_aside (p : Prog (Z ⊕ Place) (Two R Place.Ans) α) (fin : α → τ → ℝ≥0∞) (u : τ) :
    val h fin (aside Place.law p) u = val (withCoins h) (fun a t => fin a t.2) p (fun _ => none, u) :=
  (val_map ..).trans (mean_lawWith_serve h _ p _ u fun r => fin r.1.1 r.2)
theorem val_left (x : Z) (fin) (T u) : val (withCoins h) fin (call (Sum.inl x)) (T, u) = avg (h x u) fun r => fin r.1 (T, r.2) := by
  refine (Up.val_call ..).trans ((mean_map ..).trans ?_)
  exact (mean_lawWith_map h (fun r => fin r.1.1 (r.1.2, r.2)) (fun v => (v, T)) (call x) u).trans (by rw [lawWith_call])
theorem val_right (z : Place) (fin) (T u) : val (withCoins h) fin (call (Sum.inr z)) (T, u) =
    (T z).elim (avg z.law fun v => fin v (update T z (some v), u)) fun v => fin v (T, u) := by
  refine (Up.val_call ..).trans ((mean_map ..).trans ?_)
  simp only [keeps]
  cases T z with
  | none => exact (mean_lawWith_map ..).trans (mean_lawWith_sample ..)
  | some v => exact mean_pure ..

/-! ## The rules -/
variable (g : (z : Top) → z.Ans engine) (E : Evaluator) (T : Table) (n : ℕ)
/-- The state with the points f j of the signers H taken. -/
def Tries.taking (t : Tries Y) (H : Finset Party) (f : List (Party → Place)) : Tries Y :=
  { t with taken := (f.flatMap fun p => H.toList.map p) ++ t.taken }
/-- None of these points is taken. -/
def Tries.Free (t : Tries Y) (H : Finset Party) (f : List (Party → Place)) : Prop := ∀ p ∈ f, ∀ j ∈ H, p j ∉ t.taken
theorem take_eq (t : Tries Y) (H f) : t.take H f = if t.Free H f then some (t.taking H f) else none := by
  refine if_congr ⟨fun c p hp j hj => c _ (List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem (mem_toList.2 hj)⟩), fun c z hz => ?_⟩ rfl rfl
  obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
  exact c p hp j (mem_toList.1 hj)
theorem mem_taking {t : Tries Y} {H f z} : z ∈ (t.taking H f).taken ↔ (∃ p ∈ f, ∃ j ∈ H, p j = z) ∨ z ∈ t.taken := by
  simp [Tries.taking]
/-- The honest signers of a set. -/
abbrev Tries.honest (t : Tries Y) (S : Finset Party) : Finset Party := S \ t.fallen
def Tries.grown (t : Tries Y) (pre : Bytes) (nb : Fin 8) (u : Digest) : Tries Y :=
  { t with blocks := t.blocks ++ List.ofFn (streamsOf g (tauOf g (pre ++ List.ofFn u ++ [])) nb) }
/-- The points of the nonce's noise. -/
abbrev Moment.places (x : Moment) (α : Streams) : List (Party → Place) :=
  [(x.wide E T (E.eval T α)).place, (x.narrow E T (E.eval T α)).place]
/-- The sum for w is given on the streams α. -/
def Ready (x : Moment) (t : Tries Y) (α : Streams) : Prop := t.blocks[x.no]? = some α ∧ t.Free (t.honest x.S) (x.places E T α) ∧
  ¬ t.opened x.τ ∧ (x.no, Attempt.position x.τ.2) ∉ t.used ∧ t.used.length < caps.tries ∧ n ≤ #x.S ∧ E.passes (E.eval T α)
def Moment.pick (x : Moment) (w : Vec 6 Fq) : Option (Seed × Challenge) :=
  steerOf g T.A (muOf (hashOf g) T.pk x.m) (roundTo 14 (w + x.uo) + x.sh)
def Tries.after (t : Tries Y) (x : Moment) (α : Streams) (w : Vec 6 Fq) (y : Y) : Tries Y :=
  { t.taking (t.honest x.S) (x.places E T α) with
    used := (x.no, Attempt.position x.τ.2) :: t.used, opened := update t.opened x.τ true, mus := muOf (hashOf g) T.pk x.m :: t.mus
    kept := update t.kept x.τ ((x.pick g T w).map fun o => ⟨x, muOf (hashOf g) T.pk x.m, α, o.1, o.2, y⟩) }
/-- The conditions of the three later sums, and the states after them. -/
def Tells (t : Tries Y) (τ : Name) (j : Party) (x : Context) (h : Kept Y) : Prop :=
  t.kept τ = some h ∧ t.Free (t.honest h.x.S) [(h.value E T j x).place] ∧ ¬ t.told τ
def Tries.telling (t : Tries Y) (τ : Name) (j : Party) (x : Context) (h : Kept Y) : Tries Y :=
  { t.taking (t.honest h.x.S) [(h.value E T j x).place] with told := update t.told τ true }
def Seals (t : Tries Y) (τ : Name) (x : Context) (keys : Party → Context) (h : Kept Y) : Prop :=
  t.kept τ = some h ∧ t.sealed τ = none ∧ t.Free (t.honest h.x.S) [(h.response T x).place, h.string keys]
def Tries.sealing (t : Tries Y) (τ : Name) (x : Context) (keys : Party → Context) (h : Kept Y) : Tries Y :=
  { t.taking (t.honest h.x.S) [(h.response T x).place, h.string keys] with sealed := update t.sealed τ (some keys) }
def Locks (t : Tries Y) (τ : Name) (j : Party) (l' : Fin P4) (x : Context) (h : Kept Y) (keys : Party → Context) : Prop :=
  t.kept τ = some h ∧ t.sealed τ = some keys ∧ t.Free (t.honest h.x.S) [(h.lock E T j l' 0 x).place] ∧ ¬ t.locked τ
def Tries.locking (t : Tries Y) (τ : Name) (j : Party) (l' : Fin P4) (x : Context) (h : Kept Y) : Tries Y :=
  { t.taking (t.honest h.x.S) [(h.lock E T j l' 0 x).place] with locked := update t.locked τ true }
variable {g E T n} {H : (x : Z) → τ → PMF (R x × τ)} {c : Code R Y σ} (r : Reads g H c.up) {t : Tries Y} (s : σ) (u : τ)
include r
theorem val_ora (z fin) : val H fin (c.serve E T n (.ora z) (t, s)) u = fin (g z, t, s) u := val_yields ((r.yields _ _ z).map _)
theorem val_more (pre nb fin) : val H fin (c.serve E T n (.more pre nb) (t, s)) u = if t.blocks.length + nb < caps.blocks then
    val H (fun v u => fin (some (tauOf g (pre ++ List.ofFn v ++ [])), t.grown g pre nb v, s) u) (c.piece ⟨pre, [], nb⟩) u
    else fin (none, t, s) u := by
  rw [Code.serve]; split_ifs
  · rw [val_bind]; congr 1; funext v u
    exact val_yields ((r.yields _ _ _).bind ((yields_streams (r.yields _ _) _ _).map _))
  · exact val_pure ..
theorem val_moment {x α} (a : Ready E T n x t α) (fin) : val H fin (c.serve E T n (.moment x) (t, s)) u =
    val H (fun r u => fin (some r.1, t.after g E T x α r.1 r.2.1, r.2.2) u)
      (c.shown x (x.wide E T (E.eval T α)) (x.narrow E T (E.eval T α)) α (t.honest x.S) s) u := by
  simp only [Code.serve, a.1, take_eq, if_pos a.2.1, if_pos a.2.2]
  rw [val_bind]; congr 1; funext y u
  exact val_yields ((Sign.yields_digest (yields_hash (r.yields _ _)) _ _).bind ((yields_steer (r.yields _ _) _ _ _).bind (.pure _)))
theorem val_lock {τ j l' x h keys} (a : Locks E T t τ j l' x h keys) (fin) : val H fin (c.serve E T n (.lock τ j l' x) (t, s)) u =
    val H (fun r u => fin (some r.1, t.locking E T τ j l' x h, r.2) u)
      (c.locked h (h.lock E T j l' (multOf g τ h.name l') x) j l' (multOf g τ h.name l') keys (t.honest h.x.S) s) u := by
  simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2.1, if_pos a.2.2.2]
  exact (yields_mult (r.yields _ _) _ _ _ _).trans (val_map ..)
omit r
theorem val_tell {τ j x h} (a : Tells E T t τ j x h) (fin) : val H fin (c.serve E T n (.tell τ j x) (t, s)) u =
    val H (fun r u => fin (some r.1, t.telling E T τ j x h, r.2) u) (c.told h (h.value E T j x) j (t.honest h.x.S) s) u := by
  simp only [Code.serve, a.1, take_eq, if_pos a.2.1, if_pos a.2.2]; exact val_map ..
theorem val_seal {τ x keys h} (a : Seals T t τ x keys h) (fin) : val H fin (c.serve E T n (.seal τ x keys) (t, s)) u =
    val H (fun r u => fin (some r.1, t.sealing T τ x keys h, r.2) u) (c.sealed h (h.response T x) keys (t.honest h.x.S) s) u := by
  simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2]; exact val_map ..
theorem no_moment {x} (a : ∀ α, ¬ Ready E T n x t α) : c.serve E T n (.moment x) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next α e => split_ifs with f d; exacts [(a α ⟨e, f, d⟩).elim, rfl, rfl, rfl]
  · rfl
theorem no_tell {τ j x} (a : ∀ h, ¬ Tells E T t τ j x h) : c.serve E T n (.tell τ j x) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next h e => split_ifs with f d; exacts [rfl, (a h ⟨e, f, d⟩).elim, rfl, rfl]
  · rfl
theorem no_seal {τ x keys} (a : ∀ h, ¬ Seals T t τ x keys h) : c.serve E T n (.seal τ x keys) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next h e e' => split_ifs with f; exacts [(a h ⟨e, e', f⟩).elim, rfl]
  · rfl
theorem no_lock {τ j l' x} (a : ∀ h keys, ¬ Locks E T t τ j l' x h keys) :
    c.serve E T n (.lock τ j l' x) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next h keys e e' => split_ifs with f d; exacts [rfl, (a h keys ⟨e, e', f, d⟩).elim, rfl, rfl]
  · rfl
end Graupel.Falls.Sums
