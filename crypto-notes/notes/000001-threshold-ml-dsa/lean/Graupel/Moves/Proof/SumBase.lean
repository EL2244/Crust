import Graupel.Adaptive.Keys.Proof.SumStages
import Graupel.Moves.Proof.SumBox
/-! # Across resharing under adaptive corruption: the rules on sums at a fixed table of the signer's oracles -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up (Reads hashOf tauOf streamsOf steerOf multOf val_yields yields_hash yields_streams yields_steer yields_mult)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Falls.Sums.Offset (val_route)
open scoped ENNReal
variable {Z Z' Y Y' σ τ α β : Type} {R : Z → Type} {V : Z' → Type} {L : Line}

/-! ## Hosts with tables beside them -/
section
variable (ν : (z : Z') → PMF (V z)) (h : (x : Z) → τ → PMF (R x × τ))
/-- The host h, and a random oracle with its table. -/
abbrev beside := Common.under h (keeps (V := R) ν)
/-- The random oracle alone. -/
def drawn (z : Z') (T : Tab V) : PMF (V z × Tab V) := (Env.random ν).answer z T
theorem avg_drawn (z : Z') (T : Tab V) (F) : avg (drawn ν z T) F =
    (T z).elim (avg (ν z) fun v => F (v, update T z (some v))) fun v => F (v, T) := by
  simp only [drawn, Env.random]
  cases T z
  exacts [avg_map .., avg_pure ..]
theorem val_aside (p : Prog (Z ⊕ Z') (Two R V) α) (fin : α → τ → ℝ≥0∞) (u : τ) :
    val h fin (aside ν p) u = val (beside ν h) (fun a t => fin a t.2) p (fun _ => none, u) :=
  (val_map ..).trans (mean_lawWith_serve h _ p _ u fun r => fin r.1.1 r.2)
theorem val_left (x : Z) (fin) (T u) : val (beside ν h) fin (call (Sum.inl x)) (T, u) = avg (h x u) fun r => fin r.1 (T, r.2) := by
  refine (Up.val_call ..).trans ((mean_map ..).trans ?_)
  exact (mean_lawWith_map h (fun r => fin r.1.1 (r.1.2, r.2)) (fun v => (v, T)) (call x) u).trans (by rw [lawWith_call])
theorem val_right (z : Z') (fin) (T u) : val (beside ν h) fin (call (Sum.inr z)) (T, u) = avg (drawn ν z T) fun r => fin r.1 (r.2, u) := by
  refine (Up.val_call ..).trans ((mean_map ..).trans (Eq.trans ?_ (avg_drawn ..).symm))
  simp only [keeps]
  cases T z with
  | none => exact (mean_lawWith_map ..).trans (mean_lawWith_sample ..)
  | some v => exact mean_pure ..
theorem val_table (p : Prog Z' V α) (fin) (T u) : val (beside ν h) fin (p.via fun z => call (Sum.inr z)) (T, u) =
    val (drawn ν) (fun a T => fin a (T, u)) p T :=
  val_route (H' := drawn ν) (fun T => (T, u)) (fun _ _ _ => (val_right ..).trans (Eq.symm (Up.val_call ..))) fin p T
end
/-- The tables of coins and of resharing. -/
abbrev Coins (L : Line) := Tab (Place.Ans (L := L))
abbrev Cells (L : Line) := Tab (Deal.Cell.Ans (L := L))
variable (h : (x : Z) → τ → PMF (R x × τ))
/-- The host h with the oracle on the points of coins. -/
abbrev withCoins := beside (Place.law (L := L)) h
/-- The host h with both private oracles, each on a table of its own. -/
def split : (x : Z ⊕ Own L) → Coins L × Cells L × τ → PMF (Two R Own.Ans x × Coins L × Cells L × τ)
  | .inl x, s => (h x s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)
  | .inr (.inl z), s => (drawn Place.law z s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inr z), s => (drawn Deal.Cell.law z s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
theorem split_left (x : Z) (fin) (A : Coins L) (D u) :
    val (split h) fin (call (Sum.inl x)) (A, D, u) = avg (h x u) fun r => fin r.1 (A, D, r.2) := (Up.val_call ..).trans (avg_map ..)
theorem split_coins (z : Place L) (fin) (A u) : val (split h) fin (call (Sum.inr (Sum.inl z))) (A, u) =
    avg (drawn Place.law z A) fun r => fin r.1 (r.2, u) := (Up.val_call ..).trans (avg_map ..)
theorem split_cells (p : Prog (Deal.Cell L) Deal.Cell.Ans α) (fin) (A D u) :
    val (split h) fin (p.via fun z => call (Sum.inr (Sum.inr z))) (A, D, u) = val (drawn Deal.Cell.law) (fun a D => fin a (A, D, u)) p D :=
  val_route (H := split h) (H' := drawn Deal.Cell.law) (fun D => (A, D, u))
    (fun z _ _ => (Up.val_call _ (Sum.inr (Sum.inr z)) ..).trans ((avg_map ..).trans (Eq.symm (Up.val_call ..)))) fin p D
/-- The two tables as one. -/
def joint (A : Coins L) (D : Cells L) : Tab (Own.Ans (L := L)) | .inl z => A z | .inr z => D z
theorem val_split (p : Prog (Z ⊕ Own L) (Two R Own.Ans) α) (fin : α → τ → ℝ≥0∞) (u : τ) :
    val h fin (aside (laws Place.law Deal.Cell.law) p) u = val (split h) (fun a t => fin a t.2.2) p (fun _ => none, fun _ => none, u) := by
  have e := val_route (H := beside (laws Place.law Deal.Cell.law) h) (H' := split h) (r := call)
    (fun s : Coins L × Cells L × τ => (joint s.1 s.2.1, s.2.2)) ?_ (fun a t => fin a t.2) p (fun _ => none, fun _ => none, u)
  · rw [via_self] at e
    refine (val_aside ..).trans (Eq.trans (congrArg (fun T => val _ _ p (T, u)) ?_) e)
    funext z; cases z <;> rfl
  have one (A : Coins L) (D z v) : update (joint A D) (.inl z) (some v) = joint (update A z (some v)) D := funext fun
    | .inl y => by by_cases e : y = z; exacts [by subst e; simp [joint], by simp [joint, update_of_ne, e]]
    | .inr y => by simp [joint]
  have two (A : Coins L) (D z v) : update (joint A D) (.inr z) (some v) = joint A (update D z (some v)) := funext fun
    | .inr y => by by_cases e : y = z; exacts [by subst e; simp [joint], by simp [joint, update_of_ne, e]]
    | .inl y => by simp [joint]
  rintro (x | z | z) F ⟨A, D, u⟩
  · exact (val_left ..).trans (Eq.symm (split_left ..))
  all_goals
    refine (val_right ..).trans (Eq.trans ?_ ((Up.val_call ..).trans (avg_map ..)).symm)
    rw [avg_drawn, avg_drawn]
    simp only [one, two, joint, laws, comp_def] <;> congr!

/-! ## The rules -/
variable (g : (z : Top) → z.Ans engine) (E : Evaluator) (T : Table)
/-- The state with the points f j of the signers H taken. -/
def Tries.taking (t : Tries L Y) (H : Finset Party) (f : List (Party → Place L)) : Tries L Y :=
  { t with taken := (f.flatMap fun p => H.toList.map p) ++ t.taken }
/-- None of these points is taken. -/
def Tries.Free (t : Tries L Y) (H : Finset Party) (f : List (Party → Place L)) : Prop := ∀ p ∈ f, ∀ j ∈ H, p j ∉ t.taken
theorem take_eq (t : Tries L Y) (H f) : t.take H f = if t.Free H f then some (t.taking H f) else none := by
  refine if_congr ⟨fun c p hp j hj => c _ (List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem (mem_toList.2 hj)⟩), fun c z hz => ?_⟩ rfl rfl
  obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
  exact c p hp j (mem_toList.1 hj)
theorem mem_taking {t : Tries L Y} {H f z} : z ∈ (t.taking H f).taken ↔ (∃ p ∈ f, ∃ j ∈ H, p j = z) ∨ z ∈ t.taken := by
  simp [Tries.taking]
/-- The honest signers of an attempt. -/
abbrev Tries.honest (t : Tries L Y) (x : Moment L) : Finset Party := x.S \ t.deal.fallen x.c
def Tries.grown (t : Tries L Y) (pre : Bytes) (nb : Fin 8) (u : Digest) : Tries L Y :=
  { t with blocks := t.blocks ++ List.ofFn (streamsOf g (tauOf g (pre ++ List.ofFn u ++ [])) nb) }
/-- The points of the nonce's noise. -/
abbrev Moment.places (x : Moment L) (α : Streams) : List (Party → Place L) :=
  [(x.wide E T (E.eval T α)).place, (x.narrow E T (E.eval T α)).place]
/-- The sum for w is given on the streams α. -/
def Ready (x : Moment L) (t : Tries L Y) (α : Streams) : Prop := t.blocks[x.no]? = some α ∧ t.Free (t.honest x) (x.places E T α) ∧
  ¬ t.opened x.τ ∧ (x.no, Attempt.position x.τ.2) ∉ t.used ∧ t.used.length < caps.tries ∧ L.t x.c ≤ #x.S ∧ E.passes (E.eval T α) ∧
  ∀ j ∈ t.honest x, t.deal.held (x.c, j)
def Moment.pick (x : Moment L) (w : Vec 6 Fq) : Option (Seed × Challenge) :=
  steerOf g T.A (muOf (hashOf g) T.pk x.m) (roundTo 14 (w + x.uo) + x.sh)
def Tries.after (t : Tries L Y) (x : Moment L) (α : Streams) (w : Vec 6 Fq) (y : Y) : Tries L Y :=
  { t.taking (t.honest x) (x.places E T α) with
    used := (x.no, Attempt.position x.τ.2) :: t.used, opened := update t.opened x.τ true, mus := muOf (hashOf g) T.pk x.m :: t.mus
    kept := update t.kept x.τ ((x.pick g T w).map fun o => ⟨x, muOf (hashOf g) T.pk x.m, α, o.1, o.2, y⟩) }
/-- The conditions of the three later sums, and the states after them. -/
def Tells (t : Tries L Y) (τ : Name) (j : Party) (x : Context) (h : Kept L Y) : Prop :=
  t.kept τ = some h ∧ t.Free (t.honest h.x) [(h.value E T j x).place] ∧ ¬ t.told τ
def Tries.telling (t : Tries L Y) (τ : Name) (j : Party) (x : Context) (h : Kept L Y) : Tries L Y :=
  { t.taking (t.honest h.x) [(h.value E T j x).place] with told := update t.told τ true }
def Seals (t : Tries L Y) (τ : Name) (x : Context) (keys : Party → Context) (h : Kept L Y) : Prop :=
  t.kept τ = some h ∧ t.sealed τ = none ∧ t.Free (t.honest h.x) [(h.response T x).place, h.string keys]
def Tries.sealing (t : Tries L Y) (τ : Name) (x : Context) (keys : Party → Context) (h : Kept L Y) : Tries L Y :=
  { t.taking (t.honest h.x) [(h.response T x).place, h.string keys] with sealed := update t.sealed τ (some keys) }
def Locks (t : Tries L Y) (τ : Name) (j : Party) (l' : Fin P4) (x : Context) (h : Kept L Y) (keys : Party → Context) : Prop :=
  t.kept τ = some h ∧ t.sealed τ = some keys ∧ t.Free (t.honest h.x) [(h.lock E T j l' 0 x).place] ∧ ¬ t.locked τ
def Tries.locking (t : Tries L Y) (τ : Name) (j : Party) (l' : Fin P4) (x : Context) (h : Kept L Y) : Tries L Y :=
  { t.taking (t.honest h.x) [(h.lock E T j l' 0 x).place] with locked := update t.locked τ true }
variable {g E T} {H : (x : Z) → τ → PMF (R x × τ)} {c : Code R L Y σ} (r : Reads g H c.up) {t : Tries L Y} (s : σ) (u : τ)
include r
theorem val_ora (z fin) : val H fin (c.serve E T (.ora z) (t, s)) u = fin (g z, t, s) u := val_yields ((r.yields _ _ z).map _)
theorem val_more (pre nb fin) : val H fin (c.serve E T (.more pre nb) (t, s)) u = if t.blocks.length + nb < caps.blocks then
    val H (fun v u => fin (some (tauOf g (pre ++ List.ofFn v ++ [])), t.grown g pre nb v, s) u) (c.piece ⟨pre, [], nb⟩) u
    else fin (none, t, s) u := by
  rw [Code.serve]; split_ifs
  · rw [val_bind]; congr 1; funext v u
    exact val_yields ((r.yields _ _ _).bind ((yields_streams (r.yields _ _) _ _).map _))
  · exact val_pure ..
theorem val_moment {x α} (a : Ready E T x t α) (fin) : val H fin (c.serve E T (.moment x) (t, s)) u =
    val H (fun r u => fin (some r.1, t.after g E T x α r.1 r.2.1, r.2.2) u)
      (c.shown x (x.wide E T (E.eval T α)) (x.narrow E T (E.eval T α)) α (t.honest x) s) u := by
  simp only [Code.serve, a.1, take_eq, if_pos a.2.1, if_pos a.2.2]
  rw [val_bind]; congr 1; funext y u
  exact val_yields ((Sign.yields_digest (yields_hash (r.yields _ _)) _ _).bind ((yields_steer (r.yields _ _) _ _ _).bind (.pure _)))
theorem val_lock {τ j l' x h keys} (a : Locks E T t τ j l' x h keys) (fin) : val H fin (c.serve E T (.lock τ j l' x) (t, s)) u =
    val H (fun r u => fin (some r.1, t.locking E T τ j l' x h, r.2) u)
      (c.locked h (h.lock E T j l' (multOf g τ h.name l') x) j l' (multOf g τ h.name l') keys (t.honest h.x) s) u := by
  simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2.1, if_pos a.2.2.2]
  exact (yields_mult (r.yields _ _) _ _ _ _).trans (val_map ..)
omit r
theorem val_tell {τ j x h} (a : Tells E T t τ j x h) (fin) : val H fin (c.serve E T (.tell τ j x) (t, s)) u =
    val H (fun r u => fin (some r.1, t.telling E T τ j x h, r.2) u) (c.told h (h.value E T j x) j (t.honest h.x) s) u := by
  simp only [Code.serve, a.1, take_eq, if_pos a.2.1, if_pos a.2.2]; exact val_map ..
theorem val_seal {τ x keys h} (a : Seals T t τ x keys h) (fin) : val H fin (c.serve E T (.seal τ x keys) (t, s)) u =
    val H (fun r u => fin (some r.1, t.sealing T τ x keys h, r.2) u) (c.sealed h (h.response T x) keys (t.honest h.x) s) u := by
  simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2]; exact val_map ..
theorem val_fall {m} (a : t.deal.Falls m) (fin) : val H fin (c.serve E T (.fall m) (t, s)) u =
    val H (fun r u => fin (some r.1, { t with deal := t.deal.fall m }, r.2) u) (c.fall t.deal m s) u := by
  rw [Code.serve, if_pos a]; exact val_map ..
theorem val_deal (y fin) : val H fin (c.serve E T (.deal y) (t, s)) u =
    val H (fun r u => fin (r.1, { t with deal := r.2.1 }, r.2.2) u) (c.deal y (t.deal, s)) u := val_map ..
theorem no_fall {m} (a : ¬ t.deal.Falls m) : c.serve E T (.fall m) (t, s) = pure (none, t, s) := by rw [Code.serve, if_neg a]
theorem no_moment {x} (a : ∀ α, ¬ Ready E T x t α) : c.serve E T (.moment x) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next α e => split_ifs with f d; exacts [(a α ⟨e, f, d⟩).elim, rfl, rfl, rfl]
  · rfl
theorem no_tell {τ j x} (a : ∀ h, ¬ Tells E T t τ j x h) : c.serve E T (.tell τ j x) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next h e => split_ifs with f d; exacts [rfl, (a h ⟨e, f, d⟩).elim, rfl, rfl]
  · rfl
theorem no_seal {τ x keys} (a : ∀ h, ¬ Seals T t τ x keys h) : c.serve E T (.seal τ x keys) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next h e e' => split_ifs with f; exacts [(a h ⟨e, e', f⟩).elim, rfl]
  · rfl
theorem no_lock {τ j l' x} (a : ∀ h keys, ¬ Locks E T t τ j l' x h keys) :
    c.serve E T (.lock τ j l' x) (t, s) = pure (none, t, s) := by
  simp only [Code.serve, take_eq]
  split
  · next h keys e e' => split_ifs with f d; exacts [rfl, (a h keys ⟨e, e', f, d⟩).elim, rfl, rfl]
  · rfl
end Graupel.Reshare.Moves.Sums
