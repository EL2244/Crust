import Graupel.Adaptive.Quantum.Proof.Strong.SmudgeTrack
import Graupel.Proof.Strong.Release.Steer
/-! # The game on sums with picked points, over the box for vectors of sums -/
noncomputable section
namespace Graupel.Falls.Sums.Marked
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.OneMore (unpack)
open Graupel.Proof.Up (hashOf still val_yields yields_hash yields_steer yields_mult)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Yields)
open Graupel.Release.Marks (Points yields_steerAt)
open scoped ENNReal
attribute [local irreducible] each
variable {Q Z σ τ α β : Type} {V : Q → Type} {R : Z → Type} (g : (z : Top) → z.Ans engine) (pk : PK)

/-- The record after a request with its reply, which leads the list of values μ from l to l'. -/
def noted : (x : Call) → x.Reply → List Bytes → List Bytes → Points → Points
  | .moment y, some w, _, _, p => { p with point := update p.point y.τ (spot g pk y w) }
  | .lock τ .., _, l, l', p => if l.length < l'.length then { p with freed := τ :: p.freed } else p
  | _, _, _, _, p => p
/-- The list holds a point that is not spent. -/
def verdict (o : Output) (p : Points) : Bool :=
  o.elim false fun f => decide (∃ e ∈ unpack f.2.ct, ¬ p.Spent (muOf (hashOf g) pk f.1 ++ w1Encode e.1))
variable (E : Evaluator) (κ : Up.Keys engine) (n : ℕ) (B : Public engine → Prog Call Call.Reply Output)
/-- The rules over the box, with the record. -/
def noting (x : Call) (s : (Tries (Vec 5 Fq) × Mid) × Points) : Over (x.Reply × (Tries (Vec 5 Fq) × Mid) × Points) :=
  (fun r => (r.1, r.2, noted g κ.table.pk x r.1 s.1.2.freed r.2.2.freed s.2)) <$> (boxed g E κ).serve E (.above κ.table) n x s.1
def inner : Over Bool := (B κ.table.toPublic).serve (noting g E κ n) ((.start, ⟨fun _ => none, fun _ => none, []⟩), .start) >>= fun r =>
  pure (verdict g κ.table.pk r.1 r.2.2)
def middle : Prog Ask Ask.Reply Bool := aside Place.law (inner g E κ n B)

/-! ## Counts -/
theorem calls_ret {o : Q → Bool} (f : α → β) (p : Prog Q V α) : ∀ k, (p >>= fun a => pure (f a)).Calls o k ↔ p.Calls o k := by
  induction p with
  | ret a => exact fun _ => .rfl
  | draw d t ih => exact fun k => forall_congr' fun b => ih b k
  | ask x t ih => exact fun k => and_congr_right fun _ => forall_congr' fun r => ih r _
theorem middle_calls {o k} (h : (Sums.middle g E κ n true B).Calls o k) : (middle g E κ n B).Calls o k := by
  have side {γ δ : Type} (f : γ → δ) (p : Over γ) : (aside Place.law (p >>= fun a => pure (f a))).Calls o k ↔
      (p.serve (keeps Place.law) fun _ => none).Calls o k :=
    (calls_ret ..).trans ((congrArg (Prog.Calls o · k) (Law.serve_bind p (fun a => pure (f a)) _)).to_iff.trans
      (calls_ret (fun r : γ × _ => (f r.1, r.2)) ..))
  have e := Out.serve_onto (H := noting g E κ n) (h := (boxed g E κ).serve E (.above κ.table) n) Prod.fst
    (fun x s => (Functor.map_map ..).trans (id_map _)) (B κ.table.toPublic) ((.start, ⟨fun _ => none, fun _ => none, []⟩), .start)
  rw [Sums.middle, Sums.inner, ← e, bind_map_left] at h
  exact (side ..).2 ((side ..).1 h)

/-! ## From the game to the box -/
variable {κ} (f : Party → RQ)
theorem sums_host (x t fr p F u) : val (withCoins (still g)) F (raise ((Strong.sums E n).host x (((κ, f), t, fr), p))) u =
    val (withCoins (still g)) (fun r u => F (r.1, ((κ, f), r.2), noted g κ.table.pk x r.1 fr r.2.2 p) u)
      ((plain E κ f).serve E (.above κ.table) n x (t, fr)) u := by
  refine (congrArg (val _ _ · _) ((raise_bind ..).trans (congrArg (· >>= _) (raise_lower _)))).trans
    ((val_bind ..).trans ((val_map ..).trans (congrArg (val _ · _ _) (funext₂ fun r u => ?_))))
  have y {δ : Type} (G : δ → _ → ℝ≥0∞) (z : Top) : Yields (fun q => val (withCoins (still g)) G (raise q) u)
      (call (R := Two Nothing Cell.Ans) (Sum.inr (Sum.inl z))) (g z) := fun k => (reads_plain g).yields G u z fun v => raise (k v)
  obtain ⟨r, s⟩ := r
  cases x <;> try exact val_pure ..
  cases r
  · exact val_pure ..
  · rename_i x w
    have z := ((Sign.yields_digest (yields_hash (y F)) κ.table.pk x.m).bind (f := fun mu => (fun o => { p with point := update p.point x.τ o.2 }) <$>
      Release.Marks.steerAt _ κ.table.A mu (roundTo 14 (w + x.uo) + x.sh)) ((yields_steerAt (y F) _ _ _).map _)).map
      (fun q => (some w, ((κ, f), s), q)) pure
    exact (congrArg (fun q => val _ F (raise q) u) (bind_pure (m := Prog _ _) _)).symm.trans (z.trans (val_pure ..))
theorem sums_last (o s p u) : val (withCoins (still g)) (fun b _ => indB b) (raise ((Strong.sums E n).last o (((κ, f), s), p))) u =
    indB (verdict g κ.table.pk o p) := by
  have y (z : Top) : Yields (fun q : Prog _ _ Bool => val (withCoins (still g)) (fun b _ => indB b) (raise (q.via fun z =>
      call (R := Two Nothing Cell.Ans) (Sum.inr (Sum.inl z)))) u) (call z) (g z) := fun k => (reads_plain g).yields _ u z fun v => raise _
  cases o
  · exact val_pure ..
  · exact (congrArg (fun q => val _ _ (raise (Prog.via _ q)) u) (bind_pure _).symm).trans
      (((Sign.yields_digest (yields_hash y) _ _).map _ pure).trans (val_pure ..))
variable {E n f} (n1 : 1 ≤ n) (n2 : n ≤ 128) (ex : (setup E n 128 ∅).Exact κ)
include n1 n2 ex in
theorem fresh_le : val (withCoins (still g)) (fun b _ => indB b)
      ((B κ.table.toPublic).serve (fun x s => raise ((Strong.sums E n).host x s)) (((κ, f), .start, []), .start) >>= fun r =>
        raise ((Strong.sums E n).last r.1 r.2)) (fun _ => none, ()) ≤
    val (realBox E n (ringElement κ.x') f) (fun b _ => indB b) (middle g E κ n B) (∅, [], fun _ => none) := by
  rw [middle, val_aside, inner, val_bind, val_bind]
  refine serve_le (fun s u s' u' => ∃ t fr T W K T' l p, s = (((κ, f), t, fr), p) ∧ u = (T, ()) ∧ s' = ((t, ⟨W, K, fr⟩), p) ∧
    u' = (T', t.fallen, l, W) ∧ Sound E (.above κ.table) n t ∧ Core (· ∈ t.taken) t.fallen T T' W K l) ?_ ?_ _ _ _ _ _
    ⟨_, _, _, _, _, _, [], _, rfl, rfl, rfl, rfl, .start n1, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, nofun, nofun, nofun⟩
  · rintro x _ _ _ _ F F' ⟨t, fr, T, W, K, T', l, p, rfl, rfl, rfl, rfl, sound, c⟩ go
    refine (sums_host ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm)
    exact step_all g n1 n2 ex x _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ s c =>
      go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  · rintro o _ _ _ _ ⟨t, fr, T, W, K, T', l, p, rfl, rfl, rfl, rfl, -⟩
    exact (sums_last ..).trans_le (val_pure _ (fun b _ => indB b) _ _).ge

/-! ## What one request over the box does -/
theorem val_leaves {H : (x : Q) → τ → PMF (V x × τ)} {P : α → Prop} {p : Prog Q V α} (h : Leaves P p) (F) : ∀ u,
    val H F p u ≤ val H (fun r u => if P r then F r u else 0) p u := by
  induction p with
  | ret a => exact fun u => (val_ret ..).trans_le ((if_pos h).symm.trans (val_ret H (fun r u => if P r then F r u else 0) a u).symm).le
  | draw d k ih => exact fun u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) u).trans_eq (val_draw ..).symm)
  | ask x k ih => exact fun u => (val_ask ..).trans_le ((avg_le_avg fun r _ => ih r.1 (h r.1) r.2).trans_eq (val_ask ..).symm)
variable (E κ)
/-- A sum for w is given exactly if it uses a position, on an attempt that is new. A lock that is given lists its μ if all
honest ciphertexts hold the reported value and accept. -/
def Fits (t : Tries (Vec 5 Fq)) (fr : List Bytes) : (x : Call) → x.Reply × Tries (Vec 5 Fq) × Mid → Prop
  | .ora z, r => r.1 = g z
  | .moment _, r => r.1.isSome → t.used.length < r.2.1.used.length
  | .lock τ _ l' _, r => ¬ t.locked τ ∧ r.2.1.locked τ → ∃ h, t.kept τ = some h ∧ ((∀ j, Holds E (.above κ.table) κ.x' j
      (E.eval (.above κ.table) h.α) h.x.τ.2 h.c l') → fr.length < r.2.2.freed.length)
  | _, _ => True
theorem fits_serve (n x t) (s : Mid) : Leaves (Fits g E κ t s.freed x) ((boxed g E κ).serve E (.above κ.table) n x (t, s)) := by
  have up {δ : Type} (P : δ → Prop) (z) : Yields (Leaves P) ((boxed g E κ).up z) (g z) := fun _ => rfl
  cases x
  case ora z => exact (rfl : g z = g z)
  case moment x =>
    by_cases a : ∃ α, Ready E (.above κ.table) n x t α
    swap; · rw [no_moment _ (not_exists.1 a)]; exact nofun
    obtain ⟨α, a⟩ := a
    simp only [Code.serve, a.1, take_eq, if_pos a.2.1, if_pos a.2.2]
    exact leaves_bind (leaves_true _) fun _ _ => (Sign.yields_digest (yields_hash (up _)) _ _ _).mpr
      ((yields_steer (up _) _ _ _ _).mpr fun _ => Nat.lt_succ_self _)
  case lock τ j l' x =>
    by_cases a : ∃ h keys, Locks E (.above κ.table) t τ j l' x h keys
    swap; · rw [no_lock _ (by simpa using a)]; exact fun c => (c.1 c.2).elim
    obtain ⟨h, keys, a⟩ := a
    simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2.1, if_pos a.2.2.2]
    refine (yields_mult (up _) _ _ _ _).mpr ?_
    simp only [boxed, Functor.map_map]
    exact leaves_bind (leaves_true _) fun _ _ _ => ⟨h, a.1, fun c => by dsimp only; rw [if_pos fun j _ => c j]; exact Nat.lt_succ_self _⟩
  all_goals exact Leaves.of_forall (fun _ => trivial) _
end Graupel.Falls.Sums.Marked
