import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Proof.Tamper.Late
open Common.Hop Common.Hop.Key
/-! # The way back: the value of a run in three stages whose early answers are fixed -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Round
open Classical Function Common
open Graupel.Adaptive.After (Staged staged drop rest under_after)
open Graupel.Proof.Up (Fix beside avg_under)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {I I' Q Q' α α' β C D Z σ τ μ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

abbrev Three (R : Q → Type) (D C α : Type) := Prog ((Q ⊕ D) ⊕ C) (Staged R D C) α
variable (a : (x : Q) → R x)
/-- The value up to the change, where Ψ gives the rest. -/
def between (Ψ : D → Prog Q R α → ℝ≥0∞) : Three R D C α → ℝ≥0∞
  | .ret _ => 0
  | .draw p f => avg p fun b => between Ψ (f b)
  | .ask (.inl (.inl x)) f => between Ψ (f (a x))
  | .ask (.inl (.inr d)) f => Ψ d (drop (f ()))
  | .ask (.inr _) f => between Ψ (f none)
/-- The value up to the choice, where Φ gives the rest. -/
def before (Φ : C → (Option IdealKeygen.Bodies → Three R D C α) → ℝ≥0∞) : Three R D C α → ℝ≥0∞
  | .ret _ => 0
  | .draw p f => avg p fun b => before Φ (f b)
  | .ask (.inl (.inl x)) f => before Φ (f (a x))
  | .ask (.inl (.inr _)) f => before Φ (f ())
  | .ask (.inr c) f => Φ c f
theorem affine {p : PMF β} {F F' : β → ℝ≥0∞} {c e : ℝ≥0∞} (h : ∀ b, F b ≤ c * F' b + e) : avg p F ≤ c * avg p F' + e := by
  refine (avg_mono _ h).trans_eq ?_
  rw [Hyb.avg_add, Hyb.avg_const]
  exact congrArg (· + e) ((tsum_congr fun _ => mul_left_comm ..).trans ENNReal.tsum_mul_left)
theorem between_le {Ψ Ψ' : D → Prog Q R α → ℝ≥0∞} {c e : ℝ≥0∞} (h : ∀ d q, Ψ d q ≤ c * Ψ' d q + e) (p : Three R D C α) :
    between a Ψ p ≤ c * between a Ψ' p + e := by
  induction p with
  | ret b => exact zero_le
  | draw q f ih => exact affine ih
  | ask y f ih => rcases y with (x | d) | c; exacts [ih _, h .., ih _]
theorem before_le {Φ Φ' : C → (Option IdealKeygen.Bodies → Three R D C α) → ℝ≥0∞} {c e : ℝ≥0∞} (h : ∀ d q, Φ d q ≤ c * Φ' d q + e) (p) :
    before a Φ p ≤ c * before a Φ' p + e := by
  induction p with
  | ret b => exact zero_le
  | draw q f ih => exact affine ih
  | ask y f ih => rcases y with (x | d) | c; exacts [ih _, ih _, h ..]
theorem between_avg (ν : PMF β) (Ψ : β → D → Prog Q R α → ℝ≥0∞) (p : Three R D C α) :
    avg ν (fun k => between a (Ψ k) p) = between a (fun d q => avg ν fun k => Ψ k d q) p := by
  induction p with
  | ret b => exact Hyb.avg_const ..
  | draw q f ih => exact (Hyb.avg_comm ..).trans (congrArg _ (funext ih))
  | ask y f ih => rcases y with (x | d) | c; exacts [ih _, rfl, ih _]
theorem before_avg (ν : PMF β) (Φ : β → C → (Option IdealKeygen.Bodies → Three R D C α) → ℝ≥0∞) (p) :
    avg ν (fun k => before a (Φ k) p) = before a (fun c f => avg ν fun k => Φ k c f) p := by
  induction p with
  | ret b => exact Hyb.avg_const ..
  | draw q f ih => exact (Hyb.avg_comm ..).trans (congrArg _ (funext ih))
  | ask y f ih => rcases y with (x | d) | c; exacts [ih _, ih _, rfl]

variable {ν : (z : Z) → PMF (V z)} {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'}
  {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
  {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (IdealKeygen.Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)}
  (M : Fix I' R' α') (g : (z : Z) → V z) (u : M.σ)
/-- The value after the change d from the state t. -/
def moving (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α') (lost : α')
    (move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)) (t : τ) (d : D) (q : Prog Q R α) : ℝ≥0∞ :=
  val (beside g M.host) (fun r w => rest (beside g M.host) M.fin host (fun y s => if r.1 then last y s else pure lost) q r.2 w) (move d t) u
theorem val_between (zero : M.fin lost u = 0) (t : τ)
    (fixed : ∀ x F, val (beside g M.host) F (early x t) u = F (a x, t) u) (p : Three R D C α) :
    let L := M.under (staged ν host last lost first early choose move) g
    val L.host L.fin p (.inl (true, t), u) = between a (moving M g u host last lost move t) p := by
  intro L
  induction p with
  | ret b => exact (val_ret ..).trans ((val_ret (beside g M.host) M.fin lost u).trans zero)
  | draw q f ih => exact (val_draw ..).trans (congrArg _ (funext ih))
  | ask y f ih =>
    refine (val_ask ..).trans ((avg_under M (staged ν host last lost first early choose move) g y _ u _).trans ?_)
    rcases y with (x | d) | c
    · refine (Hyb.val_map ..).trans ((fixed x _).trans ?_)
      exact ih (a x)
    · exact (Hyb.val_map ..).trans (congrArg (val _ · _ _) (funext₂ fun (r : Bool × σ) w => under_after M g (f ()) r.1 r.2 w))
    · refine (val_ret ..).trans ?_
      exact ih _
theorem val_before (zero : M.fin lost u = 0) (t : τ) (law : C → PMF (IdealKeygen.Bodies × β)) (next : β → τ)
    (fixed : ∀ x F, val (beside g M.host) F (early x t) u = F (a x, t) u)
    (fixed' : ∀ b x F, val (beside g M.host) F (early x (next b)) u = F (a x, next b) u)
    (chosen : ∀ c F, val (beside g M.host) F (choose c t) u = avg (law c) fun y => F (y.1, next y.2) u) (p : Three R D C α) :
    let L := M.under (staged ν host last lost first early choose move) g
    val L.host L.fin p (.inl (false, t), u) =
      before a (fun c f => avg (law c) fun y => between a (moving M g u host last lost move (next y.2)) (f (some y.1))) p := by
  intro L
  induction p with
  | ret b => exact (val_ret ..).trans ((val_ret (beside g M.host) M.fin lost u).trans zero)
  | draw q f ih => exact (val_draw ..).trans (congrArg _ (funext ih))
  | ask y f ih =>
    refine (val_ask ..).trans ((avg_under M (staged ν host last lost first early choose move) g y _ u _).trans ?_)
    rcases y with (x | d) | c
    · refine (Hyb.val_map ..).trans ((fixed x _).trans ?_)
      exact ih (a x)
    · refine (val_ret ..).trans ?_
      exact ih _
    · exact (Hyb.val_map ..).trans ((chosen ..).trans (congrArg _ (funext fun y => val_between a M g u zero _ (fixed' y.2) _)))

/-! ## A layer as a part of its caller -/
/-- The calls that the layer L makes below for the caller q, at the table g. -/
def peel (L : Layer I R α I' R' α') (g : (z : L.Z) → L.V z) (q : Prog Q R α) (s : L.σ) : Prog Q' R' α' :=
  (q.serve L.host s >>= fun r => L.last r.1 r.2).via fun | .inl x => call x | .inr z => pure (g z)
theorem val_peel (M : Fix I' R' α') (L : Layer I R α I' R' α') (g) (q s) (t : M.σ) :
    val (M.under L g).host (M.under L g).fin q (s, t) = val M.host M.fin (peel L g q s) t := by
  have v {β : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) β) (fin s) : val M.host fin
      (p.via fun | .inl x => call x | .inr z => pure (g z)) s = val (beside g M.host) fin p s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
    | ask y k ih =>
      rcases y with x | z
      · exact (val_ask ..).trans ((congrArg (avg (M.host x s)) (funext fun r => ih r.1 r.2)).trans
          (val_ask (beside g M.host) fin (.inl x) k s).symm)
      · exact (ih ..).trans ((val_ask ..).trans (avg_pure ..)).symm
  rw [peel, v, Hyb.val_bind]
  exact (Hyb.val_project (h' := (M.under L g).host) Prod.mk (fun x u t G => (avg_under M L g x u t G).symm)
    (M.under L g).fin q s t).symm
theorem erase_peel (L : Layer I R α I' R' α') (g : (z : L.Z) → L.V z) (q) (s : L.σ) :
    Tamper.erase (peel (Tamper.wider L D) g q s) = peel L g q s := by
  have e : (q.serve (Tamper.wider L D).host s >>= fun r => (Tamper.wider L D).last r.1 r.2) =
      (q.serve L.host s >>= fun r => L.last r.1 r.2).via Tamper.widen :=
    ((Common.via_bind ..).trans (congrArg (· >>= _) (Common.via_serve ..))).symm
  refine (congrArg (fun p => Tamper.erase (Prog.via _ p)) e).trans ((congrArg Tamper.erase (Common.via_via ..)).trans
    ((Common.via_via ..).trans ?_))
  exact congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)
end Graupel.Adaptive.Keygen.Back.Round
