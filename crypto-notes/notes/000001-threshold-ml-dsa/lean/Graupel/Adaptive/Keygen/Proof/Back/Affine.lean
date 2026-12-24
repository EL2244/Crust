import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Common.Tools.Same
/-! # The way back: a draw that only the choice reads may be made at the choice -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Function Common
open Common (Layer Nothing)
open Graupel.Adaptive.After (staged Staged)
open Graupel.Tamper (bm)
open Graupel.Keygen.Whole (Halves)
open scoped ENNReal
variable {I I' Q Q' α α' C D Z σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (μ : PMF β)

/-- A draw before a layer is a draw before its caller. -/
theorem run_draw (L : Layer I R α I' R' α') {X : β → I → Prog Q R α} {Y : I → Prog Q R α}
    (h : ∀ i, (sample μ >>= fun b => X b i).Same (Y i)) (i) : (sample μ >>= fun b => L.run (X b) i).Same (L.run Y i) :=
  Prog.Same.map (Prog.Same.serve (p := sample μ >>= fun b => L.first i >>= fun y => (X b y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2)
    ((Prog.Same.sample_comm _ _ _).trans (Prog.Same.right _ fun y => ((h y.1).serve L.host y.2).left _)) _ _) _
theorem mapped_congr {γ : Type} (f : α → β) (p : Prog Q R α) {G G' : β → Prog Q R γ} (h : ∀ r, G (f r) = G' (f r)) :
    (f <$> p >>= G) = (f <$> p >>= G') := (bm ..).trans ((bind_congr h).trans (bm ..).symm)
theorem mapped_draw {γ δ : Type} (f : α → δ) (p : Prog Q R α) {G : β → δ → Prog Q R γ} {G' : δ → Prog Q R γ}
    (h : ∀ r, (sample μ >>= fun b => G b (f r)).Same (G' (f r))) : (sample μ >>= fun b => f <$> p >>= G b).Same (f <$> p >>= G') :=
  (Prog.Same.sample_comm _ _ _).trans ((Prog.Same.of_eq (bm ..)).trans ((Prog.Same.right _ h).trans (.of_eq (bm ..).symm)))
section
variable (ν : (z : Z) → PMF (V z)) (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α')
  (lost : α') (first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)) (early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ))
  (move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ))
/-- The host of a layer in three stages, by the code of its choice. -/
def hosted (f : C → τ → Prog (Q' ⊕ Z) (Two R' V) (After.Bodies × τ)) : (x : (Q ⊕ D) ⊕ C) → Bool × τ ⊕ Bool × σ →
    Prog (Q' ⊕ Z) (Two R' V) (Staged R D C x × (Bool × τ ⊕ Bool × σ)) := (staged ν host last lost first early f move).host
variable {ν host last lost first early move}
/-- After the choice, the code of the choice is not run. -/
theorem serve_chosen (f f' : C → τ → Prog (Q' ⊕ Z) (Two R' V) (After.Bodies × τ)) (p : Prog _ (Staged R D C) α) (s : Bool × τ ⊕ Bool × σ)
    (hs : ∀ t, s ≠ .inl (false, t)) : p.serve (hosted ν host last lost first early move f) s =
      p.serve (hosted ν host last lost first early move f') s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s hs)
  | ask x k ih =>
    rcases s with ⟨_ | _, t⟩ | s
    · exact absurd rfl (hs t)
    all_goals rcases x with (x | d) | c
    · exact mapped_congr _ (early x t) fun r => ih _ _ fun _ h => by cases h
    · exact mapped_congr _ (move d t) fun r => ih _ _ fun _ h => by cases h
    · exact ih _ _ hs
    · exact mapped_congr _ (host x s.2) fun r => ih _ _ fun _ h => by cases h
    · exact ih _ _ hs
    · exact ih _ _ hs
theorem serve_draw {f : β → C → τ → Prog (Q' ⊕ Z) (Two R' V) (After.Bodies × τ)} {f'}
    (h : ∀ c t, (sample μ >>= fun b => f b c t).Same (f' c t)) (p : Prog _ (Staged R D C) α) (t : τ) :
    (sample μ >>= fun b => p.serve (hosted ν host last lost first early move (f b)) (.inl (false, t))).Same
      (p.serve (hosted ν host last lost first early move f') (.inl (false, t))) := by
  induction p generalizing t with
  | ret a => exact Prog.Same.sample_const _ _
  | draw q k ih => exact (Prog.Same.sample_swap μ q _).trans (.right _ fun b => ih b t)
  | ask x k ih =>
    rcases x with (x | d) | c
    · exact mapped_draw μ _ (early x t) fun r => ih _ _
    · exact ih _ _
    · let g (r : After.Bodies × τ) : Option After.Bodies × (Bool × τ ⊕ Bool × σ) := (some r.1, .inl (true, r.2))
      let G (r : Option After.Bodies × (Bool × τ ⊕ Bool × σ)) := (k r.1).serve (hosted ν host last lost first early move f') r.2
      exact Prog.Same.trans (p' := sample μ >>= fun b => g <$> f b c t >>= G) (.of_eq (bind_congr fun b => mapped_congr g (f b c t)
        fun r => serve_chosen _ f' _ _ fun _ h => Bool.noConfusion (Prod.ext_iff.1 (Sum.inl.inj h)).1)) (((h c t).map g).left G)
theorem staged_draw {f : β → C → τ → Prog (Q' ⊕ Z) (Two R' V) (After.Bodies × τ)} {f'}
    (h : ∀ c t, (sample μ >>= fun b => f b c t).Same (f' c t)) (A : I → Prog _ (Staged R D C) α) (i) :
    (sample μ >>= fun b => (staged ν host last lost first early (f b) move).run A i).Same
      ((staged ν host last lost first early f' move).run A i) := by
  let ended : α → Bool × τ ⊕ Bool × σ → Prog (Q' ⊕ Z) (Two R' V) α' := (staged ν host last lost first early f' move).last
  let g (y : I × τ) : I × (Bool × τ ⊕ Bool × σ) := (y.1, .inl (false, y.2))
  let P (f) (y : I × (Bool × τ ⊕ Bool × σ)) := (A y.1).serve (hosted ν host last lost first early move f) y.2 >>= fun r => ended r.1 r.2
  have e : (sample μ >>= fun b => g <$> first i >>= P (f b)).Same (g <$> first i >>= P f') :=
    mapped_draw μ g (first i) fun y => (serve_draw μ h (A y.1) y.2).left _
  exact (e.serve (keeps ν) fun _ => none).map Prod.fst
end

theorem judged_eq (rel s a rows S) : judged rel s a rows S =
    Common.fixed (fun _ => ()) ((judge rel).run (fresh ((toRows s a rows).run S)) ()) true := ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)
theorem judged_le_one (rel s a rows S) : judged rel s a rows S ≤ 1 := (judged_eq ..).trans_le (PMF.coe_le_one _ _)
theorem bind_at (p : PMF α) (f : α → PMF Bool) : p.bind f true = mean p fun a => f a true := PMF.bind_apply ..
theorem closed_mean {P : β → Prog Empty Nothing Bool} {P'} (h : (sample μ >>= P).Same P') :
    mean μ (fun b => Common.fixed (fun _ => ()) (P b) true) = Common.fixed (fun _ => ()) P' true :=
  (bind_at ..).symm.trans (congrArg (· true) (h.fixed_eq fun _ => ()))
theorem rows_draw (s a S) (rows : β → IdealKeygen.Choice → Gamma → PMF Halves) (i) :
    (sample μ >>= fun b => (toRows s a (rows b)).run S i).Same ((toRows s a fun c Γ => μ.bind fun b => rows b c Γ).run S i) :=
  staged_draw μ (fun c t => (Prog.Same.sample_swap _ _ _).trans (.right _ fun Γ => (Prog.Same.sample_bind _ _ _).symm)) S i
attribute [local irreducible] judge toRows After.toInner After.toStatic Layer.run in
/-- The chance in judge is affine in the law of the halves c0. -/
theorem judged_mean (rel s a S) (rows : β → IdealKeygen.Choice → Gamma → PMF Halves) :
    mean μ (fun b => judged rel s a (rows b) S) = judged rel s a (fun c Γ => μ.bind fun b => rows b c Γ) S := by
  have two := run_draw μ (After.toInner exactly) (X := fun b => (toRows s a (rows b)).run S) (rows_draw μ s a S rows)
  have three := run_draw μ (After.toStatic exactly) (X := fun b => (After.toInner exactly).run ((toRows s a (rows b)).run S)) two
  have four := run_draw μ (judge rel) (X := fun b => fresh ((toRows s a (rows b)).run S)) three ()
  simp only [judged_eq]
  exact closed_mean μ four
end Graupel.Adaptive.Keygen.Back
