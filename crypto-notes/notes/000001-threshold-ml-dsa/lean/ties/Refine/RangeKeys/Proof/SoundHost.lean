import Refine.RangeKeys.Proof.SoundBase
/-! # Paths of the code's game -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical
open Refine.Nilas.Code (value)

/-- The program can end in v. -/
inductive Reach {α : Type} : Prog Empty (fun _ => Unit) α → α → Prop
  | ret (a : α) : Reach (.ret a) a
  | draw {β : Type} {p : PMF β} {k : β → Prog Empty (fun _ => Unit) α} {v} (b : β) : b ∈ p.support → Reach (k b) v → Reach (.draw p k) v
theorem Reach.fixed {α : Type} {p : Prog Empty (fun _ => Unit) α} {v} (h : Reach p v) :
    v ∈ (Common.fixed (fun _ : Empty => ()) p).support := by
  induction h with
  | ret a => exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw b hb _ ih => exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih⟩
theorem Reach.bind {α β : Type} {p : Prog Empty (fun _ => Unit) α} {f : α → Prog Empty (fun _ => Unit) β} {a v}
    (h : Reach p a) (h' : Reach (f a) v) : Reach (p >>= f) v := by
  induction h with
  | ret a => exact h'
  | draw b hb _ ih => exact .draw b hb (ih h')
theorem reach_pure {α : Type} (a : α) : Reach (pure a : Prog Empty (fun _ => Unit) α) a := .ret a
theorem reach_sample {α : Type} {p : PMF α} {a : α} (h : a ∈ p.support) : Reach (sample p) a := .draw a h (.ret a)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

/-- A request to an honest process runs the specification's step, from the fresh values R. -/
theorem host_step (hY : Y.Ok) (hg : GroupIs grp (groupOf a k)) {s : State Y} {κ : Fin Y.U} {l : Fin Y.n} {c : Ask}
    (hl : l ∉ Y.C) (hc : c.Fits) (R : Fresh Y) (good : ProcGood (groupOf a k) (s.hall.enter Proc.read .idle .gone κ l c)) :
    let p := s.hall.enter Proc.read .idle .gone κ l c; let O := oraclesFor T a k s κ l R p.read c
    let y := step O (groupOf a k) p.read (c.call R l (k l).1)
    ∃ p', p'.read = y.1 ∧ ProcGood (groupOf a k) p' ∧
      ∀ u, Reach (closes T a k s κ l c R p p' y.2) u → Reach (host T a k grp (.ask κ l c) s) u := by
  intro p O y
  have n := hY.size
  have len : (k l).1.length ≤ Usize.max := by
    have := hg.ok.2.2.2.2.1 _ (List.mem_ofFn.2 ⟨l, if_neg hl⟩)
    have := usize_big
    rename_i e; rw [e]; split <;> omega
  obtain ⟨v, hv, ev⟩ := spec_imp_exists (vec_spec _ len)
  obtain ⟨v', hv', ev'⟩ := spec_imp_exists (vec_spec (.ofFn R.1) (by have := usize_big; rw [List.length_ofFn]; omega))
  obtain ⟨p', e1, e2, e3⟩ := run_step ⟨hY.wide, hY.runs _ ((plain_for s κ l R _ c).lengths hY), hg⟩ good c hc R l
    (by have := l.isLt; omega) (k l).1 ⟨Y.set, (value (vec (k l).1)).getD (alloc.vec.Vec.new U8), (value (vec (.ofFn R.1))).getD (alloc.vec.Vec.new U8)⟩
    (by rw [Refine.Nilas.Code.value_ok hv, Refine.Nilas.Code.value_ok hv']; simp only [identityOf, Option.getD_some, ev, ev'])
  refine ⟨p', e2, e3, fun u hu => ?_⟩
  simp only [host, if_neg (not_or.2 ⟨hl, not_not.2 hc⟩)]
  refine .bind (reach_sample (a := R) (PMF.mem_support_uniformOfFintype _)) ?_
  erw [e1]
  exact hu

end Refine.RangeKeys.Witness
