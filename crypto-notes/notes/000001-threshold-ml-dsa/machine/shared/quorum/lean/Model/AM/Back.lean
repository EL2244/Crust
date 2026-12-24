import Model.AM.Send
set_option linter.unusedSectionVars false
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open E2E.PE (mem_hon tr)
open E2E.PP
attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M Par.opening

section
variable {F : Type} [Field F] {pt : Id → F} {G H0 : List Id} {u : Nat → Id → F} {wd : Nat} {δ δ' : Nat → F → F}
theorem dAmt_cancel (e : ∀ n, ∀ b ∈ G, δ n (pt b) + δ' n (pt b) = 0) (a b : Id) (ι : Nat) :
    dAmt pt G H0 u wd δ a b ι + dAmt pt G H0 u wd δ' a b ι = 0 := by
  unfold dAmt Packed.spread
  split
  · rename_i hb
    split
    · rw [← lsum_add]
      exact lsum_eq_zero fun k _ => by have := e (wd * ι + k) b hb; grind
    · grind
  · grind
end

variable {R : Par} {i : Id} (x : Ctx R i) {t : RunSt} {c0 : List Common} {b : Nat → FP} {c : Nat → Fq} (hb : ∀ n, RetW R n → b n = 0)
include x hb
theorem showU_cancel (ω : Om) (r n : Nat) {j : Id} (hj : j ∈ R.hon (grp R r)) :
    showU R t c0 b i false ω r n j + showU R t c0 b i true (mv R t c0 b c i false ω) r n j = 0 := by
  have h := x.h; have k := x.k
  have d5 : r = 5 → j ∈ R.D := fun e => by rw [e] at hj; exact (mem_hon.1 hj).1
  have jp : j ∈ R.places := by
    by_cases e : r = 5
    · exact S_sub (D_subS k (d5 e))
    · rw [show grp R r = R.places from if_neg e] at hj; exact (mem_hon.1 hj).1
  have sS := fun n (hn : n < nS R.task) => onS_mv x (t := t) (c0 := c0) b c false ω jp (t.tr j) (n := n) (Nat.lt_add_right 12 hn)
  have sW := fun (d : j ∈ R.D) n (hn : n < nW R.task) =>
    onW_mv x (t := t) (c0 := c0) b c false ω hb (D_subS k d) (t.tr j) (n := n) (Nat.lt_add_right 12 hn)
  have e1 := terms_congr h k (c0 := c0) r j d5 (openSpec h k) sS sW
  have e2 := terms_congr h k (c0 := c0) r j d5 (openSpec h k) sS (b := R.onW (R.viewAt ω t j) j (t.tr j))
    (b' := fun m => R.onW (R.viewAt (mv R t c0 b c i false ω) t j) j (t.tr j) m + b m * mu R i true (ptP j)) fun d n hn => by
      have := mu_neg (R := R) (i := i) (ptP j)
      simp only [sW d n hn]; grind
  unfold showU atS atW
  rw [e1, e2]; grind
theorem mv_mv (ω : Om) : mv R t c0 b c i true (mv R t c0 b c i false ω) = ω := by
  have m := (rnd x (t := t) (c0 := c0) b c false ω hb).cancel x.h x.h' (L_le x) (dP' := dX R b i true) (dQ' := dY R c i true)
    (fun j _ n _ => by have := mu_neg (R := R) (i := i) (ptP j); unfold dX; grind)
    fun j _ n _ => by have := mu_neg (R := R) (i := i) (ptQ j); unfold dY; grind
  have e : (((mv R t c0 b c i false ω).1, (mv R t c0 b c i false ω).2.1,
      MK.swB (un R c0) i (MK.partner R i) (mv R t c0 b c i false ω).2.2) : Om) = tr (amt R t c0 b c i false ω) ω :=
    Prod.ext rfl (Prod.ext rfl (MK.swB_swB _ _ _ _))
  show tr (amt R t c0 b c i true (mv R t c0 b c i false ω)) (_, _, _) = ω
  rw [e]
  refine tr_cancel (fun l u v n => ?_) (fun l u v n => ?_) ω
  · simp only [amt, amtP]
    split
    · split
      · exact dAmt_cancel (fun _ _ _ => by grind) _ _ _
      · exact dAmt_cancel (fun _ y _ => by have := mu_neg (R := R) (i := i) (ptP y); grind) _ _ _
      · exact dAmt_cancel (fun _ y hy => by rw [extP_pt x.h x.k _ hy]; split <;> grind) _ _ _
      · grind
      · unfold pads
        split
        · exact star_cancel _ (fun j hj => showU_cancel x hb ω _ n hj) u v
        · exact (m _ u v n).1
    · grind
  · have a := (m l u v n).2
    have z : amtQ R (fun m y => c m * mu R i false y) l u v n + amtQ R (fun m y => c m * mu R i true y) l u v n = 0 := by
      unfold amtQ
      split
      · exact dAmt_cancel (fun _ y _ => by have := mu_neg (R := R) (i := i) (ptQ y); grind) _ _ _
      · grind
    simp only [amt]; grind
omit hb in
theorem outP_congr {v v' : Nat → FP} {u u' : Nat → Fq} (ev : ∀ n, n < nW R.task + 12 → v' n = v n)
    (eu : ∀ n, n < R.task.n2 → u' n = u n) : R.outP c0 v' u' = R.outP c0 v u := by
  obtain ⟨p, q⟩ := out_forms x.h x.k (c0 := c0)
  refine sec_ext (funext fun n => ?_) (funext fun n => ?_)
  · obtain ⟨φ, a, e⟩ := p n
    rw [e, e]; exact Aff.congr a fun m hm => ev m (by omega)
  · obtain ⟨φ, a, e⟩ := q n
    rw [e, e]; exact Aff.congr a fun m hm => eu m (by unfold Task.n2; omega)
omit hb in
theorem out_mv {Δ : Sec} (F : Filled R c0 Δ b c) (ω : Om) {j : Id} (hj : j ∈ R.hon R.S) :
    R.outAt ω t c0 j = (R.outAt (mv R t c0 b c i false ω) t c0 j).add (mAt Δ R i j) := by
  have hS := (mem_hon.1 hj).1
  rw [outAt_eq x.k, outAt_eq x.k, outP_congr x (v' := atW R (mv R t c0 b c i false ω) t j)
    (u' := atQ R (mv R t c0 b c i false ω) t j)
    (fun n hn => onW_mv x b c false ω F.ret hS _ hn) (fun n hn => onQ_mv x b c false ω hS _ hn), F.out]
  refine sec_ext (funext fun n => ?_) (funext fun n => ?_) <;>
    simp only [Sec.add, Sec.sub, Sec.at, mAt, mu, atW, atQ, Bool.false_eq_true, if_false] <;> grind

end E2E.AD.MP
