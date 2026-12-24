import Model.PE.KeygenVals
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast

section
variable {R : Par} (h : R.Ok) {p : Nat} [FermatPrime p] (hp : 256 < p)
include h in
theorem honS_nodup : (R.hon R.S).Nodup := (S_nodup h).filter _
include h in
theorem honD_nodup : (R.hon R.D).Nodup := (D_nodup h).filter _
include h in
theorem i0_mem : R.i0 ∈ R.hon R.S := by
  have := hon_len h (S_nodup h) fun _ x => x
  have := h.S_len
  unfold Par.i0
  cases e : R.hon R.S with
  | nil => simp only [e, List.length_nil] at *; omega
  | cons a l => exact List.mem_cons_self
include h hp in
theorem wt_ell : lsum (R.hon R.S) (fun i => R.wt (placePt : Id → Zp p) i * ell placePt R.cOld (placePt i)) = 1 := by
  have hD := distinct_sub h hp (D_nodup h) (D_sub h)
  have e := interp_poly hD (ell_isPoly (placePt : Id → Zp p) R.cOld) (by have := h.S_cor; have := D_len h; have := h.f_pos; omega) 0
  rw [ell_zero fun c _ => placePt_ne hp c] at e
  rw [← e, interp, lsum_subset (honS_nodup h) (honD_nodup h)
    (fun i hi => mem_hon.2 ⟨D_sub h (mem_hon.1 hi).1, (mem_hon.1 hi).2⟩) fun i hi hi' => by
      have : i ∉ R.D := fun x => hi' (mem_hon.2 ⟨x, (mem_hon.1 hi).2⟩)
      simp only [Par.wt, this, if_false]; grind,
    lsum_subset (D_nodup h) (honD_nodup h) (fun i hi => (mem_hon.1 hi).1) fun i hi hi' => by
      have : R.C i = true := by simpa [mem_hon, hi] using hi'
      rw [ell_pt _ (mem_cOld h (D_sub h hi) this)]; grind]
  exact lsum_congr fun i hi => by simp only [Par.wt, (mem_hon.1 hi).1, if_true]
def lateU (R : Par) (d : Zp p) (i : Id) : Zp p :=
  R.wt placePt i * ell placePt R.cOld (placePt i) * d - if i = R.i0 then d else 0
include h hp in
theorem lateU_sum (d : Zp p) : lsum (R.hon R.S) (lateU R d) = 0 := by
  unfold lateU
  rw [lsum_sub, lsum_mul_right, wt_ell h hp, lsum_single (honS_nodup h) (i0_mem h) fun b _ hb => if_neg hb, if_pos rfl]
  grind
noncomputable def lateAmt (R : Par) (d : Nat → Zp p) : Amt (Zp p) := fun l a b n =>
  if l = .late ∧ n < 2902 then padAmt R.S (R.hon R.S) (lateU R (d n)) a b else 0
theorem lateAmt_quiet (d : Nat → Zp p) : Quiet R.C (lateAmt R d) := fun l a b n x => by
  unfold lateAmt; split
  · refine padAmt_zero _ _ _ fun y => ?_
    have a1 := (mem_hon.1 y.1).2; have a2 := (mem_hon.1 y.2).2
    rcases x with x | x | x
    · rw [a1] at x; cases x
    · rw [a2] at x; cases x
    · omega
  · rfl
include h hp in
theorem late_pad {d : Nat → Zp p} {st st' : Amt (Zp p)} {i : Id} (hs : Sh (fun _ => True) i (lateAmt R d) st st')
    (hi : i ∈ R.hon R.S) {n : Nat} (hn : n < 2902) : padAt st' .late R.S i n = padAt st .late R.S i n + lateU R (d n) i := by
  rw [padAt_sh hs trivial, ← padAmt_spec (S_nodup h) (honS_nodup h) (fun j hj => (mem_hon.1 hj).1) (lateU_sum h hp (d n)) i hi]
  simp only [lateAmt, hn, and_self, if_true]
end

theorem addPad_tab {F : Type} [Field F] (st : Amt F) (l : Lab) (G : List Id) (i : Id) (n : Nat) (g : Nat → F) :
    addPad st l G i (tab n g) = tab n fun k => g k + padAt st l G i k := by
  unfold addPad tab
  refine List.ext_getElem (by simp) fun k h1 h2 => by simp
theorem zipIdx_tab {F : Type} (n : Nat) (g : Nat → F) (f : F × Nat → F) : (tab n g).zipIdx.map f = tab n fun k => f (g k, k) := by
  unfold tab
  refine List.ext_getElem (by simp) fun k h1 h2 => by simp
theorem tab_congr {α : Type} {n : Nat} {g g' : Nat → α} (h : ∀ k, k < n → g k = g' k) : tab n g = tab n g' :=
  List.map_congr_left fun k hk => h k (List.mem_range.1 hk)

end E2E.PE
