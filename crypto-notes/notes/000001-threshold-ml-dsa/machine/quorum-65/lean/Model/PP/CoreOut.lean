import Model.PP.CoreMove
import Model.PE.Late
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open E2E.PE (Near mem_hon)
attribute [local irreducible] Par.task Task.M1 Task.M2 Task.M Real.at'

section
variable {F : Type} [Field F]
def evA (φ : Packed.Aff F) (v : Nat → F) : F := φ.fn (fun m _ => v m) 0
theorem evA_fit {pt : Id → F} {d N : Nat} {H : List Id} {φ : Packed.Aff F} (hφ : φ.below N) {s : Id → Nat → F} {a : Nat → F}
    (e : ∀ n, n < N → Fit pt d H (s · n) (a n)) : Fit pt d H (fun j => evA φ (s j)) (evA φ a) :=
  (Fit.lsum (sh := fun p j => p.1 * s j p.2) (v := fun p => p.1 * a p.2) fun p hp => (e _ (hφ p hp)).smul _).add (Fit.const _ _ _ _)
theorem evA_move {N : Nat} {φ : Packed.Aff F} (hφ : φ.below N) {s s' a a' : Nat → F} {c : F}
    (e : ∀ n, n < N → s' n = s n + (a' n - a n) * c) : evA φ s' = evA φ s + (evA φ a' - evA φ a) * c := by
  unfold evA Packed.Aff.fn
  dsimp only
  rw [lsum_congr (g := fun p => p.1 * s p.2 + (p.1 * a' p.2 - p.1 * a p.2) * c) fun p hp => by rw [e _ (hφ p hp)]; grind,
    lsum_add, lsum_mul_right, lsum_sub]
  grind
theorem evA_var (m : Nat) (x : F) (v : Nat → F) : v m + x = evA ⟨[(1, m)], x⟩ v := by
  simp only [evA, Packed.Aff.fn, lsum_cons, lsum_nil]; grind
theorem evA_zero (v : Nat → F) : 0 = evA ⟨[], 0⟩ v := by simp only [evA, Packed.Aff.fn, lsum_nil]; grind
theorem below_var {N m : Nat} (h : m < N) (x : F) : Packed.Aff.below ⟨[((1 : F), m)], x⟩ N := fun p hp => by
  rw [List.mem_singleton.1 hp]; exact h
end
theorem sec_ext {a b : Sec} (e : a.p = b.p) (e' : a.q = b.q) : a = b := by cases a; cases b; cases e; cases e'; rfl

variable {R : Par} (h : R.Ok) (k : R.pk) {t : RunSt} {c0 : List Common}
include h k
theorem candP_some {a e : Nat} (x : R.candP c0 a = some e) : e + 1 < 2 * R.task.G := by
  have K := (K_eq h k).1
  have G := R.task.coverT
  rw [K] at G
  have κ := (task_eq h k).2.2.1
  unfold Par.candP Par.T at x
  simp only [] at x
  split at x
  · have : a / R.kap < R.task.G := div_lt_of_lt_mul' (by rw [← κ]; omega)
    cases x; omega
  · cases x
theorem out_forms : (∀ n, ∃ φ : Packed.Aff FP, φ.below (nW R.task) ∧ ∀ b u, (R.outP c0 b u).p n = evA φ b) ∧
    ∀ n, ∃ φ : Packed.Aff Fq, φ.below (2816 * R.task.Kc) ∧ ∀ b u, (R.outP c0 b u).q n = evA φ u := by
  have ou := Layout.oS_lt (T := R.task)
  have bw := Layout.baseW_eq (T := R.task)
  have L := (layG_ok h k c0).1
  have κ := (task_eq h k).2.2.1
  have eU : oU R.task = oS R.task + 2816 := rfl
  have eE : oE R.task = oX R.task + nExt R.task.K R.task.w := rfl
  have eX : oX R.task = oU R.task + 648 * R.task.K := rfl
  have K := (K_eq h k).1
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases c : n < 2816
    · exact ⟨_, below_var (m := oS R.task + n) (by omega) 0, fun b u => by rw [← evA_var]; simp only [Par.outP, c, if_true]; grind⟩
    by_cases cx : xb ≤ n
    · by_cases cy : R.inX n
      · have := PE.xNo_lt cy
        rw [← K, ← (task_eq h k).2.2.2.2] at this
        exact ⟨_, below_var (m := oX R.task + R.xNo n) (by omega) 0,
          fun b u => by rw [← evA_var]; simp only [Par.outP, c, cx, cy, if_true, if_false]; grind⟩
      · exact ⟨⟨[], 0⟩, nofun, fun b u => by rw [← evA_zero]; simp only [Par.outP, c, cx, cy, if_true, if_false, Bool.false_eq_true]⟩
    by_cases c2 : (n - 2816) % 3710 < 3464
    · by_cases a1 : (n - 2816) / 3710 < R.K
      · have a1' : (n - 2816) / 3710 < R.task.K := K ▸ a1
        by_cases c1 : (n - 2816) % 3710 < 2816
        · have y := Layout.nc_lo L (p := (R.task.crd ((n - 2816) / 3710) ((n - 2816) % 3710)).1) (l := 7)
            (R.task.crd_lt a1' c1) (R.task.crd_slot_lt ((n - 2816) / 3710) ((n - 2816) % 3710)) (Nat.le_refl _)
          refine ⟨(R.lay c0).ncA _ _, fun p hp => ?_,
            fun b u => by simp only [Par.outP, c, cx, c2, a1, c1, _root_.not_true, if_false, if_true]; rfl⟩
          simp only [Layout.ncA, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact y.1.1
          · exact y.2.1
        · exact ⟨_, below_var (m := oU R.task + (648 * ((n - 2816) / 3710) + ((n - 2816) % 3710 - 2816))) (by omega)
            (Par.uSum c0 (648 * ((n - 2816) / 3710) + ((n - 2816) % 3710 - 2816))),
            fun b u => by rw [← evA_var]; simp only [Par.outP, c, cx, c1, c2, a1, _root_.not_true, if_false, if_true]⟩
      · exact ⟨⟨[], 0⟩, nofun, fun b u => by
          rw [← evA_zero]; simp only [Par.outP, c, cx, c2, a1, not_false_eq_true, if_false, if_true]⟩
    cases e : R.candP c0 ((n - 2816) / 3710) with
    | none => exact ⟨⟨[], 0⟩, nofun, fun b u => by rw [← evA_zero]; simp only [Par.outP, c, cx, c2, e, if_false]⟩
    | some x =>
      have a2 := candP_some h k e
      refine ⟨(R.lay c0).tdA _ _, fun p hp => ?_, fun b u => by simp only [Par.outP, c, cx, e, c2, if_false]; rfl⟩
      unfold Layout.tdA at hp
      rw [if_neg (by omega)] at hp
      have := R.task.un_lt (Layout.n11_lt' (T := R.task) (j := 2 * R.task.G + 123 * x + ((n - 2816) % 3710 - 3464)) (by omega) (by omega))
        (h := (n - 2816) / 3710 % R.kap) (κ ▸ Nat.mod_lt _ R.task.κ_pos)
      rw [List.mem_singleton.1 hp]
      unfold oS at ou eU; simp only; omega
  · by_cases e : n / 2816 < R.K
    · have := (live_ok R c0).1.lt _ (K ▸ e)
      exact ⟨_, below_var (m := 2816 * R.live c0 (n / 2816) + n % 2816) (by omega) 0,
        fun b u => by rw [← evA_var]; simp only [Par.outP, e, if_true]; grind⟩
    · exact ⟨⟨[], 0⟩, nofun, fun b u => by rw [← evA_zero]; simp only [Par.outP, e, if_false]⟩

theorem out_fit {ω : Om} (g : Good R ω t c0) :
    FitS R.f (R.hon R.S) (R.outAt ω t c0) (R.outP c0 (secW R ω t) (secQ R ω t)) ∧
    secOf (R.hon R.S) (R.outAt ω t c0) = R.outP c0 (secW R ω t) (secQ R ω t) := by
  obtain ⟨x, y⟩ := out_forms h k (c0 := c0)
  have D := distH h k
  have z := (hon_sizes h k).2.2.1
  have F : FitS R.f (R.hon R.S) (R.outAt ω t c0) (R.outP c0 (secW R ω t) (secQ R ω t)) := by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨φ, a, b⟩ := x n
      simp only [outAt_eq k, b]
      exact evA_fit a fun m hm => have p := PW_facts h k g (n := m) (by omega); ⟨_, p.1, fun j hj => (p.2.1 j hj).symm, p.2.2⟩
    · obtain ⟨φ, a, b⟩ := y n
      simp only [outAt_eq k, b]
      exact evA_fit a fun m hm => ⟨interp ptQ (R.hon R.S) fun j => atQ R ω t j m, cons_poly D.2.2 z (g.consQ m (by omega)),
        fun j hj => (interp_pt D.2.2 (fun j => atQ R ω t j m) hj).symm,
        (show secQ R ω t m = _ from if_pos (show m < R.task.n2 by unfold Task.n2; omega)).symm⟩
  exact ⟨F, sec_ext (funext fun n => (Fit.eq_interp D.2.1 z (F.1 n)).symm) (funext fun n => (Fit.eq_interp D.2.2 z (F.2 n)).symm)⟩
theorem out_move {ω ω' : Om} {b' : Nat → FP} {c' : Nat → Fq} {i : Id}
    (u : ∀ n, n < nW R.task + 12 → atW R ω' t i n = atW R ω t i n + (b' n - secW R ω t n) * ell ptP R.cOld (ptP i))
    (v : ∀ n, n < R.task.n2 → atQ R ω' t i n = atQ R ω t i n + (c' n - secQ R ω t n) * ell ptQ R.cOld (ptQ i)) :
    R.outAt ω t c0 i = (R.outAt ω' t c0 i).add (((R.outP c0 (secW R ω t) (secQ R ω t)).sub (R.outP c0 b' c')).at R.cOld i) := by
  obtain ⟨x, y⟩ := out_forms h k (c0 := c0)
  refine sec_ext (funext fun n => ?_) (funext fun n => ?_)
  · obtain ⟨φ, a, b⟩ := x n
    simp only [outAt_eq k, Sec.add, Sec.sub, Sec.at, b]
    rw [evA_move a fun m hm => u m (by omega)]; grind
  · obtain ⟨φ, a, b⟩ := y n
    simp only [outAt_eq k, Sec.add, Sec.sub, Sec.at, b]
    rw [evA_move a fun m hm => v m (by unfold Task.n2; omega)]; grind

end E2E.PP
