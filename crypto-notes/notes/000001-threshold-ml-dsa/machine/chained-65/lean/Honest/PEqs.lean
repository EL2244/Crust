import Honest.POpen
/-! All relations hold. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
attribute [local irreducible] Par.task Packed.Real.at' Par.opening
omit H in
theorem alg_a {o r m : FP} (e : o = r - m - 0) : r = m + o := by grind
omit H in
theorem alg_b {o r t : FP} (e : o = r - 0 - t) : r = t + o := by grind
omit H in
theorem open3 (j : Nat) (v : Nat → FP) : R.opening 3 j v = v (isrc R.task j) * v (isrc R.task j) := by
  unfold Par.opening; exact if_pos rfl
theorem tz {n j : Nat} (hj : j < R.task.cnt n) (z : R.task.IsZero n j) (g : Nat) :
    tgt R ω (R.task.maskNo (R.live (cs R A ω key sd)) n j) g = 0 := by
  have := (R.task.maskNo_kind (live_ok R (cs R A ω key sd)).1 hj).2.2 z
  exact tgt_zero H this.1 this.2 g
theorem e_root (nr : ¬ RareP R A ω key sd) {n g : Nat} (hn : n < R.task.R) (hg : g < R.kap) :
    (aS R A ω key sd (isrc R.task n) g - aS R A ω key sd (iρ R.task n) g) * (aS R A ω key sd (isrc R.task n) g + aS R A ω key sd (iρ R.task n) g) = 0 ∧
      aS R A ω key sd (iρb R.task n) g * aS R A ω key sd (iρ R.task n) g = 1 := by
  have o := opened_true (A := A) (ω := ω) (key := key) H (n := 3) (j := n) (Nat.le_refl 3) (by omega) hn hg
  rw [tz H (n := 3) hn ⟨by omega, by omega, by omega⟩, open3] at o
  have nz := (not_rare nr).1 n g hn hg
  have r := a_root (A := A) (ω := ω) (key := key) H hn hg
  rw [r.1, r.2]
  generalize aS R A ω key sd (isrc R.task n) g = a at *
  generalize op R A ω key sd 3 n g = y at *
  have e : a * a = y := by rw [o]; grind
  have s := (LK.lowRoot_spec ⟨nz, a, e⟩).1
  have a0 : a ≠ 0 := fun z => nz (by rw [← e, z]; grind)
  have c := Packed.sign_complete (a := a) (ρ := LK.lowRoot y) (s.trans e.symm) a0
  refine ⟨c.1, ?_⟩
  have := c.2
  generalize (LK.lowRoot y)⁻¹ * LK.lowRoot y = w at *
  grind
theorem e_msk {i g : Nat} (hi : i < PM R.task) (hg : g < R.kap) :
    Val.rel R.task (aS R A ω key sd) (Packed.Real.at' R.task (Packed.Real.rm R.task i) (Packed.Real.jOf R.task i)) g =
      aS R A ω key sd (imask R.task i) g + aS R A ω key sd (iret R.task i) g := by
  obtain ⟨j1, j2, j3⟩ := Packed.Real.jOf_ok hi
  have r := Packed.Real.rm_range (T := R.task) i
  have o := opened_true (A := A) (ω := ω) (key := key) H (by omega) (by omega) j1 hg
  have c : Packed.Real.rm R.task i ≤ 10 ∧ ¬ ((Packed.Real.rm R.task i = 5 ∨ Packed.Real.rm R.task i = 6) ∧ Packed.Real.jOf R.task i < R.task.b) :=
    ⟨r.2, fun x => x.1.elim (fun y => j2.1 ⟨y, x.2⟩) fun y => j2.2.1 ⟨y, x.2⟩⟩
  rw [tz H j1 j2, Op.opening_rel (by omega), if_pos c, j3] at o
  rw [a_ret H hi hg]
  exact alg_a o
theorem e_mxd {p g : Nat} (hp : p < R.task.b) (hg : g < R.kap) :
    Val.rel R.task (aS R A ω key sd) (Packed.Real.at' R.task 5 p) g =
      Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (Val.unitAt R.task (aS R A ω key sd) (p / R.task.c)) (R.task.c * g + p % R.task.c) := by
  have κ := kap_eq H.ok H.pk
  have cp := R.task.c_pos
  have o := opened_true (A := A) (ω := ω) (key := key) H (n := 5) (j := p) (by omega) (by omega)
    (show p < R.task.b + 159 * R.task.G by omega) hg
  rw [show R.task.maskNo (R.live (cs R A ω key sd)) 5 p = R.task.mx p from if_pos ⟨rfl, hp⟩, Op.opening_rel (by omega),
    if_neg (fun x => x.2 ⟨.inl rfl, hp⟩), tgt_mx H hp] at o
  have hr : p % R.task.c < R.task.c := Nat.mod_lt _ cp
  have hu : p / R.task.c < 11 * R.task.K := Index.div_lt_of_lt_mul' (by rw [← R.task.b_eqc]; exact hp)
  have m := Packed.mix_congr (F := FP) (Layout.cover' (T := R.task)) ((2 : FP) ^ 8)⁻¹
    (a := Val.unitAt R.task (aS R A ω key sd) (p / R.task.c))
    (b := fun e => d0 R ω (R.task.mx (R.task.c * (p / R.task.c) + e % R.task.c)) (slP (e / R.task.c)) +
      Packed.mix 8 1 (fun e => op R A ω key sd 5 (R.task.c * (p / R.task.c) + e % R.task.c) (e / R.task.c)) e)
    (fun e he => by
      have x : e % R.task.c < R.task.c := Nat.mod_lt _ cp
      have h1 : R.task.c * (p / R.task.c) + e % R.task.c < R.task.b := by rw [R.task.b_eqc]; exact Index.divmod_lt x hu
      have h2 : e / R.task.c < R.kap := κ ▸ Index.div_lt_of_lt_mul' he
      have h3 : R.task.mx (R.task.c * (p / R.task.c) + e % R.task.c) < Packed.Lay.base R.task :=
        Nat.lt_of_lt_of_le (R.task.mx_lt h1) (by have := n0_eq R.task; unfold Packed.Lay.base; omega)
      show aS R A ω key sd (R.task.mx _) _ + aS R A ω key sd (iretM _ _) _ = _
      rw [a_dealt H h3 h2, a_retM H h1 h2, Index.divmod_div _ x, Index.divmod_mod _ x, Nat.div_add_mod e])
    (Index.divmod_lt hr (κ ▸ hg))
  have inv : ((2 : FP) ^ 8)⁻¹ * 1 * (2 : FP) ^ 8 = 1 := by
    have : ((2 : FP) ^ 8)⁻¹ * (2 : FP) ^ 8 = 1 := (shp H.ok H.pk []).inv
    generalize ((2 : FP) ^ 8)⁻¹ = x at *
    grind
  rw [m, Packed.mix_add, Packed.mix_mix 8 _ _ inv]
  simp only [Index.divmod_div _ hr, Index.divmod_mod _ hr, Nat.div_add_mod]
  exact alg_b o
theorem un_b {n g : Nat} (hn : n < R.task.wd * R.task.nun) (hg : g < R.kap) :
    tgt R ω (R.task.wd * R.task.nmx + n) g = bW R A ω key sd (R.task.un n g) := by
  have u : R.task.un n g < oS R.task := R.task.un_lt hn (kap_eq H.ok H.pk ▸ hg)
  have pl := Val.places R.task
  rw [tgt_un H hn hg, b_dealt H (by omega)]
theorem e_non {p g : Nat} (hp : p < R.task.b) (hg : g < R.kap) : Val.rel R.task (aS R A ω key sd) (Packed.Real.at' R.task 6 p) g =
    bW R A ω key sd (R.task.un (R.task.n6 (R.live (cs R A ω key sd)) p) g) + bW R A ω key sd (baseW R.task + R.task.κ * p + g) := by
  have o := opened_true (A := A) (ω := ω) (key := key) H (n := 6) (j := p) (by omega) (by omega)
    (show p < R.task.b + 187 * R.task.G by omega) hg
  have l : R.task.n6 (R.live (cs R A ω key sd)) p < R.task.wd * R.task.nun := Layout.n6_lt' (layG_ok H.ok H.pk (cs R A ω key sd)).1 hp
  rw [show R.task.maskNo (R.live (cs R A ω key sd)) 6 p = R.task.wd * R.task.nmx + R.task.n6 (R.live (cs R A ω key sd)) p from
      (if_neg (by omega)).trans (if_pos ⟨rfl, hp⟩), Op.opening_rel (by omega),
    if_neg (fun x => x.2 ⟨.inr rfl, hp⟩), un_b (A := A) (key := key) H l hg] at o
  rw [b_ret H hp hg]
  exact alg_b o
theorem e_fin {j g : Nat} (hj : j < 248 * R.task.G) (hg : g < R.kap) : Val.rel R.task (aS R A ω key sd) (Packed.Real.at' R.task 11 j) g =
    if j < 2 * R.task.G then R.opened (cs R A ω key sd) j g else bW R A ω key sd (R.task.un (R.task.n11 j) g) + R.opened (cs R A ω key sd) j g := by
  have o := opened_true (A := A) (ω := ω) (key := key) H (n := 11) (j := j) (by omega) (by omega) hj hg
  rw [Op.opening_rel (by omega), if_neg (by omega)] at o
  rw [word_true H hj hg]
  by_cases c : j < 2 * R.task.G
  · rw [tz H (n := 11) hj ⟨by omega, by omega, by omega⟩] at o
    rw [if_pos c, alg_b o]; grind
  · rw [show R.task.maskNo (R.live (cs R A ω key sd)) 11 j = R.task.wd * R.task.nmx + R.task.n11 j from
      (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos ⟨rfl, by omega⟩)),
      un_b (A := A) (key := key) H (Layout.n11_lt' (by omega) hj) hg] at o
    rw [if_neg c]; exact alg_b o
theorem eqs (nr : ¬ RareP R A ω key sd) : Val.Eqs (layG R (cs R A ω key sd)) (aS R A ω key sd) (bW R A ω key sd) := by
  have κ := kap_eq H.ok H.pk
  exact ⟨fun n hn g hg => (e_root H nr hn (κ ▸ hg)).1, fun n hn g hg => (e_root H nr hn (κ ▸ hg)).2,
    fun i hi g hg => e_msk H hi (κ ▸ hg), fun p hp g hg => e_mxd H hp (κ ▸ hg), fun p hp g hg => e_non H hp (κ ▸ hg),
    fun j hj g hg => e_fin H hj (κ ▸ hg), fun t ht => uSum_true H ht⟩
theorem good (nr : ¬ RareP R A ω key sd) : Good R ω (st R A ω key sd) (cs R A ω key sd) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, (true_eqs H.ok H.pk _ _ _).2 (eqs H nr)⟩
  · obtain ⟨g, h1, h2, _⟩ := consS (A := A) (ω := ω) (key := key) H hn
    rw [H.hon_eq]; exact ⟨g, h1, h2⟩
  · rw [H.hon_eq]; exact (consW H hn).cons
  · rw [H.hon_eq]; exact (consQ H (show n < 2816 * R.task.Kc + 2 * 16 by omega)).cons
omit H in
theorem take_snoc {α : Type} {l : List α} {r : Nat} (h : r < l.length) (d : α) : l.take r ++ [l.getD r d] = l.take (r + 1) := by
  rw [List.take_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem test9 (nr : ¬ RareP R A ω key sd) : R.testP ((cs R A ω key sd).take 9) ((cs R A ω key sd).getD 9 .nil) := by
  have l := (lens R A ω key sd).1
  have e := eqs H nr
  have sp := shp H.ok H.pk (cs R A ω key sd)
  have l9 : ((cs R A ω key sd).take 9).length = 9 := by rw [List.length_take, l]; rfl
  unfold Par.testP
  simp only [l9, Nat.reduceEqDiff, false_imp_iff, and_true, true_imp_iff]
  intro x hx g hg
  have hg' : g < R.task.κ := kap_eq H.ok H.pk ▸ hg
  have b : R.opened (cs R A ω key sd) x g = Sig.iv (candR R (signOf R (aS R A ω key sd)) x g < 16291530649) := by
    rw [← bit_clear H.ok H.pk (cs R A ω key sd) _ hx, ← rel_sign H.ok H.pk (cs R A ω key sd) e (sp.fin x) hg', e.fin x (by omega) g hg', Val.tdV,
      if_pos hx]; rfl
  rw [take_snoc (by omega), PP.opened_take R _ (Nat.le_refl 10), b]
  unfold Sig.iv
  split
  · exact .inr rfl
  · exact .inl rfl
end E2E.Hon.P
