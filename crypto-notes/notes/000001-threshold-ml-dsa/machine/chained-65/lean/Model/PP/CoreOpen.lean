import Model.PP.CoreOpenA
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Packed.Layout MM.Index
open E2E.PP.Val E2E.PP.Op
attribute [local irreducible] Par.task Real.at'

namespace Op
theorem alg1 (x y x' : FP) : x' + y - 0 - (x + y - 0) = x' - x := by grind
theorem alg2 (w : FP) : w - 0 - (w - 0) = 0 := by grind
theorem alg3 (m m' r : FP) : m' + r - m' - (m + r - m) = 0 := by grind
theorem alg4 {a a' r : FP} (h : (a - r) * (a + r) = 0) (h' : (a' - r) * (a' + r) = 0) : a' * a' - a * a = 0 := by grind
theorem alg5 (m m' r : FP) : m' + r - (m + r) = m' - m := by grind
theorem alg6 (p q : FP) : p - 0 - (q - 0) = p - q := by grind
theorem alg7 (p q : FP) : p + q - p = q := by grind
theorem alg8 (p : FP) : p + 0 = p := by grind
variable {R : Par}
theorem opening_rel {n : Nat} (c : n ≠ 3) (j : Nat) (a : Nat → Nat → FP) (g : Nat) :
    R.opening n j (a · g) = rel R.task a (Real.at' R.task n j) g
      - if n ≤ 10 ∧ ¬ ((n = 5 ∨ n = 6) ∧ j < R.task.b) then a (imask R.task (R.task.pmNo n j)) g else 0 := by
  have := plain_ev (T := R.task) a (Real.at' R.task n j) [] g
  simp only [plain, List.append_nil, lsum_nil] at this
  unfold Par.opening
  dsimp only
  rw [if_neg c]
  congr 1
  exact this.trans (alg8 _)
theorem T_eq (d : D R.task) (g : Nat) (p : A R.task → FP → FP) : (R.lay []).X.T d g p =
    if d.1 < R.task.nmx then Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (unit slP R.task.c (fun r => A0 R.task (R.task.c * (d.1 / R.task.c) + r)) p)
      (R.task.c * g + d.1 % R.task.c)
    else if d.1 < R.task.nmx + R.task.nun then p (A1 R.task (R.task.κ * (d.1 - R.task.nmx) + g)) (slP 0) else 0 := rfl
theorem T_zero {x : Nat} (h1 : R.task.wd * (R.task.nmx + R.task.nun) ≤ x) (h2 : x < R.task.wd * (R.task.nmx + R.task.nun + R.task.nzr))
    (g : Nat) (p : A R.task → FP → FP) : (R.lay []).X.T (D0 R.task (x / R.task.wd)) g p = 0 := by
  have a : x / R.task.wd < nD R.task := div_lt_of_lt_mul' h2
  have b : R.task.nmx + R.task.nun ≤ x / R.task.wd := (Nat.le_div_iff_mul_le R.task.wd_pos).2 (Nat.mul_comm _ _ ▸ h1)
  rw [T_eq, D0_val a, if_neg (by omega), if_neg (by omega)]
theorem T_unp {N g : Nat} (hN : N < R.task.wd * R.task.nun) (hg : g < R.task.κ) {Δ : A R.task → Nat → FP → FP} {w : Nat → FP}
    (hW : ∀ (x : Fin (a1 R.task)) y, y < R.task.wd → R.task.wd * x + y < baseW R.task → Δ (.inr x) y 0 = w (R.task.wd * x + y)) :
    ((R.lay []).X.T (D0 R.task ((R.task.wd * R.task.nmx + N) / R.task.wd)) g
      fun x => Δ x ((R.task.wd * R.task.nmx + N) % R.task.wd)) = w (R.task.un N g) := by
  have p := R.task.wd_pos
  have a : N / R.task.wd < R.task.nun := div_lt_of_lt_mul' hN
  have o := oS_lt (T := R.task)
  have bw := baseW_eq (T := R.task)
  have u : R.task.un N g < oS R.task := R.task.un_lt hN hg
  have e : R.task.wd * (R.task.κ * (N / R.task.wd) + g) + N % R.task.wd = R.task.un N g := rfl
  have l : R.task.κ * (N / R.task.wd) + g < a1 R.task := by
    rw [← (un_divmod (T := R.task) N (g := g)).1]; exact div_lt_cdiv p (by omega)
  rw [Nat.mul_add_div p, Nat.mul_add_mod, T_eq, D0_val (by unfold nD; omega), if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)),
    if_pos (Nat.add_lt_add_left a _), Nat.add_sub_cancel_left]
  have := hW ⟨R.task.κ * (N / R.task.wd) + g, l⟩ (N % R.task.wd) (Nat.mod_lt _ p)
    (show R.task.un N g < baseW R.task by omega)
  simp only [A1, Nat.mod_eq_of_lt l]
  exact this.trans (congrArg w e)
theorem T_mix {j g : Nat} (hj : j < R.task.b) (hg : g < R.task.κ) {Δ : A R.task → Nat → FP → FP} {w : Nat → Nat → FP}
    (hS : ∀ (x : Fin (a0 R.task)) y g, y < R.task.wd → g < R.task.κ → R.task.wd * x + y < Lay.base R.task →
      Δ (.inl x) y (slP g) = w (R.task.wd * x + y) g) :
    ((R.lay []).X.T (D0 R.task (R.task.mx j / R.task.wd)) g fun x => Δ x (R.task.mx j % R.task.wd))
      = Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (fun e => w (R.task.mx (R.task.c * (j / R.task.c) + e % R.task.c)) (e / R.task.c))
          (R.task.c * g + j % R.task.c) := by
  have p := R.task.wd_pos
  have hr : j % R.task.c < R.task.c := Nat.mod_lt _ R.task.c_pos
  have e := R.task.mx_dealing (u := j / R.task.c) hr
  rw [Nat.div_add_mod] at e
  have hu : j / R.task.c < 11 * R.task.K := div_lt_of_lt_mul' (R.task.b_eqc ▸ hj)
  have a : R.task.mx j / R.task.wd < R.task.nmx := div_lt_of_lt_mul' (R.task.mx_lt hj)
  rw [T_eq, D0_val (by unfold nD; omega), if_pos a, e.1, e.2, divmod_div _ hr, divmod_mod _ hr]
  refine mix_congr (cover' (T := R.task)) _ (fun x hx => ?_) (divmod_lt hr hg)
  have hx' : x % R.task.c < R.task.c := Nat.mod_lt _ R.task.c_pos
  have q : R.task.c * (j / R.task.c) + x % R.task.c < R.task.b := by rw [R.task.b_eqc]; exact divmod_lt hx' hu
  have i := idx (PM_pos (T := R.task)) q (R_pos (T := R.task))
  have f := R.task.mx_dealing (u := j / R.task.c) hx'
  have f' := Nat.div_add_mod (R.task.mx (R.task.c * (j / R.task.c) + x % R.task.c)) R.task.wd
  rw [f.1, f.2] at f'
  have l : R.task.c * (j / R.task.c / R.task.wd) + x % R.task.c < a0 R.task := by
    rw [← f.1]; exact div_lt_cdiv p (by omega)
  have := hS ⟨_, l⟩ (j / R.task.c % R.task.wd) (x / R.task.c) (Nat.mod_lt _ p) (div_lt_of_lt_mul' hx) (Nat.lt_of_le_of_lt (Nat.le_of_eq f') i.2.1)
  simp only [unit, A0, Nat.mod_eq_of_lt l]
  exact this.trans (congrArg (w · (x / R.task.c)) f')

variable (h : R.Ok) (k : R.pk)
include h k
theorem eqs_of {c0 a b} (t : TrueOn R c0 a b) : Eqs (layG R c0) a b := by
  have κ := (task_eq h k).2.2.1
  have d : Distinct (fun g => XP.emb (slP g)) (List.range R.kap) := XP.hom.distinct
    (Distinct.of_inj List.nodup_range fun i hi j hj => (sepP h k).slot i (List.mem_range.1 hi) j (List.mem_range.1 hj))
  refine (true_iff (L := layG R c0) (A := thru R a) (B := Par.upE b)
    (fun n g hg => interp_pt d _ (List.mem_range.2 (κ ▸ hg))) fun _ _ => rfl).1 ?_
  rw [κ]; exact t

theorem tgt_eq' {c0 a b a' b'} (Δ : A R.task → Nat → FP → FP) (t : TrueOn R c0 a b) (t' : TrueOn R c0 a' b') (s : SameRet R a a' b b')
    (hS : ∀ (x : Fin (a0 R.task)) y g, y < R.task.wd → g < R.kap → R.task.wd * x + y < Lay.base R.task →
      Δ (.inl x) y (slP g) = a' (R.task.wd * x + y) g - a (R.task.wd * x + y) g)
    (hW : ∀ (x : Fin (a1 R.task)) y, y < R.task.wd → R.task.wd * x + y < baseW R.task →
      Δ (.inr x) y 0 = b' (R.task.wd * x + y) - b (R.task.wd * x + y))
    {n j g : Nat} (hj : j < R.task.cnt n) (hg : g < R.kap) :
    R.opening n j (a' · g) - R.opening n j (a · g) =
      (R.lay []).X.T (D0 R.task (R.task.maskNo (R.live c0) n j / R.task.wd)) g
        fun x => Δ x (R.task.maskNo (R.live c0) n j % R.task.wd) := by
  have e := eqs_of h k t
  have e' := eqs_of h k t'
  have κ := (task_eq h k).2.2.1
  rw [← κ] at hg hS
  have lv := (live_ok R c0).1
  have kd := R.task.maskNo_kind lv hj
  have r := cnt_range hj
  by_cases c5 : n = 5 ∧ j < R.task.b
  · obtain ⟨rfl, hb⟩ := c5
    have m : R.task.maskNo (R.live c0) 5 j = R.task.mx j := if_pos ⟨rfl, hb⟩
    have u : j / R.task.c < 11 * R.task.K := div_lt_of_lt_mul' (R.task.b_eqc ▸ hb)
    rw [m, T_mix hb hg (w := fun n g => a' n g - a n g) hS, opening_rel (by omega), opening_rel (by omega),
      if_neg (fun x => x.2 ⟨.inl rfl, hb⟩), if_neg (fun x => x.2 ⟨.inl rfl, hb⟩)]
    have x := e.mxd j hb g hg
    have x' := e'.mxd j hb g hg
    have y : Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (fun y => unitAt R.task a' (j / R.task.c) y - unitAt R.task a (j / R.task.c) y)
        (R.task.c * g + j % R.task.c) = Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (fun y =>
          a' (R.task.mx (R.task.c * (j / R.task.c) + y % R.task.c)) (y / R.task.c)
            - a (R.task.mx (R.task.c * (j / R.task.c) + y % R.task.c)) (y / R.task.c)) (R.task.c * g + j % R.task.c) := by
      congr 1; funext y
      have q : R.task.c * (j / R.task.c) + y % R.task.c < R.task.b := by
        rw [R.task.b_eqc]; exact divmod_lt (Nat.mod_lt _ R.task.c_pos) u
      have i := idx (PM_pos (T := R.task)) q (R_pos (T := R.task))
      simp only [unitAt, Val.av]
      rw [s.1 _ ⟨i.2.2.2.2.2.1, i.2.2.2.2.2.2.1⟩]; exact alg5 _ _ _
    rw [← y, mix_sub, alg6]
    exact congr (congrArg _ x') x
  by_cases c6 : n = 6 ∧ j < R.task.b
  · obtain ⟨rfl, hb⟩ := c6
    have m : R.task.maskNo (R.live c0) 6 j = R.task.wd * R.task.nmx + R.task.n6 (R.live c0) j := by
      unfold Task.maskNo; rw [if_neg c5, if_pos ⟨rfl, hb⟩]
    have l : R.task.n6 (R.live c0) j < R.task.wd * R.task.nun := by
      have := R.task.n6_lt lv hb; have := R.task.nun_cover; omega
    rw [m, T_unp l hg (w := fun n => b' n - b n) hW, opening_rel (by omega), opening_rel (by omega),
      if_neg (fun x => x.2 ⟨.inr rfl, hb⟩), if_neg (fun x => x.2 ⟨.inr rfl, hb⟩)]
    have x : rel R.task a (Real.at' R.task 6 j) g = b (R.task.un (R.task.n6 (R.live c0) j) g) + b (baseW R.task + R.task.κ * j + g) :=
      e.non j hb g hg
    have x' : rel R.task a' (Real.at' R.task 6 j) g = b' (R.task.un (R.task.n6 (R.live c0) j) g) + b' (baseW R.task + R.task.κ * j + g) :=
      e'.non j hb g hg
    have w := divmod_lt hg hb
    rw [x, x', s.2 (baseW R.task + R.task.κ * j + g) ⟨by omega, by unfold nW; omega⟩]; exact alg1 _ _ _
  by_cases c11 : n = 11
  · subst c11
    have hj' : j < 248 * R.task.G := hj
    have x : rel R.task a (Real.at' R.task 11 j) g = tdV (layG R c0) b j g := e.fin j hj' g hg
    have x' : rel R.task a' (Real.at' R.task 11 j) g = tdV (layG R c0) b' j g := e'.fin j hj' g hg
    rw [opening_rel (by omega), opening_rel (by omega), if_neg (by omega), if_neg (by omega), x, x']
    unfold tdV
    by_cases c : j < 2 * R.task.G
    · have z := kd.2.2 ⟨c5, c6, by omega⟩
      rw [T_zero z.1 z.2, if_pos c, if_pos c]; exact alg2 _
    · have m : R.task.maskNo (R.live c0) 11 j = R.task.wd * R.task.nmx + R.task.n11 j := by
        unfold Task.maskNo; rw [if_neg c5, if_neg c6, if_pos ⟨rfl, by omega⟩]
      rw [m, T_unp (n11_lt' (by omega) hj') hg (w := fun n => b' n - b n) hW, if_neg c, if_neg c]; exact alg1 _ _ _
  have z := kd.2.2 ⟨c5, c6, fun x => c11 x.1⟩
  rw [T_zero z.1 z.2]
  by_cases c3 : n = 3
  · subst c3
    have hj' : j < R.task.R := hj
    have i := idx (PM_pos (T := R.task)) (b_pos _) hj'
    have x := e.sq j hj' g hg
    have x' := e'.sq j hj' g hg
    rw [s.1 (iρ R.task j) ⟨by omega, by omega⟩] at x'
    unfold Par.opening
    simp only [if_true]; exact alg4 x x'
  · have m : n ≤ 10 ∧ ¬ ((n = 5 ∨ n = 6) ∧ j < R.task.b) :=
      ⟨by omega, fun x => x.1.elim (fun y => c5 ⟨y, x.2⟩) fun y => c6 ⟨y, x.2⟩⟩
    have mk := masked_of hj c3 m
    have p := (Real.rm_pm mk).1
    have i := idx p (b_pos _) (R_pos (T := R.task))
    have q : (layG R c0).msk (R.task.pmNo n j) = Real.at' R.task n j := Real.msk_eq mk
    have x := e.msk _ p g hg
    have x' := e'.msk _ p g hg
    rw [q] at x x'
    rw [opening_rel c3, opening_rel c3, if_pos m, if_pos m, x, x']
    simp only [Val.av]
    rw [s.1 _ ⟨i.2.2.2.1, i.2.2.2.2.1⟩]; exact alg3 _ _ _

theorem uprods_lt (c0 : List Common) (x : Nat) :
    ∀ p ∈ (R.lay c0).uprods x, p.1.below (nW R.task) ∧ p.2.below (nW R.task) := fun p hp =>
  have := uprods_on (L := layG R c0) (layG_ok h k c0).1 (Nat.le_refl 7) x p hp
  ⟨fun q hq => (this.1 q hq).1, fun q hq => (this.2 q hq).1⟩
end Op

theorem openSpec {R : Par} (h : R.Ok) (k : R.pk) : OpenSpec R where
  congr _ _ _ _ hj e := opening_congr hj fun m hm => e m (Nat.lt_of_lt_of_le hm (lim_le _ (cnt_range hj).2).2)
  poly _ _ _ _ hj hA := opening_poly hj hA
  take v i tr r _ h1 hj := opening_congr hj fun _ hm => onS_pre v i tr h1 (by have := cnt_range hj; omega) hm
  tgt _ _ _ _ _ Δ t t' s hS hW _ _ _ hj hg := tgt_eq' h k Δ t t' s hS hW hj hg
  uval c0 a b t x hx := by
    have : (R.lay c0).C.uval x (fun n _ => b n) 0 = b (oU R.task + x) + Par.uSum c0 x := (eqs_of h k t).u x hx
    rw [this]; exact alg7 _ _
  upoly c0 x d B hB := IsPoly.lsum (g := fun (p : Packed.Aff FP × Packed.Aff FP) y => p.1.fn B y * p.2.fn B y) fun p hp =>
    (Aff.isPoly (uprods_lt h k c0 x p hp).1 hB).mul (Aff.isPoly (uprods_lt h k c0 x p hp).2 hB)
  ucongr c0 x v v' e := lsum_congr fun p hp => by
    rw [Aff.congr (uprods_lt h k c0 x p hp).1 (b := fun n _ => v' n) e, Aff.congr (uprods_lt h k c0 x p hp).2 (b := fun n _ => v' n) e]

end E2E.PP
