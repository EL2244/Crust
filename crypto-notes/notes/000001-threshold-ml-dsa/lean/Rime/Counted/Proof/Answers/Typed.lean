import Rime.Counted.Proof.Answers.Top
import Rime.Counted.Proof.Answers.TypedX
import Rime.Counted.Proof.Library.Answers.BitsGen
open Cost Rime.Counted.Library.Tables Rime.Counted.Strings
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 4000
set_option maxRecDepth 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Cost.Flat Cost.Circuit.Lazy
open Cost.Circuit
open Cost.Circuit.Ab (nat kn)
open Rime
open Common (Bytes)
open Cost.Data (code)
open Rime.Counted.Strings (nearIn pubHead underCode underOver)

abbrev lenC : Code := .comp (ap .sub .id (by' .sub .id (2 ^ 64))) (by' .shr (by' .sub (by' .bits strC 0) 1) 3)
abbrev strS : Code := .comp strC .snd
abbrev amountC (t : ℕ) : Code := by' .shl (.ite (by' .eq (by' .low strS 208) (spell "rime/masked-65/session")) (by' .sub .fst (144 + t))
  (ap .sub .fst (ap .sub .fst (by' .low (by' .shr strS 1168) 64)))) 3
abbrev imagesC (x : Caps) : Code := .ite (by' .low (by' .shr strS (8 * (pubStart x + pubImages x))) 1)
  (.comp (underCode 14) (by' .low (by' .shr strS (8 * pubStart x)) (8 * pubImages x))) (.num 0)
abbrev windC (x : Caps) : Code := .pair (by' .low (by' .add strS 0) 1) (.pair (by' .low strS 2048) (.pair (by' .low .fst 65) (.pair (by' .low strS 208)
  (.pair (by' .low (ap .shr (by' .shr strS 1152) (amountC (ctTail x))) 3200) (imagesC x)))))
def windCx : Cx := ⟨fun i => if i < 5 then .comp .fst (down i) else if i = 5 then down 5 else .num 0, fun _ => .num 0⟩
def typedC (x : Caps) : Code := .comp ((typedX (rowOf x)).code windCx 0) (.comp (windC x) (.pair lenC .id))
def pubBits (ρ : Row) : ℕ := 8 * (168 + 32 * ρ.n * (ρ.n + 1) + 4416 * (sets ρ.n (ρ.t - 1)).length) + 1
variable {x : Caps}
theorem pub_bits : pubBits x.ρ = 8 * (pubStart x + pubImages x) + 1 := rfl
structure Rw.Ok (P : Rw) : Prop where
  (n : P.n ≤ 5) (t : 2 ≤ P.t ∧ P.t ≤ 5) (K : P.K ≤ 244) (low : P.low < 2 ^ 32) (high : P.high < 2 ^ 32) (tail : P.tail < 500000) (wraps : P.wraps < 500000) (pub : P.pub < 2 ^ 16)
theorem row_facts (h : x.ρ ∈ Rime.rows) : (rowOf x).Ok ∧ 9192 ≤ pubStart x + pubImages x ∧ pubImages x ≤ 44160 := by
  have r := row_small h; have := parts_le h; have := parts_ge h
  have w : 192 * bits 1 * x.ρ.K ≤ 192 * 10 * 244 := Nat.mul_le_mul (by decide) (by omega)
  have : x.ρ.n * (x.ρ.n + 1) ≤ 5 * 6 := Nat.mul_le_mul (by omega) (by omega)
  have : 2 * 3 ≤ x.ρ.n * (x.ρ.n + 1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨⟨r.1, ⟨r.2.1, r.2.2.1.trans r.1⟩, r.2.2.2.2.1, by simp only [rowOf]; exact mask_lt r.1, by simp only [rowOf]; exact mask_lt r.1, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [rowOf, ctTail, pubStart, pubImages, mul_assoc] at * <;> omega
theorem typed_ok {P : Rw} (o : P.Ok) : (typedX P).Ok (fun _ => 0) 0 := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := o
  simp (decide := true) only [typedX, shapes, viewX, ctX, pubX, headX, laidX, entryX, maskX, isN, le', cutOf, Ts.code, Rs.code, ands, ors, and', or', not', List.map,
    X.Ok, d, e, true_and, and_true, false_implies, Bool.false_eq_true, Nat.reduceMul, Nat.reduceAdd]
  omega
theorem typed_erase (P : Rw) : (typedX P).erase = (typedX ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).erase := by
  simp only [typedX, shapes, viewX, ctX, pubX, headX, laidX, entryX, maskX, isN, le', cutOf, Ts.code, Rs.code, ands, ors, and', or', not', List.map, X.erase]
theorem typed_counts (P : Rw) : let e := typedX P
    e.w winds 0 = 1 ∧ e.s winds 0 = 1 ∧ e.slim winds 0 = true ∧ e.u winds 0 0 ≤ 55750 ∧ e.r winds 0 = 0 ∧ e.steps winds 0 0 ≤ 514100 := by
  obtain ⟨a, b, c, d, e, f⟩ := (typedX P).erased (K := winds) (Γ := 0) (D := 0)
  dsimp only; rw [← a, ← b, ← c, ← d, ← e, ← f, typed_erase]; decide +kernel
section
variable {L : Lent} {a g w : ℕ} {V : Shape → Prop}
def underU : ℕ → ℕ | 0 => 90 | k + 1 => 2 * underU k + 2 * (23 * 2 ^ k).size + 27
theorem gp_zero {P} : Gp L a g (.num 0) P (Num 0 0) 1 := gp_num.into fun _ e => e ▸ num_zero
theorem gp_under : ∀ k ≤ 14, Gp L a g (underCode k) (Num (23 * 2 ^ k) 0) (Num 1 1) (underU k)
  | 0, _ => ((lp_ite (((gp_num.into fun _ => is_num (k := 23) (by decide +kernel)).with gp_id).then (gp_sub (q := 23) (by decide)))
      (gp_num.into fun _ => is_num (k := 1) le_rfl) gp_zero).into fun _ q => q.mono le_rfl (by decide)).gp fun d => by
        have := cut_most d (max 1 0 + 1); simp only [underU]; omega
  | k + 1, h => by
    have : 2 ^ k ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos (by omega)
    have i := gp_under k (by omega)
    have x := ((gp_by (gp_id (L := L) (a := a) (g := g) (P := Num (23 * 2 ^ (k + 1)) 0)) (gt_lowBy (i := 23 * 2 ^ k))).into fun _ q => q.mono (min_le_right ..) (by omega)).then i
    have y := ((gp_by (gp_id (L := L) (a := a) (g := g) (P := Num (23 * 2 ^ (k + 1)) 0)) (gt_shrBy (i := 23 * 2 ^ k))).into fun _ q => q.mono (by omega) (by omega)).then i
    have : (23 * 2 ^ k).size ≤ 20 := sz (by omega)
    exact ((lp_ite x y gp_zero).into fun _ q => q.mono le_rfl (by decide)).gp fun d => by
      have := cut_most d (max 1 0 + 1); simp only [underU, pow_succ] at *; omega
abbrev Wind : Shape → Prop := Nd (Reg 1 1) (Nd (Num 2048 0) (Nd (Num 65 0) (Nd (Num 208 0) (Nd (Num 3200 0) (Num 1 1)))))
theorem wind_lays : Lays L a g windCx winds (fun _ => 0) Wind := by
  refine ⟨fun i => ?_, ⟨(gp_id.then gp_fst).gp fun _ => (by decide : 3 ≤ 13), by decide⟩, fun t => (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => Nat.le_add_right ..⟩
  match i with
  | 0 => exact ((gp_id.then gp_fst).into fun _ => Reg.num).gp fun _ => (by decide : 3 ≤ 13)
  | 1 => exact ((gp_snd.then gp_id).then gp_fst).gp fun _ => (by decide : 5 ≤ 13)
  | 2 => exact ((gp_snd.then (gp_snd.then gp_id)).then gp_fst).gp fun _ => (by decide : 7 ≤ 13)
  | 3 => exact ((gp_snd.then (gp_snd.then (gp_snd.then gp_id))).then gp_fst).gp fun _ => (by decide : 9 ≤ 13)
  | 4 => exact ((gp_snd.then (gp_snd.then (gp_snd.then (gp_snd.then gp_id)))).then gp_fst).gp fun _ => (by decide : 11 ≤ 13)
  | 5 => exact (gp_snd.then (gp_snd.then (gp_snd.then (gp_snd.then (gp_snd.then gp_id))))).gp fun _ => (by decide : 11 ≤ 13)
  | i + 6 => exact (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => (by decide : 1 ≤ 13)
theorem gp_reg {P : Shape → Prop} {c : Code} (h : Gp L a g c P (Str w) 7) : Gp L a g (by' .low (by' .add c 0) 1) P (Reg 1 1) (w / 2 ^ 62 + 24) := by
  have x : Lp L a g (.op .add) (Nd (Str w) (Is 0)) (Reg 1 (w + 1)) _ _ := (Lp.of (Q := fun _ => True) (lz_addKn (X := Ab.nat w 0) (i := 0))
    (fun t q => ⟨q.1, by rw [show t.left = _ from q.2.1]; exact ⟨le_rfl, rfl, rfl⟩, q.2.2⟩) fun _ _ _ _ _ => trivial).narrow fun t y q e => by
      rw [lay_wired q (.inl (by rw [show t.left = _ from q.2.1]; rfl)), show t.left = _ from q.2.1, show t.right = _ from q.2.2] at e; cases e
      exact reg_bits' (k := max w 0 + 1) (by omega) (by omega) (by omega)
  refine (((((h.pair lp_num).comp x).pair lp_num).comp (by_reg .low (min · 1) (l' := 1) (w' := 1) (fun _ _ e => by cases e; rfl) (fun _ _ _ _ => by omega)
    ((Lp.opBy (s := 0) (lz_low (k := 1))).from fun _ => nd_reg)))).gp fun d => ?_
  simp only [two_fst, addF, Nat.size_zero, Nat.size_one]
  have := Ans.cut_lev (lowIf (d.cut (min (w + 1) 1 + 1)) (d.cut (min (w + 1) 1 + 1))) (max w 0 + 1)
  have := Ans.lev_lowIf (d.cut (min (w + 1) 1 + 1)) (d.cut (min (w + 1) 1 + 1)) (max w 0 + 1)
  have := cut_most d (min (w + 1) 1 + 1)
  unfold Ans.skip at *; split_ifs at * <;> omega
section
variable {P : Shape → Prop} {c c' : Code} {k m m' p q s : ℕ}
theorem str_shr (h : Gp L a g c P (Str w) m) (hk : k < 2 ^ 20) : Gp L a g (by' .shr c k) P (Num (w - k) 0) (m + 25 + w / 2 ^ 62) :=
  have := sz hk; ((gp_onStr h gt_shrBy).into fun _ y => y.mono le_rfl (by omega)).gp fun _ => by omega
theorem str_low (h : Gp L a g c P (Str w) m) (hk : k < 2 ^ 20) : Gp L a g (by' .low c k) P (Num k 0) (m + 25 + w / 2 ^ 62) :=
  have := sz hk; ((gp_onStr h gt_lowBy).into fun _ y => y.mono (min_le_right ..) (by omega)).gp fun _ => by omega
theorem num_low (h : Gp L a g c P (Num p 0) m) (hk : k < 2 ^ 20) (hp : p ≤ w) : Gp L a g (by' .low c k) P (Num (min p k) 0) (m + 25 + w / 2 ^ 62) :=
  have := sz hk; ((gp_by h gt_lowBy).into fun _ y => y.mono le_rfl (by omega)).gp fun _ => by omega
theorem num_sub (h : Gp L a g c P (Num p 0) m) (h' : Gp L a g c' P (Num q s) m') (hp : p ≤ w) (hq : q ≤ w + 65) :
    Gp L a g (ap .sub c c') P (Num p 0) (m + m' + p + q + s + 4 + w / 2 ^ 62) := (gp_op h h' gt_sub).gp fun _ => by omega
theorem lit_num (h : k.size ≤ s) : Gp L a g (.num k) P (Num s s) 1 := gp_num.into fun _ => is_num h
end
theorem gp_len : Gp L a g lenC (In 1 w V) (Num (w.size - 3) 0) (w + 4 * w.size + 190 + 5 * (w / 2 ^ 62)) := by
  have := size_self w
  have l0 : Gp L a g (by' .bits strC 0) (In 1 w V) (Num w.size 0) (w + 10 + w / 2 ^ 62) :=
    (gp_onStr gp_str (gt_bits (Y := kn (num 0)))).gp fun _ => by simp only [Nat.size_zero]; omega
  have l1 := num_sub (w := w) l0 (lit_num (k := 1) (s := 1) le_rfl) this (by omega)
  have l2 : Gp L a g (by' .shr _ 3) _ (Num (w.size - 3) 0) (w + w.size + 30 + 3 * (w / 2 ^ 62)) :=
    (gp_by l1 gt_shrBy).gp fun _ => by have : Nat.size 3 = 2 := by decide +kernel
                                       omega
  exact (l2.then (num_sub (w := w) gp_id (num_sub (w := w) gp_id (lit_num (k := 2 ^ 64) (s := 65) Nat.size_pow.le) (by omega) (by omega)) (by omega) (by omega))).gp
    fun _ => by omega
theorem gp_strS {X} : Gp L a g strS (Nd X (In 1 w V)) (Str w) 7 := gp_snd.then gp_str
theorem gp_amount {t : ℕ} (ht : t < 500000) : Gp L a g (amountC t) (Nd (Num (w.size - 3) 0) (In 1 w V)) (Num (w.size - 3 + 3) 3) (700 + 5 * w.size + 9 * (w / 2 ^ 62)) := by
  have := size_self w
  have t1 : (144 + t).size ≤ 19 := Nat.size_le.2 (by omega)
  have x1 := ((str_low (gp_strS (L := L) (a := a) (g := g) (w := w) (V := V) (X := Num (w.size - 3) 0)) (k := 208) (by decide)).with
    (lit_num (k := spell "rime/masked-65/session") (s := 208) (by decide +kernel))).then (gp_eq (by decide))
  have x2 := num_sub (w := w) (gp_fst (L := L) (a := a) (g := g) (P := Num (w.size - 3) 0) (Q := In 1 w V)) (lit_num t1) (by omega) (by omega)
  have x3 := num_sub (w := w) gp_fst (num_sub (w := w) gp_fst ((num_low (k := 64) (str_shr (gp_strS (L := L) (a := a) (g := g) (w := w) (V := V)
    (X := Num (w.size - 3) 0)) (k := 1168) (by decide)) (by decide) (Nat.sub_le ..)).into fun _ y => y.mono (min_le_right ..) le_rfl) (by omega) (by omega)) (by omega) (by omega)
  have x4 := ((lp_ite x1 x2 x3).into (Q' := Num (w.size - 3) 0) fun _ y => y.mono (by omega) (by simp)).gp (n := 680 + 5 * w.size + 8 * (w / 2 ^ 62)) fun d => by
    have := cut_most d (max (w.size - 3) (w.size - 3) + 1); omega
  exact (gp_by x4 gt_shlBy).gp fun _ => by have : Nat.size 3 = 2 := by decide +kernel
                                           omega
theorem gp_images (r : x.ρ ∈ Rime.rows) {X} : Gp L a g (imagesC x) (Nd X (In 1 w V)) (Num 1 1) (140 + 4 * (w / 2 ^ 62) + if w < pubBits x.ρ then 0 else 2250000) := by
  obtain ⟨o, f1, f2⟩ := row_facts r
  have : pubStart x + pubImages x < 2 ^ 16 := o.pub
  have G := num_low (k := 1) (str_shr (gp_strS (L := L) (a := a) (g := g) (w := w) (V := V) (X := X)) (k := 8 * (pubStart x + pubImages x)) (by omega)) (by decide) (Nat.sub_le ..)
  rw [pub_bits]; split_ifs with c
  · rw [show min (w - 8 * (pubStart x + pubImages x)) 1 = 0 by omega] at G
    exact ((lp_no G gp_zero).into fun _ y => y.mono (by omega) (by omega)).gp fun _ => by omega
  · have u : underU 14 ≤ 2249000 := by decide +kernel
    have I := ((num_low (k := 8 * pubImages x) (str_shr (gp_strS (L := L) (a := a) (g := g) (w := w) (V := V) (X := X)) (k := 8 * pubStart x) (by omega)) (by omega)
      (Nat.sub_le ..)).into (Q' := Num (23 * 2 ^ 14) 0) fun _ y => y.mono (by omega) le_rfl).then (gp_under 14 le_rfl)
    generalize underU 14 = U at *
    exact ((lp_ite G I gp_zero).into fun _ y => y.mono le_rfl (by simp)).gp fun d => by have := cut_most d (max 1 0 + 1); omega
theorem gp_window {t : ℕ} (ht : t < 500000) : Gp L a g (by' .low (ap .shr (by' .shr strS 1152) (amountC t)) 3200) (Nd (Num (w.size - 3) 0) (In 1 w V)) (Num 3200 0)
    (w * w.size + w + 800 + 6 * w.size + 12 * (w / 2 ^ 62)) := by
  have := size_self w
  have m : (w - 1152) * (w.size - 3 + 3 + 1) ≤ w * w.size + w := by
    by_cases c : w ≤ 1152
    · rw [Nat.sub_eq_zero_of_le c, Nat.zero_mul]; exact Nat.zero_le _
    · have : 10 < w.size := Nat.lt_size.2 (by omega)
      rw [show w.size - 3 + 3 + 1 = w.size + 1 by omega, ← Nat.mul_succ]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have x := (gp_op (str_shr (gp_strS (L := L) (a := a) (g := g) (w := w) (V := V)) (k := 1152) (by decide)) (gp_amount ht) gt_shr).gp
    (n := w * w.size + w + 760 + 6 * w.size + 11 * (w / 2 ^ 62)) fun _ => by omega
  exact ((num_low (k := 3200) x (by decide) (Nat.sub_le ..)).into fun _ y => y.mono (min_le_right ..) le_rfl).gp fun _ => by omega
theorem typed_lay (r : x.ρ ∈ Rime.rows) :
    Gp L a g (typedC x) (In 1 w V) (Num 1 1) (57200 + 3 * w + w * w.size + if w < pubBits x.ρ then 0 else 2250000) := by
  have o := (row_facts r).1
  have q := Library.Programs.Ans.small_size w; have := size_self w
  have W : Gp L a g (windC x) (Nd (Num (w.size - 3) 0) (In 1 w V)) Wind _ := (gp_reg gp_strS).with ((str_low gp_strS (by decide)).with
    (((num_low (w := w) gp_fst (by decide) (by omega)).into fun _ y => y.mono (min_le_right ..) le_rfl).with ((str_low gp_strS (by decide)).with
      ((gp_window o.tail).with (gp_images r)))))
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := typed_counts (rowOf x)
  have e := (typedX (rowOf x)).lay (Γ := 0) (wind_lays (L := L) (a := a) (g := g)) (typed_ok o) c3
  rw [c1, c2, c5, reads_zero] at e
  exact (((gp_len.with gp_id).then W).then e).gp fun _ => by omega
end
end Rime.Counted.Answers
