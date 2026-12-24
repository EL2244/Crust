import Rime.Counted.Kept.Proof.Typed.Gate
open Cost Rime.Counted.Answers
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 4000
namespace Rime.Counted.Kept.Typed
open Classical Cost.Val Rime.Counted Rime.Counted.Answers Cost.Circuit.Lazy
open Cost.Circuit
variable {L : Lent} {a g : ℕ} {k m r : ℕ} {x : Caps}

theorem close_lay (hk : k < 500000) : Gp L a g (closeC k) Full (Nd (Answers.Num 3200 0) (Answers.Num 1 1)) 372 := by
  have s := sizes.2.2.2.1
  have t := (((gp_snd (L := L) (a := a) (g := g) (P := Answers.Num 144 0) (Q := Nd (Answers.Num 64 0) (Nd (Answers.Num 1 1) (Answers.Num 22 0)))).then gp_fst).with (lit_num (show k.size ≤ 19 from Nat.size_le.2 (by omega)))).then (gp_eq (by omega))
  have u := choose t gp_fst (lift_by (cut_shr gp_fst gp_num s.le (by omega) (w := 80) le_rfl) (k := 64) (by omega) (by omega)) (by omega)
  exact ((u.into fun _ y => y.mono (by omega) le_rfl).with (choose ((gp_snd.then gp_snd).then gp_fst) nought (lit_num Nat.size_one.le) (by omega))).gp fun _ => by omega
abbrev EndIn (m r : ℕ) : Shape → Prop := Nd (Nd (Nd (Answers.Is m) (Answers.Is r)) (Reg (8 * r + 1) (8 * r + 1))) (Nd (Reg 1 7616) Carry)
theorem length_lay (hr : r < 136) : Gp L a g lengthC (EndIn m r) (Answers.Num 65 65) (152 + 13 * m.size) := by
  have z : (m * 136).size ≤ m.size + 8 := mul_size le_rfl sizes.2.2.2.2.1.le
  have r8 : r.size ≤ 8 := Nat.size_le.2 (by omega)
  have z' : (m * 136 + r).size ≤ m.size + 9 := (sum_size z r8).trans (by omega)
  have u := known_add (L := L) (a := a) (g := g) (P := EndIn m r) (known_mul ((gp_fst.then gp_fst).then gp_fst) gp_num le_rfl sizes.2.2.2.2.1.le)
    ((gp_fst.then gp_fst).then gp_snd) z r8
  exact ((u.then (known_sub gp_id (known_sub gp_id (gp_num (i := 2 ^ 64)) z' Nat.size_pow.le) z' (less_size (Nat.sub_le ..) z'))).into
    fun _ => is_num (Nat.size_le.2 (by omega))).gp fun _ => by omega
theorem short_lay (hr : r < 136) : Gp L a g shortC (EndIn m r) (Answers.Is ((m % 2 ^ 8 * 136 + r) % 2 ^ 11)) (158 + m.size) := by
  have s : Nat.size 8 = 4 ∧ Nat.size 11 = 4 := by decide +kernel
  have u : Gp L a g (by' .low _ 8) (EndIn m r) (Answers.Is (m % 2 ^ 8)) _ :=
    on_known ((gp_fst.then gp_fst).then gp_fst) gp_num rfl (n := m.size + 5) (by simp only [Op.run, Val.nat]; omega)
  have v := known_add (known_mul u gp_num (p := 8) (Nat.size_le.2 (by omega)) sizes.2.2.2.2.1.le) ((gp_fst.then gp_fst).then gp_snd) (p := 16) (q := 8)
    (Nat.size_le.2 (by omega)) (Nat.size_le.2 (by omega))
  have z : (m % 2 ^ 8 * 136 + r).size ≤ 16 := Nat.size_le.2 (by omega)
  exact (on_known v gp_num rfl (n := 21) (by simp only [Op.run, Val.nat]; omega)).gp fun _ => by omega
theorem test_lay (h : x.ρ ∈ Rime.rows) (o : (rowT x).Ok) (hr : r < 136) : Gp L a g (testT x) (EndIn m r) (Answers.Num 1 1) (45200 + 41 * m.size) := by
  obtain ⟨s1, -, -, -, -, -, -, -, -, -, -, -, s2, s3, -⟩ := sizes
  have H : Gp L a g headI (EndIn m r) (Reg 1 7616) 3 := gp_snd.then gp_fst
  have H' := H.into fun _ => Reg.num (s := 0)
  have z : Gp L a g (by' .low headI 1) (EndIn m r) (Reg 1 1) _ := (H.with gp_num).then (by_reg .low (min · 1) (fun _ _ e => by cases e; rfl)
    (fun _ _ _ _ => by omega) ((Lp.opBy (s := 0) (.of (gt_lowBy (i := 1)))).from fun _ => nd_reg))
  have n := cut_low ((gp_live (length_lay hr) H (by omega) (by omega)).into fun _ => Reg.num (s := 0)) gp_num s3.le (by omega) (min_le_right ..)
  have f := (((((gp_fst.then gp_fst).then gp_fst).with (((gp_fst.then gp_snd).into fun _ => Reg.num (s := 0)).into fun _ y => y.mono (show 8 * r + 1 ≤ 1088 by omega) le_rfl)).with
    (gp_snd (L := L) (a := a) (g := g) (P := Nd (Nd (Answers.Is m) (Answers.Is r)) (Reg (8 * r + 1) (8 * r + 1))))).then (feed_lay h)).then (close_lay (row_facts h).1.wraps)
  have W : Gp L a g _ (EndIn m r) Wind _ := z.with ((cut_low H' gp_num s2.le (by omega) (min_le_right ..)).with (n.with
    ((cut_low H' gp_num s1.le (by omega) (min_le_right ..)).with f)))
  have l := Nat.mod_lt (m % 2 ^ 8 * 136 + r) (Nat.two_pow_pos 11)
  have S := short_lay (L := L) (a := a) (g := g) (m := m) hr
  generalize (m % 2 ^ 8 * 136 + r) % 2 ^ 11 = j at l S
  obtain ⟨c1, c2, c3, c4, c5⟩ := gated_counts (rowT x) (l := if j ∈ lengths then j else 0) (by split_ifs with c; exacts [c, lengths_small.1])
  have e := (gatedX (rowT x)).lay (Γ := 0) (gate_lays (L := L) (a := a) (g := g) l) (gated_ok o) c3
  rw [c1, c2, c5, reads_zero] at e
  exact ((S.with W).then e).gp fun _ => by simp only [Nat.size_one]; omega
end Rime.Counted.Kept.Typed
