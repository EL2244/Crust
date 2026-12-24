import Rime.Counted.Kept.Proof.Shake.Code
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Kept
open Cost.Val Rime.Counted Rime.Counted.Answers Cost.Circuit.Lazy Cost.Circuit.Shape
open Cost.Circuit
variable {L : Lent} {a g i j k l m n r s w q u u' : ℕ} {P Q S V : Shape → Prop} {b c c' feed test : Code} {o : Op} {up sis : Bool}

theorem gp_two : Gp L a g (.op o) (Nd (Answers.Is i) (Answers.Is j)) (· = known (o.run (num i) (num j)).1) ((o.run (num i) (num j)).2 + 1) := fun t u => by
  have e1 : t.left.value = some (num i) := by rw [show t.left = _ from u.2.1]; rfl
  have e2 : t.right.value = some (num j) := by rw [show t.right = _ from u.2.2]; rfl
  unfold lay; split
  · exact u.1.elim
  · rename_i a1 a2; cases e1.symm.trans a1; cases e2.symm.trans a2; exact fine_laid rfl (fun _ => le_rfl) fun _ _ _ _ v => nomatch v
  · rename_i a1; exact (a1 _ _ e1 e2).elim
theorem gp_known (h : Gp L a g c P (Answers.Is i) m) (h' : Gp L a g c' P (Answers.Is j) n) (e : (o.run (num i) (num j)).1 = num k) (e' : (o.run (num i) (num j)).2 ≤ l) :
    Gp L a g (ap o c c') P (Answers.Is k) (m + n + l + 3) := (((h.with h').then gp_two).into fun _ y => y.trans (congrArg known e)).gp fun _ => by omega
theorem gp_if (B : Gp L a g b P (Answers.Is i) m) (h : i ≠ 0 → Gp L a g c P Q n) (h' : i = 0 → Gp L a g c' P Q n) : Gp L a g (.ite b c c') P Q (m + n + 1) := by
  by_cases z : i = 0
  · subst z; exact lp_no (B.into (Q' := Answers.Num 0 0) fun _ e => e ▸ num_zero) (h' rfl)
  · intro t p
    obtain ⟨y, k1, k2, k3⟩ := h z t p; obtain ⟨z, e1, e2, e3⟩ := B t p
    rw [lay_then e1 (by rw [show z.out = _ from e2]; nofun) (by rw [show z.out = _ from e2]; exact fun e => ‹¬ i = 0› (num.inj (Option.some.inj e))) k1]
    have : _ ≤ m := (e3 _ _ (none_le .none)).1
    exact fine_laid k2 (fun D => by have : _ ≤ n := (k3 _ _ (none_le D)).1; omega) fun d D e _ _ => ⟨by have : _ ≤ n := (k3 _ _ e).1; omega, (k3 _ _ e).2⟩
def Sp (P Q : Shape → Prop) (t : Shape) : Prop := (t = known (num 0) ∧ P t ∧ Q t) ∨ Nd P Q t
theorem sp_fst : Gp L a g .fst (Sp P Q) P 1 := fun t p => p.elim
  (fun ⟨e, h, _⟩ => by subst e; exact fine_laid h (fun _ => le_rfl) fun _ _ _ _ v => nomatch v) (gp_fst t)
theorem sp_snd : Gp L a g .snd (Sp P Q) Q 1 := fun t p => p.elim
  (fun ⟨e, _, h⟩ => by subst e; exact fine_laid h (fun _ => le_rfl) fun _ _ _ _ v => nomatch v) (gp_snd t)
theorem blocks_le : 3 ≤ blocks up ∧ blocks up ≤ 7 := by cases up <;> decide
theorem size_mul {x y : ℕ} (h : y < 2 ^ k) : (x * y).size ≤ x.size + k := Nat.size_le.2 (by
  rw [pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self x) h)

def Firsts (up : Bool) (m : ℕ) (t : Shape) : Prop := Answers.Num (min (1088 * m + 1) (1088 * blocks up)) 0 t ∧ (blocks up ≤ m → Reg 1 (1088 * blocks up) t)
theorem gp_head (h1 : 1 ≤ k) (h2 : k ≤ 1088) : Gp L a g (headC up) (Nd (Nd (Answers.Is m) (Reg k k)) (Firsts up m)) (Reg 1 (min (1088 * m + k + 1) (1088 * blocks up)))
    (m.size + 120 + if m < blocks up then 2176 * m + k else 0) := by
  have bl := blocks_le (up := up)
  have s1 : (blocks up - 1).size ≤ 3 := Nat.size_le.2 (by omega)
  have M : Gp L a g (.comp .fst .fst) (Nd (Nd (Answers.Is m) (Reg k k)) (Firsts up m)) (Answers.Is m) 3 := gp_fst.then gp_fst
  refine (gp_if (n := 105 + if m < blocks up then 2176 * m + k else 0) (gp_known (o := .sub) M (gp_num (i := blocks up - 1)) rfl (l := m.size + 4) (by simp only [Op.run, Val.nat]; omega))
    (fun c => ?_) fun c => ?_).gp fun _ => by omega
  · simp only [Val.nat] at c
    exact (gp_snd.into fun _ y => by rw [min_eq_right (by omega)]; exact y.2 (by omega)).gp fun _ => by omega
  simp only [Val.nat] at c
  have s2 : m.size ≤ 3 := Nat.size_le.2 (by omega)
  have s3 : (m * 1088).size ≤ 13 := Nat.size_le.2 (by omega)
  have s4 : (1088 * blocks up).size ≤ 13 := Nat.size_le.2 (by omega)
  have x1 := gp_known (o := .mul) M (gp_num (i := 1088)) rfl (l := 48) (by
    have : Nat.size 1088 = 11 := by decide +kernel
    simp only [Op.run, Val.nat, this]; omega)
  have y : Lp L a g (.op .shl) (Nd (Reg k k) (Answers.Is (m * 1088))) _ _ _ := .of Library.Tables.Ans.lz_shlReg
    (fun _ u => ⟨u.1, let ⟨j, j1, j2, j3⟩ := u.2.1; ⟨j, j1.1, j2, j3⟩, u.2.2⟩) fun _ _ _ e => op_num e nofun nofun
  have x2 := ((gp_fst.then gp_snd).with x1).then ((by_reg .shl (· + m * 1088) (l' := 1) (w' := k + m * 1088) (fun _ _ e => by cases e; rfl)
    (fun _ _ _ _ => by omega) y).gp (n := 14) fun _ => by omega)
  have x3 := ((gp_snd.into fun _ y => y.1).with x2).then (add_reg ((gp_add (s' := 0) (by omega)).from fun _ u => u.mono (fun _ => id) fun _ => Reg.num))
  refine ((x3.with gp_num).then (by_reg .low (min · (1088 * blocks up)) (fun _ _ e => by cases e; rfl) (fun _ _ _ _ => by omega)
    ((Lp.opBy (s := 0) (.of (gt_lowBy (i := 1088 * blocks up)))).from fun _ => nd_reg))).gp fun _ => ?_
  rw [if_pos (by omega)]; omega
theorem gp_step (F : Gp L a g feed (Nd (Nd (Answers.Is m) (Reg 1088 1088)) (Nd (Reg 1 (1088 * blocks up)) P)) P n) :
    Gp L a g (.comp (.pair (.comp .fst .snd) feed) (.pair .fst (.pair (.comp (headC up) (.pair .fst (.comp .fst .snd))) (.comp .snd .snd))))
      (Nd (Nd (Answers.Is m) (Reg 1088 1088)) (Sp (Firsts up m) P)) (Sp (Firsts up (m + 1)) P) (n + m.size + 2176 * blocks up - 950) := by
  have bl := blocks_le (up := up)
  have h := (gp_fst.with ((gp_snd (P := Nd (Answers.Is m) (Reg 1088 1088))).then (sp_fst (Q := P)))).then (gp_head (L := L) (a := a) (g := g) (up := up) (m := m) (by decide) le_rfl)
  refine (((gp_fst.with (h.with (gp_snd.then sp_snd))).then ((gp_snd.then gp_fst).with (F.from fun _ y => y.mono (fun _ => id) fun _ y => y.mono
    (fun _ ⟨k, a, b, c⟩ => ⟨k, a, b.trans (min_le_right ..), c⟩) fun _ => id))).into fun _ y => .inr (y.mono (fun _ y => ⟨(Reg.num y).mono (by omega) le_rfl,
      fun _ => let ⟨k, a, b, c⟩ := y; ⟨k, a, b.trans (min_le_right ..), c⟩⟩) fun _ => id)).gp fun _ => by split_ifs <;> omega
theorem carry_whole {t} (h : ∀ t, P t → t.whole ≤ q) (e : Sp (Firsts up m) P t) : t.whole ≤ q + 1088 * blocks up + 7 := by
  rcases e with ⟨-, -, e⟩ | e
  · have := h t e; omega
  · have := e.whole.1; have := h _ e.2.2; have := e.2.1.1.whole.1; have := blocks_le (up := up); omega

theorem cut_facts (h : 2 ≤ n ∧ n ≤ 5) : 208 ≤ cutBytes n ∧ cutBytes n ≤ 356 ∧ Answers.cutAt n = 8 * cutBytes n + 1 := by
  obtain ⟨h1, h2⟩ := h; interval_cases n <;> decide
theorem gp_flags (h : 2 ≤ n ∧ n ≤ 5) (hr : r < 136) : Gp L a g (flagsC n up) (Nd (Answers.Is m) (Answers.Is r))
    (Nd (Answers.Is (readBits n up (136 * m + r))) (Answers.Is (setBit up (136 * m + r)))) (13 * m.size + 200) := by
  have c := cut_facts h
  have s : Nat.size 136 = 8 ∧ Nat.size 832 = 10 ∧ Nat.size 8 = 4 := by decide +kernel
  have s1 : (cutBytes n).size ≤ 9 := Nat.size_le.2 (by omega)
  have s2 : r.size ≤ 8 := Nat.size_le.2 (by omega)
  have s3 := size_mul (x := m) (y := 136) (k := 8) (by decide)
  have len := gp_known (o := .add) (gp_known (o := .mul) (gp_fst (L := L) (a := a) (g := g) (P := Answers.Is m) (Q := Answers.Is r)) (gp_num (i := 136)) rfl (l := 9 * m.size + 9)
    (by simp only [Op.run, Val.nat, s]; omega)) gp_snd (k := 136 * m + r) (by rw [Nat.mul_comm]; rfl) (l := m.size + 17) (by simp only [Op.run, Val.nat]; omega)
  have s4 : (136 * m + r).size ≤ m.size + 9 := by have := sum_size s3 s2; rw [Nat.mul_comm]; omega
  generalize 136 * m + r = l at *
  have set : Gp L a g (setC up) (Answers.Is l) (Answers.Is (setBit up l)) (m.size + 26) := by
    unfold setC setBit; cases up
    · exact gp_num.gp fun _ => by omega
    · exact (gp_known gp_id gp_num (by simp [Op.run]) (l := m.size + 21) (by simp only [Op.run, Val.size, s]; omega)).gp fun _ => by omega
  have need := gp_if (Q := Answers.Is (if l ≤ cutBytes n ∨ up ∧ l = 832 then 1 else 0)) (gp_known (o := .sub) (gp_id (P := Answers.Is l)) (gp_num (i := cutBytes n)) rfl (l := m.size + 19)
    (by simp only [Op.run, Val.nat]; omega)) (fun c => set.into fun _ y => by
      simp only [Val.nat] at c; simpa only [setBit, show ¬ l ≤ cutBytes n by omega, false_or] using y)
    fun c => (gp_num.into fun _ y => by simp only [Val.nat] at c; rwa [if_pos (.inl (by omega))]).gp (n := m.size + 26) fun _ => by omega
  refine (len.then ((gp_if (n := 85) need (fun c => ?_) fun c => ?_).with set)).gp fun _ => by omega
  · have c : l ≤ cutBytes n ∨ up ∧ l = 832 := by by_contra z; exact c (if_neg z)
    have s5 : l.size ≤ 10 := Nat.size_le.2 (by omega)
    have s6 : (l * 8).size ≤ 13 := Nat.size_le.2 (by omega)
    exact (gp_known (gp_known (o := .mul) gp_id gp_num rfl (l := 55) (by simp only [Op.run, Val.nat, s]; omega)) gp_num
      (by rw [readBits, if_pos c, Nat.mul_comm]; rfl) (l := 15) (by simp only [Op.run, Val.nat, Nat.size_one]; omega)).gp fun _ => by omega
  · exact (gp_num.into fun _ y => by rwa [readBits, if_neg fun z => by rw [if_pos z] at c; cases c]).gp fun _ => by omega
def Got (sis : Bool) (t : Shape) : Prop := Answers.Num 7616 0 t ∧ (sis → Reg 1 7616 t)
abbrev Last (m r : ℕ) := Nd (Nd (Answers.Is m) (Answers.Is r)) (Reg (8 * r + 1) (8 * r + 1))
abbrev Mid (n : ℕ) (up sis : Bool) (m r : ℕ) (P V : Shape → Prop) :=
  Nd (Nd (Answers.Is (readBits n up (136 * m + r))) (Answers.Is (setBit up (136 * m + r)))) (Nd (Nd (Last m r) (Nd (Got sis) P)) V)
def sumUnits (n : ℕ) (up sis : Bool) (m r : ℕ) : ℕ := if (sis ∨ readBits n up (136 * m + r) ≠ 0) ∧ m < blocks up then 2176 * m else 0
theorem gp_mid (h : 2 ≤ n ∧ n ≤ 5) (hr : r < 136) : Gp L a g (midC n up sis) (Nd (Last m r) (Nd (Sp (Firsts up m) P) V)) (Mid n up sis m r P V)
    (14 * m.size + 8 * r + 375 + sumUnits n up sis m r) := by
  have bl := blocks_le (up := up)
  have F := ((gp_fst.then gp_fst).then (gp_flags (L := L) (a := a) (g := g) (up := up) (m := m) h hr)).with (gp_id (P := Nd (Last m r) (Nd (Sp (Firsts up m) P) V)))
  have H := ((gp_snd (P := Nd (Answers.Is (readBits n up (136 * m + r))) (Answers.Is (setBit up (136 * m + r)))) (Q := Nd (Last m r) (Nd (Sp (Firsts up m) P) V))).then
    ((((gp_fst.then gp_fst).then gp_fst).with (gp_fst.then gp_snd)).with ((gp_snd.then gp_fst).then sp_fst))).then
    (gp_head (L := L) (a := a) (g := g) (up := up) (m := m) (k := 8 * r + 1) (by omega) (by omega))
  have G := gp_if (b := if sis then .num 1 else .comp .fst .fst) (i := if sis then 1 else readBits n up (136 * m + r)) (m := 3) (Q := Got sis) (c' := .num 0)
    (n := m.size + 8 * r + 140 + sumUnits n up sis m r) (by cases sis; exacts [gp_fst.then gp_fst, gp_num.gp fun _ => by omega])
    (fun c => (H.into fun _ ⟨k, a, b, e⟩ => ⟨Reg.num ⟨k, a, by omega, e⟩, fun _ => ⟨k, a, by omega, e⟩⟩).gp fun _ => by
      have : sis ∨ readBits n up (136 * m + r) ≠ 0 := by cases sis; exacts [.inr c, .inl rfl]
      simp only [sumUnits, this, true_and]; split_ifs <;> omega)
    fun c => (gp_num.into fun _ y => ⟨y ▸ num_zero, fun z => by rw [if_pos z] at c; cases c⟩).gp fun _ => by omega
  exact (F.then (gp_fst.with (((gp_snd.then gp_fst).with (G.with (gp_snd.then ((gp_snd.then gp_fst).then sp_snd)))).with
    (gp_snd.then (gp_snd.then gp_snd))))).gp fun _ => by omega
theorem gp_part : Gp L a g partC (Mid n up sis m r P V) (Reg (8 * r + 1) (8 * r + 1)) 7 := (gp_snd.then gp_fst).then (gp_fst.then gp_snd)
theorem str_of {t} (h : Reg w w t) : Str w t := by obtain ⟨k, h1, h2, rfl⟩ := h; rw [show k = w by omega]; rfl
theorem gp_front {Y} (h : 2 ≤ n ∧ n ≤ 5) (hY : readBits n up (136 * m + r) ≤ Y) (T : Gp L a g (if sis then test else .num 0) (Nd (Last m r) (Nd (Got sis) P)) (Answers.Num 1 1) k) :
    Gp L a g (frontC sis test) (Mid n up sis m r P V) (Nd (Answers.Num Y 0) (Nd (Answers.Num 1 1) (In (setBit up (136 * m + r)) (8 * r + 1) V))) (k + 55) := by
  have s : (readBits n up (136 * m + r)).size ≤ 13 := Nat.size_le.2 (by have := cut_facts h; unfold readBits; split_ifs <;> omega)
  have y := (((((gp_snd.then gp_fst).then (gp_snd.then gp_fst)).into fun _ y => y.1).with ((gp_fst (L := L) (a := a) (g := g)
    (Q := Nd (Nd (Last m r) (Nd (Got sis) P)) V)).then (gp_fst (Q := Answers.Is (setBit up (136 * m + r)))))).then (Lp.opBy (.of (gt_lowBy (i := readBits n up (136 * m + r)))))).into
      (Q' := Answers.Num Y 0) fun _ y => y.mono (by omega) (by omega)
  exact (y.with (((gp_snd.then gp_fst).then T).with ((gp_num.with ((gp_fst.then gp_snd).with (gp_part.into fun _ => str_of))).with
    (gp_snd.then gp_snd)))).gp fun _ => by omega
end Rime.Counted.Kept
