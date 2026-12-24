import Rime.Counted.Kept.Proof.Lib
import Rime.Counted.Kept.Proof.Shake.Front
import Rime.Counted.Kept.Proof.Shake.Same
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 8000
namespace Rime.Counted.Kept
open Classical Cost.Val Rime.Counted Rime.Counted.Answers Rime.Counted.Kept.Library.Sound
open Common (Bytes)
open Cost.Kept (Table value)
open Cost.Data (code)
variable {E : Library} {w w' : Table} {c d feed test : Code} {v s K : Val} {u y k m r n l : ℕ} {up sis : Bool}

def firsts (up : Bool) (u m : ℕ) : ℕ := u % 2 ^ (1088 * min m (blocks up))
theorem value_head {b : ℕ} (h : m < blocks up → b = u / 2 ^ (1088 * m) % 2 ^ 1088) :
    value E w (headC up) (pair (pair (num m) (num b)) (num (firsts up u m))) = some (num (firsts up u (m + 1))) := by
  have := blocks_le (up := up)
  simp only [headC, value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, Op.run,
    Val.fst, Val.snd, Val.nat, num.injEq, firsts]
  split_ifs with c
  · rw [h (by omega), min_eq_left (by omega), min_eq_left (by omega), Nat.mul_comm m, Nat.mul_comm _ (2 ^ _), ← Nat.mod_mul, ← pow_add, ← Nat.mul_succ,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
def carry (up : Bool) (K : ℕ → ℕ → Val) (u : ℕ) : ℕ → Val | 0 => num 0 | m + 1 => pair (num (firsts up u (m + 1))) (K u (m + 1))
theorem carry_parts {K : ℕ → ℕ → Val} (h : ∀ u, K u 0 = num 0) : (carry up K u m).fst = num (firsts up u m) ∧ (carry up K u m).snd = K u m := by
  cases m; exacts [⟨by rw [firsts, Nat.zero_min, Nat.mul_zero, pow_zero, Nat.mod_one]; rfl, (h u).symm⟩, ⟨rfl, rfl⟩]
theorem value_step {K : ℕ → ℕ → Val} (h : ∀ u, K u 0 = num 0) (F : value E w (if sis then feed else .num 0)
      (pair (pair (num m) (num (u / 2 ^ (1088 * m) % 2 ^ 1088))) (pair (num (firsts up u (m + 1))) (K u m))) = some (K u (m + 1))) :
    value E w (shaStep up sis feed) (pair (pair (num m) (num (u / 2 ^ (1088 * m) % 2 ^ 1088))) (carry up K u m)) = some (carry up K u (m + 1)) := by
  simp only [shaStep, value_comp, value_pair, value_fst, value_snd, Option.bind_some, Option.map_some, fst_pair, snd_pair, carry_parts h,
    value_head (u := u) (b := u / 2 ^ (1088 * m) % 2 ^ 1088) fun _ => rfl, F]
  rfl

theorem value_flags : value E w (flagsC n up) (pair (num m) (num r)) = some (pair (num (readBits n up (136 * m + r))) (num (setBit up (136 * m + r)))) := by
  have set (l) : value E w (setC up) (num l) = some (num (setBit up l)) := by
    unfold setC setBit; cases up; · rfl
    simp only [if_true, value_comp, value_pair, value_id, value_num, value_op, Option.bind_some, Option.map_some, Op.run, fst_pair, snd_pair, num.injEq, true_and]
  simp only [flagsC, value_ite, value_comp, value_pair, value_id, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, Op.run,
    fst_pair, snd_pair, Val.nat, num.injEq, set, Nat.mul_comm m]
  generalize 136 * m + r = l
  unfold readBits
  by_cases c : l ≤ cutBytes n
  · simp [c, Nat.sub_eq_zero_of_le c, Nat.mul_comm]
  · rw [if_neg (by omega)]; unfold setBit; by_cases e : up ∧ l = 832 <;> simp [c, e, Nat.mul_comm]
theorem value_mid {K : ℕ → ℕ → Val} (h : ∀ u, K u 0 = num 0) (hu : u < 2 ^ (1088 * (m + 1))) :
    value E w (midC n up sis) (pair (pair (pair (num m) (num r)) (num (u / 2 ^ (1088 * m)))) (pair (carry up K u m) s)) =
      some (pair (pair (num (readBits n up (136 * m + r))) (num (setBit up (136 * m + r)))) (pair (pair (pair (pair (num m) (num r)) (num (u / 2 ^ (1088 * m))))
        (pair (num (if sis ∨ readBits n up (136 * m + r) ≠ 0 then firsts up u (m + 1) else 0)) (K u m))) s)) := by
  have e := value_head (E := E) (w := w) (up := up) (u := u) (m := m) (b := u / 2 ^ (1088 * m)) fun _ =>
    (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))).symm
  cases sis <;> simp only [midC, gotC, value_ite, value_comp, value_pair, value_id, value_fst, value_snd, value_num, Option.bind_some, Option.map_some,
    fst_pair, snd_pair, value_flags, carry_parts h, e, num.injEq, if_true, Bool.false_eq_true, if_false, one_ne_zero, true_or, false_or]
  by_cases c : readBits n up (136 * m + r) = 0 <;> simp only [c, if_true, if_false, ne_eq, not_true, not_false_iff, Option.bind_some, Option.map_some]

theorem value_short (e : value E w c v = some (num y)) : value E w (.ite (by' .shr c k) (.num 0) (by' .low c k)) v = some (num (Answers.short y k)) := by
  simp only [value_ite, value_comp, value_pair, value_num, value_op, e, Option.bind_some, Option.map_some, Op.run, fst_pair, snd_pair, Val.nat, num.injEq, Answers.short]
  split_ifs <;> rfl
theorem value_unset (e : value E w c v = some (num y)) (h : y / 2 ^ 6656 ≠ 1) : value E w (.ite (by' .eq (by' .shr c 6656) 1) d (.num 0)) v = some (num 0) := by
  simp only [value_ite, value_comp, value_pair, value_num, value_op, e, Option.bind_some, Option.map_some, Op.run, fst_pair, snd_pair, Val.nat, num.injEq, h, if_false, if_true]
theorem short_facts (h : u.size = 8 * l + 1) : (l ≤ 832 → Answers.short u 6657 = u) ∧ (k ≤ 8 * l → Answers.short (Answers.short u 6657) k = 0) ∧ (l ≠ 832 → Answers.short u 6657 / 2 ^ 6656 ≠ 1) := by
  have h1 : 2 ^ (8 * l) ≤ u := Nat.lt_size.1 (by omega)
  have h2 : u < 2 ^ (8 * l + 1) := Nat.size_le.1 h.le
  have z (k) : Answers.short 0 k = 0 := by simp [Answers.short]
  have lo (c : l ≤ 832) : Answers.short u 6657 = u := by
    have : u < 2 ^ 6657 := h2.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    rw [Answers.short, if_pos (Nat.div_eq_of_lt this), Nat.mod_eq_of_lt this]
  have up (k) (c : k ≤ 8 * l) : Answers.short u k = 0 := if_neg (Nat.div_pos ((Nat.pow_le_pow_right two_pos c).trans h1) (Nat.two_pow_pos _)).ne'
  refine ⟨lo, fun c => ?_, fun c => ?_⟩ <;> by_cases e : l ≤ 832
  · rw [lo e, up k c]
  · rw [up _ (by omega), z]
  · rw [lo e, Nat.div_eq_of_lt (h2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; nofun
  · rw [up _ (by omega), Nat.zero_div]; nofun
theorem blind_zero : ∀ n ∈ [2, 3, 4, 5], ∀ up sis, ∀ i < 50, i ≠ 33 → blindLine (((prog n up sis .zero).map Line.erase).tail.getD i off) := by decide +kernel
theorem blind_prog {P i} (h : 2 ≤ n ∧ n ≤ 5) (hi : i < 50) (h' : i ≠ 33) : blindLine ((prog n up sis P).tail.getD i off) := by
  have := blind_zero n (by simp only [List.mem_cons, List.not_mem_nil]; omega) up sis i hi h'
  rwa [← prog_erase (P := P) h, ← List.map_tail, show off = Line.erase off from rfl, List.getD_map, blind_erase] at this
theorem value_down : ∀ D v, value E w (Answers.down D) v = some (snd^[D] v)
  | 0, _ => rfl | D + 1, v => by rw [Answers.down, value_comp]; exact value_down D v.snd
abbrev Are (a b : Val) (x y : Val) : Prop := x = a ∧ y = b
theorem maps_ctrl {P z} (h : 2 ≤ n ∧ n ≤ 5) (hu : u.size = 8 * l + 1) (K : Maps E w' w Eq Eq (.keep 3) (.keep 3)) :
    let T := Tails (Are (num (if readBits n up l = 0 then 0 else u)) (num (Answers.short u 6657))) (Are (pair (num 0) (pair (num (setBit up l)) z)) (pair (num 0) (pair (num 1) (num u))))
    Maps E w' w T (Stacks T 51) (ctrlC n up sis P) (progC (cx up) 0 (prog n up sis P)) := by
  intro T
  have c := cut_facts h; have f := short_facts (k := Answers.cutAt n) hu
  have st {D a b} (q : Stacks T D a b) : value E w' ((X.st 1).code (cx up) D) a = some (num (if readBits n up l = 0 then 0 else u)) ∧
      value E w ((X.st 1).code (cx up) D) b = some (num (Answers.short u 6657)) := by
    have := maps_tail (E := E) (w' := w') (w := w) a b q
    simp only [X.code, value_comp, value_down] at this ⊢
    generalize snd^[D] a = a, snd^[D] b = b at this
    obtain ⟨_, _, _, _, rfl, rfl, -, _, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, -⟩ := Option.rel_some_some.1 this
    exact ⟨rfl, rfl⟩
  have live (e : readBits n up l ≠ 0) : Answers.short u 6657 = u := f.1 (by unfold readBits at e; split_ifs at e <;> omega)
  refine Maps.comp (S := Stacks T 1) (Maps.pair (.of fun a b q => ?_) maps_id) (maps_prog (prog n up sis P).tail 1 fun i hi => ?_)
  · have e := st (D := 0) q
    refine .trans ?_ (value_short e.2).symm
    obtain ⟨_, _, _, _, rfl, -, -, _, _, _, _, rfl, -, -, _, _, _, _, rfl, -, -, _, _, _, _, rfl, -, ⟨rfl, -⟩, -⟩ := q
    refine value_ite.trans (.trans (b := if num (setBit up l) = num 0 then _ else _) rfl ?_)
    split_ifs with z
    · refine (value_short e.1).trans ?_
      split_ifs with y
      · rw [f.2.1 (by unfold readBits at y; split_ifs at y; omega)]; simp [Answers.short]
      · rw [live y]
    · rw [f.2.1 (by unfold setBit at z; split_ifs at z; exacts [by omega, absurd rfl z])]; rfl
  by_cases e : i = 33; swap; · exact maps_line K _ (blind_prog h hi e)
  subst e
  cases up; · exact maps_num
  by_cases y : readBits n true l = 0
  · have z : l ≠ 832 := fun z => by rw [readBits, if_pos (.inr ⟨rfl, z⟩)] at y; cases y
    exact .of fun a b q => (value_unset (st q).1 (by rw [if_pos y, Nat.zero_div]; nofun)).trans (value_unset (st q).2 (f.2.2 z)).symm
  · exact maps_x _ (.inr fun _ _ q => by rw [q.1, q.2, if_neg y, live y])

theorem sha_link {P} {K : ℕ → ℕ → Val} {z : Bytes} (h : 2 ≤ n ∧ n ≤ 5) (h0 : ∀ u, K u 0 = num 0) (hr : r < 136) (hz : z.length = 136 * m + r)
    {want : ℕ} {test' : Code} (t₀ : value E w test' (pair (pair (num 0) (pair (num 1) (code z))) s) = some (num want))
    (t₁ : ∀ w H, (sis → H = firsts up (code z).nat (m + 1)) → value E w (if sis then test else .num 0)
      (pair (pair (pair (num m) (num r)) (num ((code z).nat / 2 ^ (1088 * m)))) (pair (num H) (K (code z).nat m))) = some (num want)) :
    value E (through 1 (code z).nat (1088 * m) w) (shaFin n up sis P test)
      (pair (pair (pair (num m) (num r)) (num ((code z).nat / 2 ^ (1088 * m)))) (pair (carry up K (code z).nat m) s)) =
      value E w (shaC n up sis P test') (pair (pair (num 0) (pair (num 1) (code z))) s) := by
  have lp := last_part (j := 1) (w := w) (m := m) (r := r) hz
  rw [show 8 * block 1 * m = 1088 * m from rfl] at lp
  have l1 := lp.2.2.1; have l2 := lp.2.2.2.1
  clear lp
  have hu : (code z).nat.size = 8 * (136 * m + r) + 1 := hz ▸ size_pack z
  have e : code z = num (code z).nat := rfl
  generalize (code z).nat = u at *
  generalize code z = y at *
  subst e
  have lt := Nat.size_le.1 hu.le
  have c := cut_facts h; have bl := blocks_le (up := up)
  have k3 : Maps E (through 1 u (1088 * m) w) w Eq Eq (.keep 3) (.keep 3) := .of fun _ _ q => by rw [q, value_keep, value_keep, through_low (by decide)]
  rw [shaFin, value_comp, value_mid h0 (lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))), Option.bind_some]
  refine (Maps.comp (R := Are _ _) (Maps.pair (S := Both _ (Both Eq (Both _ Eq))) ?_ (.of ?_)) (Maps.comp ((maps_snd.by.pair maps_fst).pair maps_snd)
    (((maps_fst.comp (maps_ctrl (z := num (u / 2 ^ (1088 * m))) h hu k3)).pair maps_snd).comp (maps_main k3 ?_)))).eq ⟨rfl, rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩
    have s₀ := value_short (E := E) (w := w) (c := strC) (v := pair (pair (num 0) (pair (num 1) (num u))) s) (k := 6657) rfl
    rw [value_pair (c' := .pair test' _), s₀]
    simp only [frontC, partC, value_comp, value_pair, value_fst, value_snd, value_id, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, t₀,
      Op.run, Val.nat]
    rw [t₁ _ _ fun q => if_pos (.inl q)]
    refine .some ⟨_, _, _, _, rfl, rfl, ⟨congrArg num ?_, rfl⟩, _, _, _, _, rfl, rfl, rfl, _, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
    by_cases y : readBits n up (136 * m + r) = 0
    · rw [if_pos y, y, pow_zero, Nat.mod_one]
    have q : 136 * m + r ≤ cutBytes n ∨ up ∧ 136 * m + r = 832 := by by_contra q; exact y (if_neg q)
    have : m < blocks up := by unfold blocks; cases up <;> simp at q ⊢ <;> omega
    rw [if_neg y, if_pos (.inr y), readBits, if_pos q, firsts, Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))), Nat.mod_eq_of_lt lt]
  · rintro _ _ ⟨rfl, rfl⟩
    rw [value_comp, value_comp]
    exact (value_keep 17).trans (l1.trans (value_keep 3).symm)
  · unfold laneC; cases sis; · exact maps_num
    refine Maps.comp (S := Are (num (u / 2 ^ (1088 * m))) (num u)) (maps_tail.comp (((maps_snd.comp maps_snd).comp maps_snd).comp ?_)) (.of ?_)
    · rintro _ _ ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, -⟩; exact .some ⟨rfl, rfl⟩
    · rintro _ _ ⟨rfl, rfl⟩; exact (value_keep 16).trans (l2.trans value_ask.symm)
end Rime.Counted.Kept
