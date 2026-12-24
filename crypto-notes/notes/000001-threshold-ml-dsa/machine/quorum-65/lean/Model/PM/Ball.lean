import Model.PM.Stmt
import Model.PM.BallA
import Model.PF2.LinkA
/-! Two of 32 values give one challenge with small chance. -/
set_option exponentiation.threshold 600
namespace E2E.PM
open MM Skel Skel.Dist Classical Sig
namespace Ball
open Threshold.Orc (iid_add sib_pos sib_short ballPot_end unifT_list unifT_fun)
attribute [local irreducible] sumTo unifNat unifT sibLoop iid prodF

def sibS (s : List Nat) : NP Int := sampleInBall (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8)
theorem add_le {a b c d : Rat} (h : a ≤ c) (k : b ≤ d) : a + b ≤ c + d := by grind
theorem inv0 : SibInv (fun _ => 0) 207 := ⟨by omega, by omega, fun _ => by simp, fun _ _ => rfl, sumTo_eq_zero (fun _ _ => by simp [iv])⟩
theorem point (c₀ : NP Int) : (iid (unifNat 256) 256).E (fun s => ind (decide (sibS s = c₀))) ≤ 1 / 2 ^ 400 + 1 / 2 ^ 225 := by
  let g : Cf → Rat := fun c => ind (decide (NP.ofCoeffs c = c₀))
  let sg : List Nat → Nat → Bool := fun s t => (s.getD (t / 8) 0).testBit (t % 8)
  have a := Threshold.Orc.ball_short_le
  have b : (iid (unifNat 256) (8 + 248)).E (fun s => if (sibLoop (sg s) (s.drop 8) 207 fun _ => 0).2 < 256 then 0
      else g (sibLoop (sg s) (s.drop 8) 207 fun _ => 0).1) ≤ 1 / 2 ^ 225 := by
    have c := ideal_le c₀ 49 207 (.pure fun _ => 0) 1 zero_le_one' rfl (fun c hc => supp_pure hc ▸ inv0) fun _ => by
      rw [E_pure]; exact ind_le_one _
    simp only [E_pure, Rat.one_mul] at c
    rw [← signs_law] at c
    rw [iid_add]
    refine Rat.le_trans (E_mono_supp fun x hx => ?_) (Rat.le_trans c rates_le)
    have l := iid_length _ _ hx
    have k : ∀ (u v : Nat → Bool), (∀ t, t < 49 → u t = v t) → ∀ (y : List Nat) i c, sibLoop u y i c = sibLoop v y i c := fun u v h y => by
      induction y with
      | nil => intro i c; unfold sibLoop; rfl
      | cons j y ih =>
        intro i c; rw [Sig.sibLoop_cons, Sig.sibLoop_cons]
        split
        · rfl
        · rw [ih, ih, h _ (by omega)]
    refine Rat.le_trans (le_of_eq' (E_congr _ fun y => ?_)) (stream_le (g := g) (fun _ => ind_nonneg _) (sg x) 248 _ 207 _ (Nat.le_refl _) ?_ fun t ht => ?_)
    · rw [List.drop_left' l, k (sg (x ++ y)) (sg x) fun t ht => by
        simp only [sg, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]]
    · rw [List.length_take, flat_len, l]; rfl
    · rw [List.length_take] at ht
      rw [show 207 + t + 49 - 256 = t by omega, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), ← List.getD_eq_getElem?_getD, flat_get]
  refine Rat.le_trans ?_ (add_le a b)
  unfold Threshold.Orc.octets Dist.Pr
  rw [← E_add]
  refine E_mono _ fun s => ?_
  by_cases z : (sibLoop (sg s) (s.drop 8) 207 fun _ => 0).2 < 256
  · rw [if_pos z, Rat.add_zero]; exact Rat.le_trans (ind_le_one _) (le_of_eq' (congrArg ind (decide_eq_true z)).symm)
  · rw [if_neg z, Rat.add_comm]; exact PF2.Bk.le_add_of Rat.le_refl (ind_nonneg _)

def head (y : Y) : Fin 48 → Fin 256 := fun i => Fin.ofNat 256 (((bytesOf y).take 48).getD i 0)
theorem head_eq (y : Y) (i : Fin 48) : head y i = y ⟨i, by omega⟩ := by
  have a := PF.bytesOf_getD y (show i.val < 64 by omega)
  refine Fin.ext ?_
  unfold head
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos i.isLt, ← List.getD_eq_getElem?_getD, a]
  exact Nat.mod_eq_of_lt (Fin.isLt _)
theorem num16 : ((256 ^ 16 : Nat) : Rat) / ((256 ^ 64 : Nat) : Rat) ≤ 1 / 2 ^ 384 := by decide +kernel
theorem head_rare (x : Fin 48 → Fin 256) : (unifT Y).E (fun y => ind (decide (head y = x))) ≤ 1 / 2 ^ 384 := by
  have c : card Y = 256 ^ 64 := by rw [card_fun, card_fin, card_fin]
  have c' : card (Fin 16 → Fin 256) = 256 ^ 16 := by rw [card_fun, card_fin, card_fin]
  have a : cnt (fun y : Y => head y = x) ≤ 256 ^ 16 := by
    have := cnt_le_of_inj (p := fun y : Y => head y = x) (q := fun _ : Fin 16 → Fin 256 => True) (fun y i => y ⟨48 + i, by omega⟩)
      (fun _ _ => trivial) fun a b ha hb e => funext fun i => by
        by_cases z : i.val < 48
        · exact (head_eq a ⟨i, z⟩).symm.trans ((congrFun (ha.trans hb.symm) _).trans (head_eq b ⟨i, z⟩))
        · have := congrFun e ⟨i.val - 48, by omega⟩
          have u : (⟨48 + (i.val - 48), by omega⟩ : Fin 64) = i := Fin.ext (by show 48 + (i.val - 48) = i.val; omega)
          simpa only [u] using this
    rwa [cnt_true, c'] at this
  refine Rat.le_trans (le_of_eq' (PF.Pr_unifT fun y : Y => head y = x)) (Rat.le_trans ?_ num16)
  rw [c, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 a) (inv_nonneg' Rat.natCast_nonneg)
attribute [local irreducible] sibS bytesOf
theorem p0 : (0 : Rat) ≤ 1 / 2 ^ 400 + 1 / 2 ^ 225 := by decide +kernel
theorem two {u v : Fin 48 → Fin 256} (h : v ≠ u) :
    (unifT Sb).E (fun sb => ind (decide (sibS (bytesOf (sb u)) = sibS (bytesOf (sb v))))) ≤ 1 / 2 ^ 400 + 1 / 2 ^ 225 := by
  rw [unifT_fun (fun _ => 0), PF2.resample PF.unifT_mass _ (mem_univ u), E_comm]
  refine E_le_const _ p0 fun κ _ => ?_
  simp only [setAt_self, setAt_ne _ _ h]
  exact Rat.le_trans (le_of_eq' (Threshold.Orc.unifT_bytes 256 fun s => ind (decide (sibS s = sibS (bytesOf (κ v)))))) (point _)
theorem pair_le : (unifT Sb).E (fun sb => (unifT Y).E fun y => (unifT Y).E fun y' =>
    ind (decide (sibS (bytesOf (sb (head y'))) = sibS (bytesOf (sb (head y)))))) ≤ 1 / 2 ^ 384 + (1 / 2 ^ 400 + 1 / 2 ^ 225) := by
  rw [E_comm]
  refine E_le_const _ (by decide +kernel) fun y _ => ?_
  rw [E_comm]
  refine Rat.le_trans (E_mono _ (g := fun y' => ind (decide (head y' = head y)) + (1 / 2 ^ 400 + 1 / 2 ^ 225)) fun y' => ?_) ?_
  · by_cases z : head y' = head y
    · rw [decide_eq_true z]
      exact Rat.le_trans (E_le_const _ zero_le_one' fun _ _ => ind_le_one _) (PF2.Bk.le_add_of Rat.le_refl p0)
    · rw [decide_eq_false z, ind_false, Rat.zero_add]; exact two (Ne.symm z)
  · rw [E_add]; exact add_le (head_rare _) (E_le_const _ p0 fun _ _ => Rat.le_refl)

variable {α β : Type} (d : Dist α) (f : α → β)
theorem iid_succ (n : Nat) (G : List α → Rat) : (iid d (n + 1)).E G = d.E fun x => (iid d n).E fun l => G (x :: l) := by
  rw [iid]; simp only [E_bind, E_map]
theorem ind_or {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : p → q ∨ r) : ind (decide p) ≤ ind (decide q) + ind (decide r) := by
  by_cases a : p
  · rcases h a with b | b
    · rw [decide_eq_true a, decide_eq_true b]; exact PF2.Bk.le_add_of Rat.le_refl (ind_nonneg _)
    · rw [decide_eq_true a, decide_eq_true b, Rat.add_comm]; exact PF2.Bk.le_add_of Rat.le_refl (ind_nonneg _)
  · rw [decide_eq_false a]; exact Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
theorem mem_le (c : β) : ∀ n : Nat, (iid d n).E (fun l => ind (decide (c ∈ l.map f))) ≤ n * d.E fun y => ind (decide (f y = c))
  | 0 => by rw [iid, E_pure]; simp [ind]
  | n + 1 => by
    have z : 0 ≤ (n : Rat) * d.E fun y => ind (decide (f y = c)) := Rat.mul_nonneg Rat.natCast_nonneg (E_nonneg _ fun _ => ind_nonneg _)
    rw [iid_succ]
    refine Rat.le_trans (E_mono _ (g := fun x => ind (decide (f x = c)) + n * d.E fun y => ind (decide (f y = c))) fun x => ?_) ?_
    · refine Rat.le_trans (E_mono _ (g := fun l => ind (decide (f x = c)) + ind (decide (c ∈ l.map f))) fun l => ?_) ?_
      · exact ind_or fun m => (List.mem_cons.1 m).imp Eq.symm id
      · rw [E_add]; exact add_le (E_le_const _ (ind_nonneg _) fun _ _ => Rat.le_refl) (mem_le c n)
    · rw [E_add, Rat.natCast_add, Rat.add_comm (n : Rat), Rat.add_mul]
      exact add_le (le_of_eq' (Rat.one_mul _).symm) (E_le_const _ z fun _ _ => Rat.le_refl)
def pairs : Nat → Nat | 0 => 0 | n + 1 => n + pairs n
theorem dup_le : ∀ n : Nat, (iid d n).E (fun l => ind (@decide (¬ (l.map f).Nodup) (propDecidable _))) ≤
    pairs n * d.E fun y => d.E fun y' => ind (decide (f y' = f y))
  | 0 => by rw [iid, E_pure]; simp [ind, pairs]
  | n + 1 => by
    have z : 0 ≤ (pairs n : Rat) * d.E fun y => d.E fun y' => ind (decide (f y' = f y)) :=
      Rat.mul_nonneg Rat.natCast_nonneg (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
    rw [iid_succ]
    refine Rat.le_trans (E_mono _ (g := fun x => (n * d.E fun y' => ind (decide (f y' = f x))) +
      pairs n * d.E fun y => d.E fun y' => ind (decide (f y' = f y))) fun x => ?_) ?_
    · refine Rat.le_trans ?_ (add_le (mem_le d f (f x) n) (dup_le n))
      rw [← E_add]
      refine E_mono _ fun l => ?_
      exact @ind_or _ _ _ (_) (_) (_) fun m =>
        byContradiction fun e => m (List.nodup_cons.2 ⟨fun u => e (.inl u), byContradiction fun u => e (.inr u)⟩)
    · rw [E_add, E_mul_left, pairs, Rat.natCast_add, Rat.add_mul]
      exact add_le Rat.le_refl (E_le_const _ z fun _ _ => Rat.le_refl)
theorem last : ((pairs 32 : Nat) : Rat) * (1 / 2 ^ 384 + (1 / 2 ^ 400 + 1 / 2 ^ 225)) ≤ 1 / 2 ^ 215 := by decide +kernel
theorem chal_eq (sb : Sb) : KL.chal (Env.sib ⟨fun _ _ _ => 0, sb⟩) = fun y => sibS (bytesOf (sb (head y))) := by
  funext y; unfold sibS; rfl
theorem twice_le (sb : Sb) : pTwice sb ≤ pairs 32 * (unifT Y).E fun y => (unifT Y).E fun y' =>
    ind (decide (sibS (bytesOf (sb (head y'))) = sibS (bytesOf (sb (head y))))) := by
  have a := dup_le (unifT Y) (fun y => sibS (bytesOf (sb (head y)))) 32
  have u : Lighter.ysLaw = iid (unifT Y) 32 := by unfold Lighter.ysLaw unifT; rfl
  unfold pTwice Dist.Pr
  rw [u]
  refine Rat.le_trans (le_of_eq' (E_congr _ fun ys => congrArg ind (decide_eq_decide.2 ?_))) a
  unfold Twice; rw [chal_eq]
end Ball
open Ball in
theorem stBall : StBall := by
  refine Rat.le_trans (E_mono _ twice_le) (Rat.le_trans ?_ last)
  rw [E_mul_left]
  exact Rat.mul_le_mul_of_nonneg_left pair_le Rat.natCast_nonneg

end E2E.PM
