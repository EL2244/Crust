import Model.PF.KoOf
import Model.PF.FilterA
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist

theorem bytesOf_length {n : Nat} (y : Fin n → Fin 256) : (bytesOf y).length = n := by simp [bytesOf]
theorem bytesOf_getD {n : Nat} (y : Fin n → Fin 256) {i : Nat} (h : i < n) : (bytesOf y).getD i 0 = (y ⟨i, h⟩).val := by
  simp [bytesOf, List.getD_eq_getElem?_getD, h]
theorem bytesOf_inj {n : Nat} {y y' : Fin n → Fin 256} (h : bytesOf y = bytesOf y') : y = y' := by
  funext i
  have a := bytesOf_getD y i.isLt
  rw [h, bytesOf_getD y' i.isLt] at a
  exact Fin.ext a.symm

theorem filter_iff' (c : Sig.NP Int) : Sig.Assemble.Filter c ↔ Sig.Filter c := by
  unfold Sig.Assemble.Filter Sig.Filter Sig.sum127
  rw [Sig.sumTo_congr (g := fun j => (c * c.conj).coeff (j + 1) * (c * c.conj).coeff (j + 1)) fun j _ => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]]

theorem exists_bits (n : Nat) : ∀ f : Nat → Bool, ∃ v, v < 2 ^ n ∧ ∀ b, b < n → v.testBit b = f b := by
  induction n with
  | zero => exact fun _ => ⟨0, by decide, fun _ h => by omega⟩
  | succ n ih =>
    intro f
    obtain ⟨v, h1, h2⟩ := ih fun b => f (b + 1)
    refine ⟨2 * v + (f 0).toNat, by rw [Nat.pow_succ]; cases f 0 <;> simp <;> omega, fun b hb => ?_⟩
    cases b with
    | zero => rw [Nat.testBit_zero]; cases f 0 <;> simp <;> omega
    | succ b =>
      rw [Nat.testBit_succ, show (2 * v + (f 0).toNat) / 2 = v by cases f 0 <;> simp <;> omega]
      exact h2 b (by omega)

abbrev Strm256 := Fin 256 → Fin 256
def Good (g : Strm256) : Prop :=
  Sig.Filter (Sig.sampleInBall (fun t => ((bytesOf g).getD (t / 8) 0).testBit (t % 8)) ((bytesOf g).drop 8))

theorem exists_good (g : Strm256) : ∃ g' : Strm256, Good g' ∧ ∀ i : Fin 256, 8 ≤ i.val → g' i = g i := by
  obtain ⟨s, hs⟩ := exists_pass ((bytesOf g).drop 8)
  have hv : ∀ u : Nat, ∃ v : Fin 256, ∀ b, b < 8 → v.val.testBit b = s (8 * u + b) := fun u => by
    obtain ⟨v, h1, h2⟩ := exists_bits 8 fun b => s (8 * u + b)
    exact ⟨⟨v, h1⟩, h2⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice hv
  have e : (bytesOf fun i : Fin 256 => if i.val < 8 then v i.val else g i).drop 8 = (bytesOf g).drop 8 := by
    apply List.ext_getElem
    · simp [bytesOf_length]
    · intro i h1 h2
      simp only [List.getElem_drop, bytesOf, List.getElem_map, List.getElem_finRange]
      rw [if_neg (by simp)]
  refine ⟨fun i => if i.val < 8 then v i.val else g i, ?_, fun i hi => if_neg (by omega)⟩
  unfold Good
  rw [e]
  refine hs _ fun t ht => ?_
  rw [bytesOf_getD _ (show t / 8 < 256 by omega), if_pos (show t / 8 < 8 by omega)]
  show (v (t / 8)).val.testBit (t % 8) = s t
  rw [hv (t / 8) (t % 8) (by omega), show 8 * (t / 8) + t % 8 = t by omega]

theorem card_le_good : card Strm256 ≤ cnt Good * 2 ^ 64 := by
  obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice exists_good
  have a : cnt (fun _ : Strm256 => True) ≤ cnt (fun x : (Fin 8 → Fin 256) × Strm256 => Good x.2) :=
    cnt_le_of_inj (fun g => (fun i : Fin 8 => g ⟨i.val, by omega⟩, φ g)) (fun g _ => (hφ g).1) fun g g' _ _ e => by
      funext i
      by_cases h : i.val < 8
      · exact congrFun (congrArg Prod.fst e) ⟨i.val, h⟩
      · rw [← (hφ g).2 i (by omega), ← (hφ g').2 i (by omega)]
        exact congrFun (congrArg Prod.snd e) i
  rw [cnt_true, cnt_prod] at a
  have b := nsum_le (g := fun _ : Fin 8 → Fin 256 => cnt Good) (d := cnt Good) fun _ => Nat.le_refl _
  have c : card (Fin 8 → Fin 256) = 2 ^ 64 := by rw [card_fun, card_fin, card_fin]
  rw [c] at b
  exact Nat.le_trans a b

theorem bern {ρ x : Rat} (h0 : 0 ≤ ρ) (hx : 0 ≤ x) (h : ρ ≤ 1 - x) (n : Nat) : ρ ^ n * (1 + n * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have a : 0 ≤ (n : Rat) * x := Rat.mul_nonneg hn hx
    have b := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + (n + 1) * x by grind)
    have c := Rat.mul_nonneg hx hx
    have d := Rat.mul_nonneg a hx
    have e : ρ * (1 + (n + 1) * x) ≤ 1 + n * x := by grind
    have f := Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg (n := n) h0)
    rw [Rat.pow_succ, Rat.natCast_add]
    have g : ((1 : Nat) : Rat) = 1 := rfl
    rw [g]; grind

theorem tries {d c M k N : Nat} (hc : 0 < c) (hM : 0 < M) (h : d * M + c ≤ c * M) (hN : M * k ≤ N) :
    ((d ^ N : Nat) : Rat) / ((c ^ N : Nat) : Rat) ≤ 1 / 2 ^ k := by
  have c0 : (0 : Rat) < c := Rat.natCast_pos.2 hc
  have M0 : (0 : Rat) < M := Rat.natCast_pos.2 hM
  have ci := Rat.mul_inv_cancel _ (Rat.ne_of_gt c0)
  have Mi := Rat.mul_inv_cancel _ (Rat.ne_of_gt M0)
  have ci0 := inv_nonneg' (Rat.le_of_lt c0)
  have Mi0 := inv_nonneg' (Rat.le_of_lt M0)
  have h' : (d : Rat) * M + c ≤ c * M := by
    have := Rat.natCast_le_natCast.2 h
    rwa [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul] at this
  have r0 : 0 ≤ (d : Rat) * (c : Rat)⁻¹ := Rat.mul_nonneg Rat.natCast_nonneg ci0
  have r1 : (d : Rat) * (c : Rat)⁻¹ ≤ 1 - (M : Rat)⁻¹ := by
    have := Rat.mul_le_mul_of_nonneg_right h' (Rat.mul_nonneg ci0 Mi0)
    have e1 : ((d : Rat) * M + c) * ((c : Rat)⁻¹ * (M : Rat)⁻¹) = d * (c : Rat)⁻¹ * (M * (M : Rat)⁻¹) + c * (c : Rat)⁻¹ * (M : Rat)⁻¹ := by grind
    have e2 : (c : Rat) * M * ((c : Rat)⁻¹ * (M : Rat)⁻¹) = c * (c : Rat)⁻¹ * (M * (M : Rat)⁻¹) := by grind
    rw [e1, e2, ci, Mi] at this
    grind
  have half : ((d : Rat) * (c : Rat)⁻¹) ^ M ≤ 1 / 2 := by
    have := bern r0 Mi0 r1 M
    rw [Mi] at this
    grind
  have e : ((d ^ N : Nat) : Rat) / ((c ^ N : Nat) : Rat) = ((d : Rat) * (c : Rat)⁻¹) ^ N := by
    rw [Rat.natCast_pow, Rat.natCast_pow, mul_pow', Rat.div_def]
    congr 1
    apply Rat.inv_eq_of_mul_eq_one
    rw [← mul_pow', ci, one_pow']
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [e, pow_add', pow_mul']
  have a := pow_le_pow_left (Rat.pow_nonneg r0) half k
  have b := pow_le_pow_left r0 (show (d : Rat) * (c : Rat)⁻¹ ≤ 1 by grind) m
  rw [one_pow'] at b
  have f := mul_le_mul' a b (Rat.pow_nonneg (Rat.pow_nonneg r0)) (Rat.pow_nonneg r0)
  have g : ((1 : Rat) / 2) ^ k = 1 / 2 ^ k := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    symm; apply Rat.inv_eq_of_mul_eq_one
    rw [← mul_pow', Rat.mul_inv_cancel _ (by decide), one_pow']
  rw [Rat.mul_one, g] at f
  exact f

theorem none_good {xa : Rho → Mat} {sb : Sb} (h : (univ Y).filter (Env.pass ⟨xa, sb⟩) = []) (x : Fin 48 → Fin 256) :
    ¬ Good (sb x) := fun hg => by
  let y : Y := fun i => if h : i.val < 48 then x ⟨i.val, h⟩ else 0
  have e : (fun i : Fin 48 => Fin.ofNat 256 (((bytesOf y).take 48).getD i 0)) = x := by
    funext i
    have a : ((bytesOf y).take 48).getD i 0 = (bytesOf y).getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt, if_true]
    rw [a, bytesOf_getD y (show i.val < 64 by omega)]
    apply Fin.ext
    show (y ⟨i.val, _⟩).val % 256 = _
    simp only [y, i.isLt, dif_pos]
    exact Nat.mod_eq_of_lt (x i).isLt
  have p : Env.pass ⟨xa, sb⟩ y = true := by
    unfold Env.pass Env.chal Env.sib
    simp only [e]
    exact decide_eq_true ((filter_iff' _).2 hg)
  have : y ∈ (univ Y).filter (Env.pass ⟨xa, sb⟩) := List.mem_filter.2 ⟨mem_univ y, p⟩
  rw [h] at this; cases this

theorem ind_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : ind (decide p) ≤ ind (decide q) := by
  by_cases a : p
  · rw [decide_eq_true a, decide_eq_true (h a)]; exact Rat.le_refl
  · rw [decide_eq_false a]; exact ind_nonneg _
theorem arith64 {c g d : Nat} (h1 : g + d = c) (h2 : c ≤ g * 2 ^ 64) : d * 2 ^ 64 + c ≤ c * 2 ^ 64 := by omega

attribute [local irreducible] Good
theorem all_bad {ι : Type} [FinT ι] (N : 2 ^ 64 * 501 ≤ card ι) :
    (unifT (ι → Strm256)).Pr (fun sb => decide (∀ x, ¬ Good (sb x))) ≤ 1 / 2 ^ 501 := by
  rw [Pr_unifT fun sb : ι → Strm256 => ∀ x, ¬ Good (sb x), card_fun]
  have b := cnt_forall_le (ι := ι) (fun _ (g : Strm256) => ¬ Good g) (cnt fun g : Strm256 => ¬ Good g) fun _ => Nat.le_refl _
  have t := tries (card_pos (α := Strm256)) (Nat.pow_pos (by decide)) (arith64 (cnt_add_not Good) card_le_good) N
  refine Rat.le_trans ?_ t
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 b) (inv_nonneg' Rat.natCast_nonneg)

theorem empty_filter' (xa : Rho → Mat) :
    (unifT Sb).Pr (fun sb => decide ((univ Y).filter (Env.pass ⟨xa, sb⟩) = [])) ≤ 1 / 2 ^ 501 := by
  have N : 2 ^ 64 * 501 ≤ card (Fin 48 → Fin 256) := by rw [card_fun, card_fin, card_fin]; decide
  refine Rat.le_trans (E_mono _ fun sb => ?_) (all_bad N)
  exact ind_mono fun h x => none_good h x

end E2E.PF
