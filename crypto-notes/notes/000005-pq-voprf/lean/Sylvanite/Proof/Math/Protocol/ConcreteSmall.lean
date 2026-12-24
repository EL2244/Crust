import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Sample.Pool
import Sylvanite.Proof.Math.Protocol.Select
import Sylvanite.Proof.Math.Sample.Shuffle
import Sylvanite.Spec.Games
/-! Laws of the key secrets, the hashes into `F_p` and the slot assignment of the concrete suite. -/
open scoped ENNReal
namespace Sylvanite
open PMF Privacy Spec.Sample Sample

/-- An event is no more likely than its largest chance over one coordinate. -/
theorem Pr_uniform_coord {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (b : ι)
    (E : (ι → X) → Prop) {ε : ℝ≥0∞}
    (h : ∀ r, Pr (uniformOfFintype X) (fun x => E (Function.update r b x)) ≤ ε) :
    Pr (uniformOfFintype (ι → X)) E ≤ ε := by
  let e := ((Equiv.funSplitAt b X).trans (Equiv.prodComm _ _)).symm
  rw [← Sample.uniform_map_equiv e, Sylvanite.uniform_prod, PMF.map_bind]
  refine Pr_bind_le _ _ _ fun r _ => ?_
  rw [PMF.map_comp, Pr_map]
  convert h (e (r, Classical.arbitrary X)) using 3 with x
  refine iff_of_eq (congrArg E (funext fun j => ?_))
  by_cases hj : j = b
  · subst hj; simp [e]
  · simp [e, hj]

namespace Consts
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

theorem wideP_dom (P : Params) :
    Dom (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) 0 ((uniformOfFintype _).map (wideP P))
      (uniformOfFintype P.F) := by
  have := wide_mod_dom 12 P.p
  rwa [words, PMF.map_comp] at this

theorem key_dom :
    Dom (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) 0 (C.suite N).Dk (uniformOfFintype _) := wideP_dom P

theorem key_close : Close ((P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (C.suite N).Dk (uniformOfFintype _) := by
  simpa using (C.key_dom N).close

/-- The largest chance of one value of `wideP`: `1/p + 2^-768`. -/
noncomputable def wideMax (P : Params) : ℝ≥0∞ := (P.p : ℝ≥0∞)⁻¹ + (2 ^ num(64 * wideWords))⁻¹

theorem Pr_wideP (P : Params) (a : P.F) :
    Pr (uniformOfFintype _) (fun r => wideP P r = a) ≤ wideMax P := by
  have h := wideP_dom P (· = a)
  rw [Pr_map, add_zero] at h
  refine h.trans ?_
  have hp : (P.p : ℝ≥0∞) ≠ 0 := by exact_mod_cast P.primep.out.ne_zero
  calc _ ≤ (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) * (P.p : ℝ≥0∞)⁻¹ := by
        gcongr
        exact (Pr_uniform_le_inv (α := P.F) (· = a) fun _ _ h h' => h.trans h'.symm).trans
          (by rw [ZMod.card])
    _ = _ := by
        rw [add_mul, one_mul, div_eq_mul_inv, mul_right_comm,
          ENNReal.mul_inv_cancel hp (ENNReal.natCast_ne_top _), one_mul, wideMax]

theorem Pr_firstShort (P : Params) (a : P.F) :
    Pr (uniformOfFintype _) (fun r => firstShort P r = some a) ≤ 64 * wideMax P := by
  calc _ ≤ Pr (uniformOfFintype (Fin 64 → Fin 12 → Word)) fun r => ∃ c, wideP P (r c) = a :=
        Pr_mono _ fun r _ h => (List.mem_ofFn' _ _).1 (List.mem_of_find?_eq_some h)
    _ ≤ ∑ _c : Fin 64, wideMax P := (Pr_exists_le _ _).trans (Finset.sum_le_sum fun c _ =>
        Pr_uniform_coord c _ fun r => by simpa using Pr_wideP P a)
    _ = _ := by simp

/-- Hashing into `F_p` hits a given value with chance at most `wideMax`, and a tag value meets a
given linear equation with chance at most 64 times that. -/
theorem spread : C.hashes.Spread (wideMax P) (64 * wideMax P) where
  x := Pr_wideP P
  h k a hk := by
    classical
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hk
    refine Pr_uniform_coord (X := Fin 64 → Fin 12 → Word) b _ fun r => ?_
    refine le_trans (Pr_mono _ fun x _ => ?_) (Pr_firstShort P
      ((a - ∑ j ∈ Finset.univ.erase b, (firstShort P (r j)).getD 0 * k j) / k b))
    rintro ⟨h, hh, rfl⟩
    change toH P _ = _ at hh
    unfold toH at hh
    split_ifs at hh with hs
    obtain rfl := Option.some.inj hh
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs b)
    rw [Function.update_self] at hv
    rw [hv, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      add_sub_cancel_right, Function.update_self, hv, Option.getD_some, mul_div_cancel_right₀ _ hb]
  untagged he := ⟨fun a b => Subtype.ext (Subtype.ext ((a.2 he).trans (b.2 he).symm))⟩

/-- Without copies, each check slot repeats the main slot by a fair bit. -/
theorem sel_bits (h0 : C.reps = 0) (hB : (P.nChk + 63) / 64 ≤ 17 * C.B) :
    (C.suite N).Dsel = selBits P.nChk ⟨0, C.hmain⟩ := by
  have h1 := Strm.law_take hB fun c (i : Fin P.nChk) => (c.getD (i / 64) 0).getLsbD (i % 64)
  rw [words_bits (g := Fin.val) Fin.val_injective fun i => by have := i.2; omega] at h1
  rw [selBits, ← h1, PMF.map_comp]
  refine congrArg (Strm.law C.B) (funext fun s => funext fun j => ?_)
  simp only [sel, h0, if_true, Function.comp]
  refine if_congr ?_ rfl rfl
  rw [bits, List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range, bit]
  generalize BitVec.getLsbD _ _ = v
  cases v <;> simp

/-- With copies, no assignment is much more likely than under a uniform order. -/
theorem sel_batch (h0 : C.reps ≠ 0) (hB : P.nChk ≤ 17 * C.B) :
    Dom ((1 + (P.nChk : ℝ≥0∞) / 2 ^ 64) ^ P.nChk) 0 (C.suite N).Dsel
      (selBatch P.nMain C.reps P.nChk) := by
  have h := (shufflePerm_dom (le_refl P.nChk)).map
    fun σ j => batchList P.nMain C.reps P.nChk (σ j)
  rw [PMF.map_comp, ← Strm.law_take hB] at h
  have e : C.sel = fun s => ((fun σ j => batchList P.nMain C.reps P.nChk (σ j)) ∘
      shufflePerm P.nChk) (s.take P.nChk) := by
    funext s j; simp [sel, h0, shuffle_ofFn]
  rw [← e] at h
  exact h

theorem selSound_single (h0 : C.reps = 0) (hB : (P.nChk + 63) / 64 ≤ 17 * C.B)
    (h1 : P.nMain = 1) (hl : ∀ r, r.Prime → r ∣ P.l → 2 ^ P.f ≤ r) :
    (C.suite N).SelSound (2 ^ P.nChk)⁻¹ := by
  unfold Suite.SelSound
  rw [C.sel_bits N h0 hB]
  exact selSound_bits P h1 ⟨0, C.hmain⟩ hl

theorem selSound_shuffle (h0 : C.reps ≠ 0) (hB : P.nChk ≤ 17 * C.B) (hf : P.f = 1)
    (hn : P.nMain * C.reps ≤ P.nChk) :
    (C.suite N).SelSound ((1 + (P.nChk : ℝ≥0∞) / 2 ^ 64) ^ P.nChk *
      (P.nChk.choose (min C.reps (P.nChk - P.nMain * C.reps)) : ℝ≥0∞)⁻¹) :=
  (selSound_batch P C.reps hf hn).of_dominated fun s =>
    ((C.sel_batch N h0 hB).apply s).trans_eq (add_zero _)

/-- B192 meets its bound of 2^-42 with the one-word shuffle. -/
theorem selSound_B192 (hr : C.reps = 7) (hB : 225 ≤ 17 * C.B) (hf : P.f = 1) (hm : P.nMain = 31)
    (hc : P.nChk = 225) : (C.suite N).SelSound (2 ^ 42)⁻¹ := by
  intro δ h1 h2 v
  refine (C.selSound_shuffle N (by omega) (by omega) hf (by rw [hm, hr, hc]; norm_num)
    δ h1 h2 v).trans ?_
  rw [hm, hr, hc]
  have key : (2 ^ 64 + 225) ^ 225 * 2 ^ 42 ≤ Nat.choose 225 (min 7 (225 - 31 * 7)) * (2 ^ 64) ^ 225 := by
    rw [show min 7 (225 - 31 * 7) = 7 from rfl, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have hpos : 0 < Nat.choose 225 (min 7 (225 - 31 * 7)) := Nat.choose_pos (by norm_num)
  generalize Nat.choose 225 _ = M at key hpos
  have e : (1 + ((225 : ℕ) : ℝ≥0∞) / 2 ^ 64) = ((2 ^ 64 + 225 : ℕ) : ℝ≥0∞) / ((2 ^ 64 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_add, ENNReal.add_div, ENNReal.div_self (by simp) (by simp)]; norm_num
  generalize 2 ^ 64 + 225 = a at key e
  have hb : 0 < 2 ^ 64 := by positivity
  rw [e]
  generalize 2 ^ 64 = b at key hb
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, mul_assoc,
    ← ENNReal.mul_inv (by simp [hb.ne']) (by simp), ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp [hb.ne', hpos.ne']) (by finiteness), mul_comm _ (_ * _),
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm _ (M : ℝ≥0∞)]
  exact_mod_cast key

end Consts
end Sylvanite
