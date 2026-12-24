import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.KeyRho
import Refine.MoulinMajorityFull.Proof.MovedBase
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

def carryOut (P : ℕ) : List ℕ → ℕ → ℕ
  | [], c => c
  | b :: bs, c => carryOut P bs ((c + b * P) / 256)

theorem rhoPass_append (P : ℕ) : ∀ (xs ys : List ℕ) (c : ℕ),
    rhoPass P (xs ++ ys) c = rhoPass P xs c ++ rhoPass P ys (carryOut P xs c)
  | [], _, _ => rfl
  | x :: xs, ys, c => by simp [rhoPass, carryOut, rhoPass_append P xs ys]

theorem carryOut_concat (P : ℕ) : ∀ (xs : List ℕ) (b c : ℕ), carryOut P (xs ++ [b]) c = (carryOut P xs c + b * P) / 256
  | [], _, _ => rfl
  | x :: xs, b, c => by simp [carryOut, carryOut_concat P xs]

def bytesN {n : Usize} (a : Array U8 n) : List ℕ := a.val.map (·.val)

theorem bytesN_length {n : Usize} (a : Array U8 n) : (bytesN a).length = n.val := by simp [bytesN]

theorem rho_inner_spec (bytes : Array U8 32#usize) (carry : U128) (hc : carry.val < 2 * Moulin.P) :
    moved.rho_loop0_loop0 ⟨0#usize, 32#usize⟩ bytes carry ⦃ r => bytesN r = rhoPass Moulin.P (bytesN bytes) carry.val ⦄ := by
  unfold moved.rho_loop0_loop0
  refine Turns.span_loop _ (fun k (s : Array U8 32#usize × U128) =>
    bytesN s.1 = rhoPass Moulin.P ((bytesN bytes).take k) carry.val ++ (bytesN bytes).drop k ∧
    s.2.val = carryOut Moulin.P ((bytesN bytes).take k) carry.val ∧ s.2.val < 2 * Moulin.P) _ _ _ (bytes, carry)
    (by simp) ⟨by simp [rhoPass], by simp [carryOut], hc⟩ ?_ ?_
  · rintro i it it' ⟨bs, c⟩ hi e ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold moved.rho_loop0_loop0.body
    simp only [e, bind_tc_ok, P_eq']
    step as ⟨b, hb⟩
    have hi' : i.val < 32 := by simpa using hi
    have hlen : (bytesN bytes).length = 32 := bytesN_length _
    have hpre : (rhoPass Moulin.P ((bytesN bytes).take i.val) carry.val).length = i.val := by
      rw [length_rhoPass]; simp; omega
    have hbv : b.val = (bytesN bytes)[i.val]'(by omega) := by
      have e1 : b.val = (bytesN bs)[i.val]'(by simp [bytesN_length]; omega) := by simp [bytesN, hb]
      rw [e1]
      simp only [h1]
      rw [List.getElem_append_right (by omega)]
      simp [hpre]
    have hbl : b.val < 256 := b.hBounds
    have hcs := carry_step Moulin.P c.val b.val h3 hbl
    have fits := sum_fits
    simp only [lift, bind_tc_ok]
    step as ⟨i5, h5⟩
    have h5' : i5.val = b.val * Moulin.P := by rw [h5]; simp [Moulin.P]
    step as ⟨c1, hc1⟩
    step as ⟨a, ha⟩
    step as ⟨c2, hc2⟩
    have ho := List.take_succ_eq_append_getElem (l := bytesN bytes) (i := i.val) (by omega)
    have hcv : c1.val = carryOut Moulin.P ((bytesN bytes).take i.val) carry.val + (bytesN bytes)[i.val] * Moulin.P := by
      rw [hc1, h5', h2, hbv]
    have hc2v : c2.val = carryOut Moulin.P ((bytesN bytes).take (i.val + 1)) carry.val := by
      rw [hc2, Nat.shiftRight_eq_div_pow, hcv, ho, carryOut_concat]
    refine ⟨(a, c2), rfl, ?_, hc2v, ?_⟩
    · have hs : bytesN a = (bytesN bs).set i.val (c1.val % 256) := by
        rw [ha]; simp [bytesN, List.map_set]
      rw [hs, h1, List.set_append_right _ _ (by omega), hpre, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega), List.set_cons_zero, ho, rhoPass_append, List.append_assoc]
      simp only [rhoPass, hcv, List.singleton_append]
    · rw [hc2v, ho, carryOut_concat, ← h2, ← hbv]
      exact hcs.2
  · rintro it it' ⟨bs, c⟩ e ⟨h1, -, -⟩
    unfold moved.rho_loop0_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp [bytesN_length]), List.drop_of_length_le (by simp [bytesN_length]),
      List.append_nil]

def rhoWords (omega : Slice field.Fp) : List ℕ := rhoDigits fun j : Fin 12 => valAt fpOf omega.val j

theorem rhoLoop_cons (P x : ℕ) (xs : List ℕ) : rhoLoop P (x :: xs) = rhoPass P (rhoLoop P xs) x := rfl

theorem rho_outer_spec (omega : Slice field.Fp) (h : 10 ≤ omega.val.length) (g : ∀ a ∈ omega.val, FpOk a)
    (bytes : Array U8 32#usize) (d : Usize) (hd : d.val ≤ 10)
    (hb : bytesN bytes = rhoLoop Moulin.P ((rhoWords omega).drop d.val)) :
    moved.rho_loop0 omega bytes d ⦃ r => bytesN r = rhoLoop Moulin.P (rhoWords omega) ⦄ := by
  have hl : (rhoWords omega).length = 10 := by simp [rhoWords, rhoDigits]
  unfold moved.rho_loop0
  apply loop.spec_decr_nat (measure := fun p : Array U8 32#usize × Usize => p.2.val)
    (inv := fun p : Array U8 32#usize × Usize => p.2.val ≤ 10 ∧
      bytesN p.1 = rhoLoop Moulin.P ((rhoWords omega).drop p.2.val))
  · rintro ⟨bs, k⟩ ⟨hk, hbs⟩
    simp only at hk hbs ⊢
    unfold moved.rho_loop0.body
    split
    · next hpos =>
      step as ⟨k1, hk1⟩
      step as ⟨f, hf⟩
      have gf : FpOk f := hf ▸ g _ (List.getElem_mem _)
      step with fp_value_spec f as ⟨v, hv⟩
      simp only [lift, bind_tc_ok]
      step with rho_inner_spec bs (UScalar.cast .U128 v) (by rw [hv]; simp; have := gf; unfold FpOk at this; omega)
        as ⟨bs1, h1⟩
      have k1l : k1.val < 10 := by omega
      have hw : (rhoWords omega)[k1.val]'(by omega) = f.val := by
        simp only [rhoWords, rhoDigits, List.getElem_ofFn, Fin.val_castLE]
        rw [valAt_getElem _ _ (by omega), ← hf]
        unfold fpOf
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt gf]
      refine ⟨by omega, ?_, by omega⟩
      rw [h1, hbs, List.drop_eq_getElem_cons (show k1.val < (rhoWords omega).length by omega), rhoLoop_cons, hw, hv,
        show k1.val + 1 = k.val by omega]
      simp
    · next hz =>
      have k0 : k.val = 0 := by scalar_tac
      refine (spec_ok _).2 ?_
      show bytesN bs = _
      rw [hbs, k0, List.drop_zero]
  · exact ⟨hd, hb⟩

end Refine.MoulinMajorityFull
