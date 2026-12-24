import Refine.MoulinUnaided.Proof.Load
import Refine.MoulinUnaided.Proof.Respond
import Refine.MoulinUnaided.Proof.CoreRing
import Refine.MoulinUnaided.Proof.OpenV
/-! # src/batch/lifting.rs: from slots to scaled coefficients -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- Coefficient i of the 2,816 of a pair. -/
def coef (x : Vec 5 Fp × Vec 6 Fp) (i : ℕ) : Fp :=
  if h : i < 1280 then x.1 ⟨i, h⟩ else if h' : i < 2816 then x.2 ⟨i - 1280, by omega⟩ else 0
/-- Slot i of polynomials whose coefficients are given in a row. -/
def slotAt (u : ℕ → Fp) (i : ℕ) : Fp := slot (fun k : Fin 256 => u (256 * (i / 256) + k)) ⟨i % 256, Nat.mod_lt _ (by norm_num)⟩
/-- The lift Λ at place i. -/
def liftAt (k : Size) (i : ℕ) : ℕ := if i < 1280 then k.lift₁ else k.lift₂

theorem slots_at {n : ℕ} (v : Vec n Fp) (u : ℕ → Fp) (o : ℕ) (h : ∀ j : Fin (n * 256), v j = u (256 * o + j)) (c : Fin (n * 256)) :
    slots v c = slotAt u (256 * o + c) := by
  unfold slots slotAt
  congr 1
  · funext i
    rw [h]; congr 1
    simp only [finProdFinEquiv_apply_val, Fin.coe_divNat]; omega
  · exact Fin.ext (by simp only [Fin.coe_modNat]; omega)
theorem append_coef (x : Vec 5 Fp × Vec 6 Fp) (i : Fin (5 * 256 + 6 * 256)) : Fin.append x.1 x.2 i = coef x i := by
  obtain ⟨i, hi⟩ := i
  unfold coef
  by_cases h : i < 1280
  · rw [append_low _ _ h, dif_pos h]
  · rw [append_high _ _ (j := i - 1280) (by omega) (by omega), dif_neg h, dif_pos (by omega)]
theorem coef_low (x : Vec 5 Fp × Vec 6 Fp) (j : Fin (5 * 256)) : x.1 j = coef x (256 * 0 + j) := by
  have := j.isLt
  unfold coef; rw [dif_pos (by omega)]; exact congrArg _ (Fin.ext (by dsimp only; omega))
theorem coef_high (x : Vec 5 Fp × Vec 6 Fp) (j : Fin (6 * 256)) : x.2 j = coef x (256 * 5 + j) := by
  have := j.isLt
  unfold coef; rw [dif_neg (by omega), dif_pos (by omega)]; exact congrArg _ (Fin.ext (by dsimp only; omega))
theorem append_slots (x : Vec 5 Fp × Vec 6 Fp) (i : Fin (5 * 256 + 6 * 256)) :
    Fin.append (slots x.1) (slots x.2) i = slotAt (coef x) i := by
  obtain ⟨i, hi⟩ := i
  by_cases h : i < 1280
  · rw [append_low _ _ h, slots_at _ _ 0 (coef_low x)]; exact congrArg _ (by dsimp only; omega)
  · rw [append_high _ _ (j := i - 1280) (by omega) (by omega), slots_at _ _ 5 (coef_high x)]
    exact congrArg _ (by dsimp only; omega)
theorem inSlots_coef (v : TestMask → Fp) {n : ℕ} (h : n < 2816) :
    inSlots v ⟨n, by omega⟩ = slotAt (coef (fun j => v (.inl (.inl j)), fun j => v (.inl (.inr j)))) n := by
  unfold inSlots
  by_cases h' : n < 1280
  · rw [dif_pos h', slots_at _ _ 0 (coef_low (fun j => v (.inl (.inl j)), fun j => v (.inl (.inr j))))]
    exact congrArg _ (by dsimp only; omega)
  · rw [dif_neg h', dif_pos h, slots_at _ _ 5 (coef_high (fun j => v (.inl (.inl j)), fun j => v (.inl (.inr j))))]
    exact congrArg _ (by dsimp only; omega)
theorem inSlots_el (v : TestMask → Fp) (n : Fin 3201) : inSlots (fun k => el (v k)) n = el (inSlots v n) := by
  unfold inSlots
  split_ifs <;> simp [slots, slot, Algebra.smul_def, el]
theorem slotAt_sub (u v : ℕ → Fp) (i : ℕ) : slotAt (u - v) i = slotAt u i - slotAt v i := by
  simp [slotAt, slot, mul_sub]
theorem coef_sub (x y : Vec 5 Fp × Vec 6 Fp) : coef (x - y) = coef x - coef y := by
  funext i; simp only [coef, Pi.sub_apply]; split_ifs <;> simp
theorem coef_add (x y : Vec 5 Fp × Vec 6 Fp) (i) : coef (x + y) i = coef x i + coef y i := by
  simp only [coef]; split_ifs <;> simp

theorem lift_spec {p k} (h : ParamsAre p k) (g : Usize) : moulin_core.params.Params.lift p g ⦃ r => r.val = liftAt k g ⦄ := by
  have lifts : (p.lifts.val[0]!).val = k.lift₁ ∧ (p.lifts.val[1]!).val = k.lift₂ := by
    cases k
    · unfold ParamsAre moulin_core.params.FIPS_SMALL at h
      obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h
      obtain ⟨_, h⟩ := Second.bind_some h
      obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
    · unfold ParamsAre moulin_core.params.FIPS_LARGE at h
      obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h
      obtain ⟨_, h⟩ := Second.bind_some h
      obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
  have five : moulin_core.params.PART_1.val = 5 := by unfold moulin_core.params.PART_1; rfl
  have big : 10000 ≤ Usize.max := by scalar_tac
  unfold moulin_core.params.Params.lift liftAt
  refine spec_bind (Usize.mul_spec (by rw [five]; simp; omega)) fun i hi => ?_
  have hi' : i.val = 1280 := by rw [hi, five]; rfl
  split
  · step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac), ← lifts.2, hr, getElem!_pos _ _ (by simp)]
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac), ← lifts.1, hr, getElem!_pos _ _ (by simp)]

theorem scale_run {s pad : Slice U64} {f p} (h : Has s.val 2816 f) (hp : Has pad.val 2816 p) {a b : Usize} {o : ℕ}
    (ha : a.val = o) (hb : b.val = o + 256) (ho : o + 256 ≤ 2816) {l : U64} {L : Fp} (hl : Word l L) :
    batch.lifting.scale_up_loop0_loop0 ⟨a, b⟩ s pad l ⦃ r =>
      Has r.val 2816 fun i => if o ≤ i ∧ i < o + 256 then (f i + p i) * L else f i ⦄ := by
  unfold batch.lifting.scale_up_loop0_loop0
  refine index_loop _ (fun j (s : Slice U64) => o ≤ j ∧ Has s.val 2816 fun i => if o ≤ i ∧ i < j then (f i + p i) * L else f i)
    _ _ _ _ (by omega) ⟨ha.ge, h.congr fun i _ => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [batch.lifting.scale_up_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (h2.index (by omega)) fun x hx => ?_
    rw [if_neg (by omega)] at hx
    refine spec_bind (hp.index (by omega)) fun y hy => spec_bind (fp_add hx hy) fun z hz => spec_bind (fp_mul hz hl) fun w hw => ?_
    refine spec_bind (Slice.update_spec s i w (by simp [h2.1]; omega)) fun s' hs' => (spec_ok _).2 ⟨s', rfl, by omega, ?_⟩
    rw [hs', Slice.set_val_eq]
    refine (h2.set i hw).congr fun g _ => ?_
    by_cases c : g = i.val
    · rw [if_pos c, if_pos (by omega), c]
    · simp only [c, if_false, show g < i.val + 1 ↔ g < i.val by omega]
  · rintro it it' s e ⟨-, h⟩
    simp only [batch.lifting.scale_up_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rwa [hb] at h⟩

variable [X : Ext]
theorem scale_up_spec {params k} (hk : ParamsAre params k) {s pad : Slice U64} {u p} (h : Has s.val 2816 (slotAt u))
    (hp : Has pad.val 2816 p) :
    batch.lifting.scale_up s pad params ⦃ r => Has r.val 2816 fun i => (liftAt k i : Fp) * (u i + p i) ⦄ := by
  have n256 : moulin_core.ntt.N.val = 256 := by unfold moulin_core.ntt.N; rfl
  have eleven : moulin_core.params.POLYNOMIALS.val = 11 := by unfold moulin_core.params.POLYNOMIALS; rfl
  have big : 10000 ≤ Usize.max := by scalar_tac
  unfold batch.lifting.scale_up batch.lifting.scale_up_loop0
  refine index_loop _ (fun b (s : Slice U64) => Has s.val 2816 fun i =>
    if i < 256 * b then (liftAt k i : Fp) * (u i + p i) else slotAt u i) _ _ _ _ (by simp) (h.congr fun _ _ => by simp) ?_ ?_
  · intro b it it' s hb e hs
    rw [eleven] at hb
    have len := hs.1
    have mul : moulin_core.ntt.N * b ⦃ (i : Usize) => i.val = 256 * b.val ⦄ :=
      spec_mono (Usize.mul_spec (by rw [n256]; omega)) fun _ h => by rw [h, n256]
    have add {i : Usize} (hi : i.val = 256 * b.val) : i + moulin_core.ntt.N ⦃ (j : Usize) => j.val = 256 * b.val + 256 ⦄ :=
      spec_mono (Usize.add_spec (by rw [n256]; omega)) fun _ h => by rw [h, n256, hi]
    simp only [batch.lifting.scale_up_loop0.body, e, bind_tc_ok]
    refine spec_bind mul fun i hi => spec_bind mul fun i1 h1 => spec_bind (add h1) fun i2 h2 => ?_
    step as ⟨run, back, r1, r2, r3⟩
    have hr : Below P run.val (slot fun j : Fin 256 => u (256 * b.val + j)) := by
      refine Has.below (f := fun g => slotAt u (256 * b.val + g)) ⟨by simpa [hi, h2] using r2, fun g hg => ?_⟩ fun g => ?_
      · rw [r1, hi, h2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
        exact (hs.2 _ (by omega)).congr (if_neg (by omega))
      · have := g.isLt
        unfold slotAt
        congr 1
        · funext j; congr 2; omega
        · exact Fin.ext (by dsimp only; omega)
    refine spec_bind (inverse_spec hr) fun run' hr' => ?_
    refine spec_bind mul fun i3 h3 => spec_bind (lift_spec hk i3) fun i4 h4 => spec_bind (fp_reduce i4) fun l hl => ?_
    refine spec_bind mul fun i5 h5 => spec_bind mul fun i6 h6 => spec_bind (add h6) fun i7 h7 => ?_
    have len' := hr'.upto.1
    have back' : Has (back run').val 2816 fun g => if g < 256 * b.val then (liftAt k g : Fp) * (u g + p g)
        else if g < 256 * b.val + 256 then u g else slotAt u g := by
      rw [r3, Slice.setSlice!_val, hi]
      refine ⟨by rw [List.length_setSlice!]; exact len, fun g hg => ?_⟩
      dsimp only
      by_cases c1 : g < 256 * b.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, if_pos c1]; exact (hs.2 g hg).congr (if_pos c1)
      by_cases c2 : g < 256 * b.val + 256
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, if_neg c1, if_pos c2]
        exact (hr'.at ⟨g - 256 * b.val, by omega⟩).congr (congrArg u (by dsimp only; omega))
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), if_neg c1, if_neg c2]; exact (hs.2 g hg).congr (if_neg c1)
    refine spec_bind (scale_run back' hp h5 h7 (by omega) hl) fun s' hs' => (spec_ok _).2 ⟨s', rfl, hs'.congr fun g _ => ?_⟩
    by_cases c1 : g < 256 * b.val
    · rw [if_neg (by omega), if_pos c1, if_pos (by omega)]
    by_cases c2 : g < 256 * b.val + 256
    · rw [if_pos ⟨by omega, c2⟩, if_neg c1, if_pos c2, if_pos (by omega), h4, mul_comm]
      congr 2
      unfold liftAt
      exact if_congr (by omega) rfl rfl
    · rw [if_neg (by omega), if_neg c1, if_neg c2, if_neg (by omega)]
  · intro it it' s e hs
    simp only [batch.lifting.scale_up_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hs.congr fun g hg => if_pos (by rw [eleven]; omega)⟩
end Refine.MoulinUnaided
