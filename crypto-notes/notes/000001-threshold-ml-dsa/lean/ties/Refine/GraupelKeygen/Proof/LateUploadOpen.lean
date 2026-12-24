import Refine.GraupelKeygen.Proof.Upload
import Refine.MoulinUnaided.Proof.Rounds
import Refine.MoulinUnaided.Proof.Scalar
/-! # src/late.rs: the values that round 23 returned -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Round24
omit X
theorem word_at {ty m} {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) {i} (hi : i < l.length) : Word l[i] (v.getD i 0) := by
  have := congrArg (·[i]?) h
  have hv : i < v.length := h.size_eq ▸ hi
  simpa [nats, hi, hv, Word] using this
theorem holding_push {l : List U64} {n} {f : ℕ → Fp} (h : Holding l (upTo n f)) {w : U64} (hw : Word w (f n)) :
    Holding (l ++ [w]) (upTo (n + 1) f) := by
  rw [upTo_succ]; exact holding_append h (by simpa [Holding, nats, Word] using hw)
theorem upTo_set {α : Type} (n j : ℕ) (f : ℕ → α) (a : α) : (upTo n f).set j a = upTo n (Function.update f j a) :=
  List.ext_getElem (by simp) fun k h1 h2 => by
    rw [List.getElem_set, upTo_getElem, upTo_getElem, Function.update_apply]; exact if_congr eq_comm rfl rfl
theorem fp_to_vec (s : Slice U64) : alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec moulin_core.field.Fp.Insts.CoreCloneClone s fun _ _ => rfl)
  simp [e]
theorem word_eq {a b : U64} {x y : Fp} (ha : Word a x) (hb : Word b y) : a = b ↔ x = y :=
  ⟨fun e => ZMod.val_injective _ (by rw [← ha, ← hb, e]), fun e => UScalar.eq_of_val_eq (by rw [ha, hb, e])⟩

variable {values : alloc.vec.Vec U64} {x : List Fp}
theorem opened_loop (hx : Holding values.val x) (n : Usize) (hn : n.val ≤ x.length) (v : alloc.vec.Vec I64) (hv : v.val = []) :
    late.Late.take_opened_loop0 ⟨0#usize, n⟩ v values ⦃ o => ints o.val = upTo n.val fun k => (x.getD k 0).valMinAbs ⦄ := by
  unfold late.Late.take_opened_loop0
  have hl := hx.size_eq
  refine index_loop _ (fun k (o : alloc.vec.Vec I64) => ints o.val = upTo k fun k => (x.getD k 0).valMinAbs) _ _ _ _ (by simp)
    (by simp [hv, ints, upTo]) ?_ ?_
  · intro i it it' o hi en ho
    unfold late.Late.take_opened_loop0.body
    simp only [en, bind_tc_ok]
    have lo : o.val.length = i.val := by simpa using congrArg List.length ho
    step as ⟨f, hf⟩
    step with fp_centred (hf ▸ word_at hx (by omega)) as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [upTo_succ, ← ho, ho', ← hc]; simp [ints]⟩
  · intro it it' o en ho
    unfold late.Late.take_opened_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem shift_loop (hx : Holding values.val x) (a n : Usize) (ha : a.val ≤ n.val) (hn : n.val ≤ x.length) (v : alloc.vec.Vec U64) (hv : v.val = []) :
    late.Late.take_opened_loop1 ⟨a, n⟩ v values ⦃ o => Holding o.val (upTo (n.val - a.val) fun k => -x.getD (a.val + k) 0) ⦄ := by
  unfold late.Late.take_opened_loop1
  have hl := hx.size_eq
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => a.val ≤ k ∧ Holding o.val (upTo (k - a.val) fun k => -x.getD (a.val + k) 0)) _ _ _ _ ha
    ⟨le_rfl, by simp [hv, Holding, nats, upTo]⟩ ?_ ?_
  · intro i it it' o hi en ⟨h1, ho⟩
    unfold late.Late.take_opened_loop1.body
    simp only [en, bind_tc_ok]
    have lo : o.val.length = i.val - a.val := by simpa using ho.size_eq
    step as ⟨f, hf⟩
    step with fp_neg (hf ▸ word_at hx (by omega)) as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ho', show i.val + 1 - a.val = i.val - a.val + 1 by omega]
    exact holding_push ho (by rwa [show a.val + (i.val - a.val) = i.val by omega])
  · intro it it' o en ho
    unfold late.Late.take_opened_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho.2⟩
theorem gamma_loop (v : alloc.vec.Vec U64) (g : alloc.vec.Vec I64) (f : ℕ → Fp) (γ : ℕ → ℤ) (hv : Holding v.val (upTo 34188 f))
    (hg : ints g.val = upTo 128 γ) : late.Late.take_opened_loop2 ⟨0#usize, draws.places.GAMMA⟩ v g ⦃ o =>
      Holding o.val (upTo 34188 fun k => f k + if 34060 ≤ k then (γ (k - 34060) : Fp) else 0) ⦄ := by
  unfold late.Late.take_opened_loop2
  have e128 : draws.places.GAMMA.val = 128 := by simp [draws.places.GAMMA]
  have lg : g.val.length = 128 := by simpa using congrArg List.length hg
  refine index_loop _ (fun j (o : alloc.vec.Vec U64) => Holding o.val (upTo 34188 fun k =>
    f k + if 34060 ≤ k ∧ k < 34060 + j then (γ (k - 34060) : Fp) else 0)) _ _ _ _ (by simp)
    (by convert hv using 2; funext k; rw [if_neg (by simp), add_zero]) ?_ ?_
  · intro i it it' o hi en ho
    unfold late.Late.take_opened_loop2.body
    simp only [en, bind_tc_ok]
    have lo : o.val.length = 34188 := by simpa using ho.size_eq
    rw [e128] at hi
    step as ⟨r, r1, r2⟩
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with fp_from_i64 as ⟨c, hc⟩
    have wa := word_at ho (i := j.val) (by omega)
    rw [← ha] at wa
    step with fp_add wa hc as ⟨d, hd⟩
    step as ⟨r', r1', r2'⟩
    step as ⟨j', hj'⟩
    step as ⟨y, back, hy, hback⟩
    refine ⟨_, rfl, ?_⟩
    have eb : b.val = γ i.val := by
      have := congrArg (·[i.val]?) hg
      simpa [ints, hb, lg, hi, upTo] using this
    have := Holding.set ho j'.val hd
    rw [hback]
    rw [upTo_set, List.getD_eq_getElem _ _ (by rw [upTo_length]; omega), upTo_getElem] at this
    convert this using 1
    · simp
    · refine upTo_congr fun k hk => ?_
      by_cases e : k = j'.val
      · rw [e, Function.update_self, if_pos (by omega), if_neg (by omega), eb, add_zero, show j.val = j'.val by omega,
          show j'.val - 34060 = i.val by omega]
      · rw [Function.update_of_ne e]; congr 1
        exact if_congr (by omega) rfl rfl
  · intro it it' o en ho
    unfold late.Late.take_opened_loop2.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert ho using 1
    exact upTo_congr fun k hk => by rw [e128]; congr 1; exact if_congr (by omega) rfl rfl
theorem coin_loop (v : alloc.vec.Vec U64) (hv : 12 ≤ v.val.length) (c : Array U64 12#usize) :
    late.Late.take_opened_loop3 ⟨0#usize, claims.COIN⟩ v c ⦃ o => o.val = v.val.take 12 ⦄ := by
  unfold late.Late.take_opened_loop3
  have e12 : claims.COIN.val = 12 := by simp [claims.COIN]
  refine spec_mono (fill_loop _ (fun j (y : U64) => y = v.val[j]!) _ _ _ (by simp) (by simp [e12]) ?_ ?_) fun o ho => ?_
  · intro i it it' y _ hi en _ _
    unfold late.Late.take_opened_loop3.body
    simp only [en, bind_tc_ok, fp_value]
    rw [e12] at hi
    step as ⟨a, ha⟩
    refine spec_bind (Array.update_spec y i a (by simpa using hi)) fun z hz => (spec_ok _).2 ?_
    rw [hz, ha, getElem!_pos]
  · intro it it' y en
    unfold late.Late.take_opened_loop3.body
    simp [en]
  · have lo : o.val.length = 12 := by simpa using o.property
    refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
    have := ho.1 k (by simp) (by omega)
    rw [getElem!_pos o.val k h1, getElem!_pos v.val k (by omega)] at this
    simp [this]

/-- The public values after round 23. -/
def openedBy (v : Public) (x : List Fp) : Public := { v with came := x.take At.long, omega := x.drop At.long }
include X in
theorem take_opened_spec (w : Wide) (s : late.Late) {L l ch} (hl : Heard ch [.values (At.long + 12)] L l)
    (old : ¬ ch.parties.IsNew ch.place) (v : Public) (ho : s.opened.val = []) (hs : s.shift.val = []) :
    let x := l.values Moulin.P 0; let v' := openedBy v x
    late.Late.take_opened s L ⦃ r => if x.getD At.bits 0 = 1 ∧ x.getD (At.bits + 1) 0 = 1 then ∃ seed o sh f om ρ tb,
      r = (.Ok seed, { s with opened := o, shift := sh, forms := f, «public» := { s.public with omega := om, rho := ρ, table := tb } }) ∧
      bytes seed.val = v'.seed ∧ ints o.val = upTo At.bits v'.opened ∧ Holding sh.val (upTo (At.long - At.m) fun k => v'.shift (At.m + k)) ∧
      Holding f.val ([1, 1] : List Fp) ∧ Holding om.val v'.omega ∧ v'.omega.length = 12 ∧ fixed 32 ρ.val = v'.rho ∧ bytes tb.val = v'.seed
      else r.1 = .Err .KeyRefused ⦄ := by
  intro x v'
  unfold late.Late.take_opened
  step with values_of w hl (i := 0#usize) (n := At.long + 12) (dst := .signers) rfl (fun _ => .inl old) (by norm_num) as ⟨values, hx, lx⟩
  change Holding values.val x at hx
  change x.length = 256974 + 12 at lx
  have lv := hx.size_eq
  have eL : layout.LONG_MASKS.val = 256974 := by simp [layout.LONG_MASKS]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨two, h2, l2⟩
  step with fp_to_vec as ⟨f, hf⟩
  have lf : f.val.length = 2 := by rw [hf]; scalar_tac
  have w0 : Word f.val[0] (x.getD At.bits 0) := by
    have := word_at hx (i := 222784) (by omega); simpa [hf, h2, List.slice, hi] using this
  have w1 : Word f.val[1] (x.getD (At.bits + 1) 0) := by
    have := word_at hx (i := 222785) (by omega); simpa [hf, h2, List.slice, hi] using this
  step as ⟨a, ha⟩
  simp only [moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq, bind_tc_ok]
  have hb : (if decide (a = moulin_core.field.Fp.ONE) = true then (do
        let f1 ← f.index_usize 1#usize
        ok (decide (f1 = moulin_core.field.Fp.ONE))) else ok false) ⦃ b => b ↔ x.getD At.bits 0 = 1 ∧ x.getD (At.bits + 1) 0 = 1 ⦄ := by
    have e0 := word_eq w0 fp_one
    have e1 := word_eq w1 fp_one
    split
    · step as ⟨b, hb⟩
      simp_all
    · simp_all
  step with hb as ⟨b, hb⟩
  step as ⟨r, hr⟩
  by_cases c : x.getD At.bits 0 = 1 ∧ x.getD (At.bits + 1) 0 = 1
  swap
  · rw [hr, if_neg (by rwa [hb]), branch_err, bind_tc_ok]
    simp only [residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [if_neg c])
  rw [hr, if_pos (hb.2 c), branch_ok, bind_tc_ok]
  simp only [if_pos c]
  have came (k : ℕ) (hk : k < 256974) : v'.came.getD k 0 = x.getD k 0 := by
    simp only [v', openedBy, List.getD_eq_getElem?_getD, List.getElem?_take, At.long, if_pos hk]
  step as ⟨i2, hi2⟩
  step with opened_loop hx i2 (by omega) s.opened ho as ⟨o, eo⟩
  have eo' : ints o.val = upTo At.bits v'.opened := by
    rw [eo, hi2]; exact upTo_congr fun k hk => by rw [Public.opened, came k (by omega)]
  have lo : o.val.length = 222784 := by simpa using congrArg List.length eo'
  step as ⟨i3, hi3⟩
  step with shift_loop hx i3 layout.LONG_MASKS (by omega) (by omega) s.shift hs as ⟨sh, esh⟩
  step as ⟨r1, r11, r12⟩
  step as ⟨s1, es1, ls1⟩
  step with gamma_opened_spec s1 v' (by
    rw [es1, List.slice, r11, r12, ints, List.map_take, List.map_drop, ← ints, eo', show At.bits = 222656 + 128 from rfl, upTo_add,
      List.drop_left' (by simp), List.take_of_length_le (by simp)]) as ⟨g, hg⟩
  rw [eL, hi3] at esh
  step with gamma_loop sh g _ _ esh hg as ⟨sh', esh'⟩
  step as ⟨s2, es2, ls2⟩
  step with fp_to_vec as ⟨om, eom⟩
  have hom : Holding om.val v'.omega := by
    rw [eom, es2, eL]; simp only [v', openedBy, Holding, nats, At.long, List.map_drop]; exact congrArg _ hx
  have lom : v'.omega.length = 12 := by simp [v', openedBy, lx, At.long]
  step with coin_loop om (by rw [hom.size_eq, lom]) as ⟨c1, hc1⟩
  step with Refine.MoulinUnaided.p_spec as ⟨p, hp⟩
  step with seeds_spec c1 p v' (by
    rw [hc1, Public.coin]; simp only [Holding, nats, List.map_take, Nat.mul_zero, List.drop_zero]; exact congrArg _ hom) hp as ⟨ρ, seed, e1, e2⟩
  step as ⟨s3, es3⟩
  refine spec_bind (to_vec_spec s3) fun tb etb => (spec_ok _).2 ⟨_, _, _, _, _, _, _, rfl, e2, eo', ?_, ?_, hom, lom, e1, by rw [etb, es3, to_slice_val]; exact e2⟩
  · convert esh' using 1
    refine upTo_congr fun k hk => ?_
    simp only [At.long, At.m] at hk
    rw [Public.shift, if_neg (by simp), came _ (by simp only [At.m]; omega)]
    congr 1
    exact if_congr (by simp only [At.gamma, At.m]; omega)
      (by rw [show At.m + k - At.gamma = k - 34060 by simp only [At.gamma, At.m]; omega]) rfl
  · obtain ⟨u, u', e⟩ := List.length_eq_two.1 lf
    simp only [e, List.getElem_cons_zero, List.getElem_cons_succ, c.1, c.2, Word] at w0 w1
    rw [e]; simp only [Holding, nats, List.map_cons, List.map_nil, w0, w1]
end Round24
end Refine.GraupelKeygen
