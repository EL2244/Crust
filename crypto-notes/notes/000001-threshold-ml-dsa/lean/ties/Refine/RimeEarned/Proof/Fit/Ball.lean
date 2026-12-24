import Refine.RimeEarned.Proof.Spectrum
import Refine.Mldsa.Proof.SampleBall
/-! # SampleInBall, and the challenge less its constant term -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Refine.Mldsa (read_spec set_get)
open Refine.Mldsa.Sample (Balls after_succ after_weight repeat_get)
attribute [local irreducible] ballAfter
namespace Balled
theorem ball_ball {P : Params} (hP : P.tau ≤ 64) {ct z} (h : φ.ball P ct = some z) : Ternary P.tau z := by
  obtain ⟨e, v⟩ := (sampleInBall_eq_some (p := P) hP ct z).1 h
  obtain ⟨w1, ws⟩ := after_weight P.tau (φ.shake ct) 256
  have c (i : ℕ) (hi : i < 256) : co z i = (ballAfter P.tau (φ.shake ct) 256).1 i := by rw [co_eq z hi]; exact v ⟨i, hi⟩
  refine ⟨fun i hi => ?_, ?_⟩
  · have := w1 i; rw [c i hi]; omega
  · rw [sum_congr rfl fun i hi => by rw [c i (mem_range.1 hi)]]
    have e : (ballAfter P.tau (φ.shake ct) 256).2 = 256 := e
    omega

theorem ball_loop_spec (tau : Usize) (ht : tau.val ≤ 64) (bs : Array U8 256#usize) (f : ℕ → Fin 256)
    (hb : ∀ k < 256, (bs.val[k]!).val = (f k).val) :
    pick.ball_loop { start := 8#usize, «end» := 256#usize } tau bs (Array.repeat 256#usize 0#u32) 0#usize
      ⦃ r => Balls tau.val f 256 r.1 r.2.val ⦄ := by
  unfold pick.ball_loop
  refine range_loop _ 256 (fun t s => 8 ≤ t ∧ Balls tau.val f t s.1 s.2.val) _ _ _ (by simp) (by simp) ⟨le_rfl, ?_, ?_, ?_⟩ ?_ ?_
  · simp [ballAfter]
  · simp
  · intro k hk
    rw [repeat_get (n := 256#usize) _ (by simpa using hk)]
    simp [ballAfter]
  · rintro i it it' ⟨c, n⟩ hi e ⟨h8, he, hn, hv⟩
    dsimp only at he hn hv ⊢
    simp only [pick.ball_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step with Word.of_u8 as ⟨j, hj⟩
    have hyf : y.val = (f i.val).val := by rw [← hb _ hi, hy, getElem!_pos]
    have hjv : j.val = (f i.val).val := by rw [hj, ← hyf]
    have st := after_succ tau.val f h8
    split
    · rename_i c1
      have c1' : n.val < tau.val := by scalar_tac
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      split
      · rename_i c2
        have c2' : j.val ≤ i2.val := by scalar_tac
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨c1, hc1⟩
        step as ⟨i6, h6⟩
        step as ⟨i7, h7⟩
        step as ⟨i8, h8'⟩
        step as ⟨i9, h9⟩
        step as ⟨i10, h10⟩
        step with Refine.Mldsa.Sample.unit_spec as ⟨i11, h11⟩
        step as ⟨a, ha⟩
        step as ⟨n1, hn1⟩
        have hj2 : j.val < 256 := by omega
        have hi5 : i5.val < 256 := by omega
        have h7' : i7.val = (f (n.val / 8)).val := by rw [← hb _ (by omega), ← h6, h7, getElem!_pos]
        have sg : i10.val = 1 ↔ (f (n.val / 8)).val.testBit (n.val % 8) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, h10, UScalar.val_and, h9, Nat.shiftRight_eq_div_pow, h7', h8']
          exact Nat.and_one_is_mod _ ▸ Iff.rfl
        refine ⟨_, rfl, by omega, ?_⟩
        unfold Balls
        rw [st, ballStep, if_pos ⟨by omega, by omega⟩]
        refine ⟨by dsimp only; omega, by dsimp only; omega, fun k hk => ?_⟩
        rw [ha, set_get _ _ _ _ (by simpa using hj2), hc1, set_get _ _ _ _ (by simpa using hi5)]
        dsimp only
        have e1 : (k = (f i.val).val) ↔ k = j.val := by omega
        have e2 : (k = 256 - tau.val + n.val) ↔ k = i5.val := by omega
        rw [he, Nat.add_sub_cancel_left]
        simp only [Function.update_apply, e1, e2]
        by_cases d1 : k = j.val
        · subst d1; rw [if_pos rfl, if_pos rfl, h11]; simp only [sg]
        · rw [if_neg d1, if_neg d1]
          by_cases d2 : k = i5.val
          · rw [if_pos d2, if_pos d2, h3, ← getElem!_pos, hv _ hj2, hjv]
          · rw [if_neg d2, if_neg d2]; exact hv k hk
      · rename_i c2
        have c2' : i2.val < j.val := by scalar_tac
        exact (WP.spec_ok _).2 ⟨_, rfl, by omega, by unfold Balls; rw [st, ballStep, if_neg (by omega)]; exact ⟨he, hn, hv⟩⟩
    · rename_i c1
      have c1' : tau.val ≤ n.val := by scalar_tac
      exact (WP.spec_ok _).2 ⟨_, rfl, by omega, by unfold Balls; rw [st, ballStep, if_neg (by omega)]; exact ⟨he, hn, hv⟩⟩
  · rintro it ⟨c, n⟩ e ⟨_, h⟩
    simp only [pick.ball_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem first_get {o : ℕ → Fin 256} {n : ℕ} {l : List U8} (h : bytes l = first o n) {k : ℕ} (hk : k < n) :
    (l[k]!).val = (o k).val := by
  have hl : l.length = n := by rw [← bytes_length, h, first_length]
  have e := congrArg (fun x : Bytes => x[k]?) h
  simp only [bytes, first, List.getElem?_map, List.getElem?_range hk, List.getElem?_eq_getElem (hl ▸ hk : k < l.length),
    Option.map_some, Option.some.injEq] at e
  rw [getElem!_pos l k (hl ▸ hk), ← e, byte_val]

theorem ball_spec (C : Laws φ) {P : Params} (hP : P.tau ≤ 64) (ct) (tau : Usize) (ht : tau.val = P.tau) :
    pick.ball ct tau ⦃ (Option.Rel (fun c z => Red c ∧ rq c = toRq z ∧ Ternary P.tau z) · (φ.ball P (bytes ct.val))) ⦄ := by
  unfold pick.ball
  step as ⟨s0, back, hs0, hback⟩
  have l0 : s0.length = 256 := by rw [Slice.length, hs0]; exact Aeneas.Std.Array.property _
  refine spec_bind (C.shake256 ct s0) fun s1 hr => ?_
  rw [l0] at hr
  have hl : s1.val.length = 256 := by rw [← bytes_length, hr, first_length]
  have hbs : ∀ k < 256, ((back s1).val[k]!).val = (φ.shake (bytes ct.val) k).val := fun k hk => by
    rw [hback, Array.from_slice_val _ _ (by rw [hl]; rfl), first_get hr hk]
  step with ball_loop_spec tau (ht ▸ hP) (back s1) _ hbs as ⟨c, n, hc⟩
  rw [ht] at hc
  have e := Balls.ends (P := P) (X := ⟨φ.shake, φ.shake⟩) (b := Mldsa.used) (M := bytes ct.val) hc hP
  have v := Balls.value (P := P) (X := ⟨φ.shake, φ.shake⟩) (b := Mldsa.used) (M := bytes ct.val) hc hP
  split
  · rename_i d
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (e.1 (by rw [d, ht]))
    rw [spec_ok, show φ.ball P (bytes ct.val) = some z from hz]
    exact .some ⟨hc.red, v z hz, ball_ball hP hz⟩
  · rename_i d
    have : φ.ball P (bytes ct.val) = none := Option.not_isSome_iff_eq_none.1 fun k => d (UScalar.eq_of_val_eq ((e.2 k).trans ht.symm))
    rw [spec_ok, this]; exact .none

theorem co_set (z : R) (v : ℤ) {i} (hi : i < 256) : co (z.set 0 v) i = if i = 0 then v else co z i := by
  rw [co_eq _ hi, co_eq _ hi, Vector.getElem_set]; simp only [eq_comm]
theorem ball_of_set {n} {w : R} (hw : Ternary n w) (h0 : co w 0 = 1) : Ternary (n - 1) (w.set 0 0) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [co_set _ _ hi]; split
    · simp
    · exact hw.1 i hi
  · have := hw.2
    rw [sum_range_succ'] at this ⊢
    rw [co_set _ _ (by norm_num), if_pos rfl, sum_congr rfl fun i hi => by
      rw [co_set _ _ (by have := mem_range.1 hi; omega), if_neg (Nat.succ_ne_zero i)]]
    rw [h0] at this
    simp only [Int.natAbs_one, Int.natAbs_zero] at this ⊢
    omega
theorem short_ball (hP : ρ.P.tau ≤ 64) {ct z} (h : short φ ρ ct = some z) :
    Ternary (ρ.P.tau - 1) z ∧ co z 0 = 0 ∧ φ.ball ρ.P ct = some (z.set 0 1) := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨e, h0⟩ := Option.filter_eq_some_iff.1 hw
  have h0 : co w 0 = 1 := by simpa using h0
  refine ⟨ball_of_set (ball_ball hP e) h0, by rw [co_set _ _ (by norm_num), if_pos rfl], ?_⟩
  rw [e, Vector.set_set, ← h0, co_eq _ (by norm_num), Vector.set_getElem_self]
theorem short_spec (C : Laws φ) (hP : ρ.P.tau ≤ 60) (ct) (tau : Usize) (ht : tau.val = ρ.P.tau) :
    pick.short ct tau ⦃ (Option.Rel IsBall · (short φ ρ (bytes ct.val))) ⦄ := by
  unfold pick.short short
  refine spec_bind (ball_spec C (P := ρ.P) (by omega) ct tau ht) fun o ho => ?_
  cases e : φ.ball ρ.P (bytes ct.val) with
  | none => rw [e] at ho; cases ho; simp
  | some w =>
    rw [e] at ho; cases ho with | @some c _ hz => ?_
    obtain ⟨hr, hq, hw⟩ := hz
    simp only [branch_some, bind_tc_ok]
    have word {i} (hi : i < 256) : ((c.val[i]!).val : ℤ) = co w i % q := by
      have e := congrArg (·[i]) hq
      simp only [Mldsa.rq, toRq, Vector.getElem_ofFn, Vector.getElem_map] at e
      rw [co_eq w hi, ← ZMod.val_intCast, ← e, ZMod.val_natCast, Nat.mod_eq_of_lt (hr i hi)]
    refine spec_bind (read_spec c 0#usize (by simp)) fun i ei => ?_
    have v0 : (i.val : ℤ) = co w 0 % q := by rw [ei]; exact word (by norm_num)
    have q0 : (q : ℤ) = 8380417 := rfl
    have iff : i = 1#u32 ↔ co w 0 = 1 := by
      rw [UScalar.eq_equiv]
      have := hw.1 0 (by norm_num)
      rw [q0] at v0
      show i.val = 1 ↔ _
      constructor <;> intro <;> omega
    by_cases d : co w 0 = 1
    · rw [if_neg (by simp [iff.2 d])]
      step as ⟨a, ha⟩
      rw [Option.filter_some, if_pos (by simpa using d)]
      refine .some ⟨fun k hk => ?_, ?_, (ball_of_set hw d).ball (by omega)⟩
      · rw [ha, set_get _ _ _ _ (by simp)]; split
        · decide
        · exact hr k hk
      · ext k hk
        have e := congrArg (·[k]) hq
        simp only [Mldsa.rq, toRq, Vector.getElem_ofFn, Vector.getElem_map, Vector.getElem_set] at e ⊢
        rw [ha, set_get _ _ _ _ (by simp)]
        by_cases k0 : k = 0
        · subst k0; simp
        · rw [if_neg (by simpa using k0), if_neg (Ne.symm k0), e]
    · rw [if_pos (by simpa using fun h => d (iff.1 h)), Option.filter_some, if_neg (by simpa using d)]
      exact (spec_ok _).2 .none
end Balled
end Refine.RimeEarned
