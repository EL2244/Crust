import Refine.SeedEngine.Proof.Primes.Base
/-! # The entries of a star modulo P -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

/-- The lane that lane b of s meets in row i, with its sign. -/
def met (x : List U64) (b i : ℕ) : Fp := (if b + i < 256 then 1 else -1) * resP x[(b + i) % 256]!
theorem met_spec (x : Slice U64) (b i : Usize) (hx : RedP x.val) (lx : 256 ≤ x.val.length) (hb : b.val < 256) (hi : i.val < 256) :
    check.primes.met x b i ⦃ r => r.val ≤ wideP ∧ resP r = met x.val b.val i.val ⦄ := by
  have := @usize_big
  unfold check.primes.met met
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (slice_at_spec x i2 (by omega)) fun lane el => ?_
  rw [e2, e1] at el
  have lt : lane.val < wideP := el ▸ redP_get hx _
  step as ⟨i3, e3⟩
  split <;> rename_i c
  · have c : b.val + i.val < 256 := by scalar_tac
    exact (spec_ok _).2 ⟨lt.le, by rw [if_pos c, one_mul, el]⟩
  · have c : ¬ b.val + i.val < 256 := by scalar_tac
    refine spec_bind primeP_spec fun p hp => (spec_ok _).2 ?_
    have e : (core.num.U64.wrapping_sub p lane).val = wideP - lane.val := by
      simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, hp]
      rw [wideP_eq] at lt ⊢; omega
    refine ⟨by omega, ?_⟩
    rw [if_neg c, ← el, resP, e, Nat.cast_sub lt.le, ZMod.natCast_self, resP]; ring

theorem turned_spec (x : Slice U64) (b : Usize) (each : Slice prime.Six) (hx : RedP x.val) (lx : 256 ≤ x.val.length) (hb : b.val < 256)
    (he : RedSix each.val) (le : each.val.length ≤ 256) : check.primes.turned x b each ⦃ r =>
      IsSix r (∑ i ∈ range each.val.length, (elsSix each.val).getD i 0 * inSix (met x.val b.val i)) ⦄ := by
  have red : ∀ i < each.val.length, RedP (each.val[i]!).val := fun i hi => by rw [getElem!_pos each.val i hi]; exact he _ (List.getElem_mem hi)
  unfold check.primes.turned check.primes.turned_loop0 check.primes.turned_loop1
  refine spec_bind (Pₘ := fun t : Array U128 6#usize => ∀ a < 6, Prime.Summed each.val.length
    (∑ i ∈ range each.val.length, met x.val b.val i * resP (each.val[i]!).val[a]!) t.val[a]!) ?_ fun t ht => ?_
  · refine index_loop _ (fun k (t : Array U128 6#usize) => ∀ a < 6, Prime.Summed k
      (∑ i ∈ range k, met x.val b.val i * resP (each.val[i]!).val[a]!) t.val[a]!) _ _ _ _ (by simp) (fun a ha => ?_) ?_ ?_
    · have z : ((Array.repeat 6#usize 0#u128).val[a]!).val = 0 := by rw [Array.repeat_val]; exact replicate_zero rfl _ _
      exact ⟨by rw [z]; exact Nat.zero_le _, by rw [z]; simp⟩
    · intro i it it' t hi e ht
      have hi : i.val < each.val.length := by simpa using hi
      simp only [check.primes.turned_loop0.body, e, bind_tc_ok]
      refine spec_bind (met_spec x b i hx lx hb (by omega)) fun lane ⟨l1, l2⟩ => ?_
      simp only [lift, bind_tc_ok]
      unfold check.primes.turned_loop0_loop0
      refine spec_bind (fill_loop _ (fun a v => Prime.Summed (i.val + 1)
        (∑ j ∈ range (i.val + 1), met x.val b.val j * resP (each.val[j]!).val[a]!) v) _ _ t (by simp) (by simp) ?_ ?_)
        fun t' h' => (spec_ok _).2 ⟨_, rfl, fun a ha => h'.1 a (by simp) ha⟩
      · intro a it it' z _ ha e _ hz
        have ha : a.val < 6 := ha
        simp only [check.primes.turned_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (at_spec z a ha) fun u eu => spec_bind (slice_at_spec each i hi) fun v ev => spec_bind (at_spec v a ha) fun w ew => ?_
        simp only [lift, bind_tc_ok]
        rw [hz _ (.inr le_rfl)] at eu
        subst eu ev ew
        refine spec_bind (Array.update_spec z a _ (by simpa using ha)) fun _ e => (spec_ok _).2 ⟨_, ?_, congrArg (fun o => cont (it', o)) e⟩
        rw [sum_range_succ, ← l2]
        exact (ht _ ha).add (by omega) _ _ l1 (redP_get (red _ hi) _).le
      · intro it it' z e
        simp [check.primes.turned_loop0_loop0.body, e]
    · intro it it' t e ht
      simp only [check.primes.turned_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using ht⟩
  refine spec_bind (each_six _ (fun o => o) (fun a v => IsP v (∑ i ∈ range each.val.length, met x.val b.val i * resP (each.val[i]!).val[a]!))
    _ ?_ ?_) fun r h => (spec_ok _).2 (isSix_of _ h ?_)
  · intro a it it' o ha e _
    simp only [check.primes.turned_loop1.body, e, bind_tc_ok]
    refine spec_bind (at_spec t a ha) fun u eu => ?_
    obtain ⟨h1, h2⟩ := eu ▸ ht _ ha
    have big : wideP * wideP < 2 ^ 98 := by decide
    have : each.val.length * (wideP * wideP) ≤ 256 * 2 ^ 98 := Nat.mul_le_mul le big.le
    refine spec_bind (reduceP u (by omega)) fun v hv => ?_
    exact spec_bind (Array.update_spec o a v (by simpa using ha)) fun _ e => (spec_ok _).2 ⟨v, h2 ▸ hv, by rw [e]⟩
  · intro it it' o e
    simp [check.primes.turned_loop1.body, e]
  · simp only [inSix, map_sum, map_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [elsSix, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, ← getElem!_pos each.val i hi, elSix, sum_mul]
    exact sum_congr rfl fun a _ => by rw [inSix]; ring

theorem each_spec (w : Slice prime.Six) (n : Usize) (hw : RedSix w.val) (hl : upto n.val 6 ≤ w.val.length) (hn : n.val ≤ 256) :
    prime.Six.Insts.Seed_engineCheckBig.star_loop0 ⟨0#usize, n⟩ w (alloc.vec.Vec.new prime.Six) ⦃ r =>
      Grown [] r.val ((List.range n.val).map (weightP (elsSix w.val))) ⦄ := by
  have := @usize_big
  have := le_mul_upto n.val (b := 6) (by omega)
  unfold prime.Six.Insts.Seed_engineCheckBig.star_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec prime.Six) => Grown [] r.val ([] ++ (List.range k).map (weightP (elsSix w.val))))
    _ _ _ _ (by simp) (grown_self _) ?_ ?_
  · intro i it it' r hi e hr
    simp only [prime.Six.Insts.Seed_engineCheckBig.star_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (slice_is (sixes_self hw) i1 (by omega)) fun a ha => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (unit_spec i2 (by omega)) fun u hu => spec_bind (timesSix a u ha hu) fun p hp => ?_
    rw [e1, e2] at hp
    exact spec_bind (push_next r p hr hp (by simp; omega)) fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' r e hr
    simp only [prime.Six.Insts.Seed_engineCheckBig.star_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem star_spec (W : Words64) {s : store.Store} {L : Line} (w : Slice prime.Six) (x y : alloc.vec.Vec prime.Six) (hw : RedSix w.val)
    (hl : upto L.count.val 6 ≤ w.val.length) (lx : x.val.length < 2 ^ 60) (ly : y.val.length < 2 ^ 60) {a : Wire × Wire}
    (ha : L.form.star = some a) {p : ℕ} (hp : p ≤ 32) (hc : L.count.val ≤ 256) (h1 : HasP s.points.val a.1.val (256 * p))
    (h2 : HasP s.points.val a.2.val (256 * p)) : prime.Six.Insts.Seed_engineCheckBig.star s L w x y ⦃ x' y' =>
      Grown x.val x'.val ((List.range (256 * p)).map (turnedP (elsSix w.val) L.count.val (wordAt Six s.points.val a.1.val))) ∧
      Grown y.val y'.val ((List.range (256 * p)).map (wordAt Six s.points.val a.2.val)) ⦄ := by
  have := umax W
  obtain ⟨a1, a2⟩ := a
  unfold prime.Six.Insts.Seed_engineCheckBig.star
  rw [ha]
  refine point_words s a1 h1.1.1 fun u eu => point_words s a2 h2.1.1 fun v ev => spec_bind (each_spec w _ hw hl hc) ?_
  rintro each ⟨_, rfl, he, ee⟩
  have lu : u.val.length = 256 * p := eu ▸ h1.1.2
  have lv : v.val.length = 256 * p := ev ▸ h2.1.2
  have le : each.val.length = L.count.val := by simpa [elsSix] using congrArg List.length ee
  simp only [wordAt_eq, ← eu, ← ev]
  unfold prime.Six.Insts.Seed_engineCheckBig.star_loop1
  refine index_loop _ (fun k (t : alloc.vec.Vec prime.Six × alloc.vec.Vec prime.Six) =>
    Grown x.val t.1.val ([] ++ (List.range k).map (turnedP (elsSix w.val) L.count.val (word u.val))) ∧
    Grown y.val t.2.val ([] ++ (List.range k).map (word v.val))) _ _ _ _ (by simp) ⟨grown_self _, grown_self _⟩ ?_ ?_
  · rintro k it it' ⟨c, d⟩ hk e ⟨hc', hd⟩
    have hk : k.val < 256 * p := by simpa [lv] using hk
    simp only [prime.Six.Insts.Seed_engineCheckBig.star_loop1.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨t, et, lt⟩
    step as ⟨i2, e2⟩
    have ru : RedP u.val := eu ▸ h1.2
    refine spec_bind (turned_spec t i2 each.deref (fun z hz => ru z (List.mem_of_mem_drop (et ▸ hz))) (by rw [et, List.length_drop]; omega)
      (by omega) (by rw [deref_val]; exact he) (by rw [deref_val]; omega)) fun z hz => ?_
    refine spec_bind (push_next c z hc' ?_ (by simp; omega)) fun c' hc' => spec_bind one_spec fun o ho => ?_
    · rw [deref_val, le, ee] at hz
      convert hz using 1
      refine sum_congr rfl fun j hj => ?_
      rw [getD_range_map, if_pos (mem_range.1 hj), met, inSix_mul, et, e2, e1, ei, word_eq]
      congr 2
      · split <;> simp [inSix]
      · simp [List.getElem!_eq_getElem?_getD]
    refine spec_bind (slice_at_spec v k (by omega)) fun l el => ?_
    refine spec_bind (scaleSix o l ho (isP_self (el ▸ redP_get (ev ▸ h2.2) _))) fun q hq => ?_
    refine spec_bind (push_next d q hd (by rwa [one_mul, el, ← word_eq] at hq) (by simp; omega)) fun d' hd' => (spec_ok _).2 ⟨_, rfl, hc', hd'⟩
  · rintro it it' ⟨c, d⟩ e h
    simp only [prime.Six.Insts.Seed_engineCheckBig.star_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lv] using h⟩

theorem dot_turned (w : List Six) (count p : ℕ) (x y : ℕ → Six) :
    dot ((List.range (256 * p)).map (turnedP w count x)) ((List.range (256 * p)).map y) =
      ∑ i ∈ range count, weightP w i * starAt p x y 0 i := by
  rw [dot_getD _ _ (n := 256 * p) (by simp), sum_congr rfl fun k hk => by
    rw [getD_range_map, getD_range_map, if_pos (mem_range.1 hk), if_pos (mem_range.1 hk)], Nat.mul_comm 256,
    SeedEngine.Proof.Check.sum_blocks]
  simp only [turnedP, starAt, sum_mul, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => sum_congr rfl fun i _ => ?_
  have hb := mem_range.1 hb
  rw [show (l * 256 + b) % 256 = b by omega, show l * 256 + b - b = 256 * (p * 0 + l) by omega, show l * 256 + b = 256 * l + b by omega]
  ring

end Refine.SeedEngine.Batch.Words.Primes
