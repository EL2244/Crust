import Refine.FrazilRobust.Statement.Rebuild
import Refine.FrazilRobust.Proof.Batch.Base
import Refine.SeedEngine.Proof.Small
import Refine.SeedEngine.Proof.ListsK
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Fq
import Refine.MoulinCore.Proof.Pick.Filter
import Refine.MoulinCore.Proof.Fips.Ball
import Refine.Frazil.Proof.Draw.Modulus
/-! # T(c), its public part, and the image of a point -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open _root_.MoulinCores (Chal)
open _root_.MoulinTables.Two (near weigh)

theorem elK_low (x : U64) (b : Bool) (h : x.val = b.toNat) :
    elK (Array.make 4#usize [x, 0#u64, 0#u64, 0#u64] : Array U64 4#usize) = (b.toNat : K) := by
  cases b <;> simp [elK, wide, nats, Nat.ofDigits, h]
theorem dot_range {T R : Type} [Inhabited T] [CommRing R] (φ : T → R) {a b : List T} {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    dot (a.map φ) (b.map φ) = ∑ i ∈ range n, φ a[i]! * φ b[i]! := by
  letI : Inhabited R := ⟨0⟩
  rw [SeedEngine.Proof.Residue.dot_eq _ _ (n := n) (by simp [ha, hb])]
  exact sum_congr rfl fun i hi => by have := mem_range.1 hi; simp [ha, hb, this]
theorem embed_spec {m : ℕ} (z : Array seed_engine.k.K 8#usize) (a : U8) (hm : Degree m) (hz : ArePowers m z) (ha : a.val < 2 ^ m) :
    list.embed z a ⦃ r => elK r = inE m a.val ⦄ := by
  have h8 : m ≤ 8 := by rcases hm with h | h | h <;> omega
  unfold list.embed list.embed_loop
  refine spec_bind (fill_loop _ (fun c x => elK x = ((a.val.testBit c).toNat : K)) _ _ _ (by simp) (by simp) ?_ ?_) fun bits ⟨hb, _⟩ => ?_
  · intro c it it' x _ hc e _ _
    simp only [list.embed_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hw : w.val = a.val := by rw [hw]; scalar_tac
    have hv : v.val = (a.val.testBit c.val).toNat := by
      rw [hv, UScalar.val_and, hu, hw, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    step as ⟨y, hy⟩
    exact ⟨_, elK_low v _ hv, by rw [hy]⟩
  · intro it it' x e
    simp [list.embed_loop.body, e]
  · simp only [lift, bind_tc_ok]
    refine spec_mono (SeedEngine.Proof.dotK_spec _ _ (by simp)) fun r hr => ?_
    rw [hr, elsK, elsK, dot_range elK (n := 8) (by simp) (by simp), inE, SeedEngine.Proof.digits_eq _ ha]
    simp only [Array.val_to_slice]
    rw [← sum_subset (f := fun c => elK z.val[c]! * elK bits.val[c]!) (range_subset_range.2 h8) fun c hc hc' => by
      rw [SeedEngine.Proof.power_at hz (mem_range.1 hc), if_neg (by simpa using hc'), zero_mul]]
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.1 hc
    rw [SeedEngine.Proof.power_at hz (by omega), if_pos this, hb c (by simp) (by simp; omega), mul_comm]

theorem ints_at {n : ℕ} {l : List I64} {c : Fin n → ℤ} (h : IntsAre l c) (i : Fin n) : (l[i.val]!).val = c i := by
  have hl : i.val < l.length := h.length ▸ i.isLt
  have := congrArg (·[i.val]?) h
  simp only [ints, List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, List.getElem?_eq_getElem hl, Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos l i.val hl]; exact this
theorem twice_le {c : Chal} (h : Sparse c) (k : Fin 256) : |Common.Negacyclic.mul c (Common.Negacyclic.conj c) k| ≤ 49 := by
  rw [Common.Negacyclic.mul_comm', Common.Negacyclic.mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ?_).trans h.2)
  have b : |Common.Negacyclic.conj c (k - e)| ≤ 1 := by unfold Common.Negacyclic.conj; split <;> simp [h.1]
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  split <;> simpa using b
theorem sparse_ball (hash : Bytes) : Sparse (ballOf hash) := by
  have t := Common.sampleInBall_trit (H hash)
  refine ⟨fun i => by rcases t i with e | e | e <;> simp [ballOf, e], ?_⟩
  have : ∑ i, |ballOf hash i| = (#{k | Common.sampleInBall (H hash) k ≠ 0} : ℤ) := by
    rw [card_filter]; push_cast
    exact sum_congr rfl fun i _ => by rcases t i with e | e | e <;> simp [ballOf, e]
  rw [this]; exact_mod_cast Common.sampleInBall_count _
/-- The sum of w i x i, with the factor 2 after place 256. -/
theorem form_sum (W : Words64) (c cc : Slice I64) (u g : Slice U64) (w : ℕ → ℤ) (x : ℕ → ℕ) (hu : u.val.length = 256) (hg : g.val.length ≤ 128)
    (hc : 256 ≤ c.val.length) (hcc : g.val.length ≤ cc.val.length) (hw : ∀ i < 256 + g.val.length, |w i| ≤ 49 ∧ x i < P ∧
      if i < 256 then w i = (c.val[i]!).val ∧ x i = (u.val[i]!).val else w i = (cc.val[i - 256]!).val ∧ x i = (g.val[i - 256]!).val) :
    list.form c cc u g ⦃ r => IsP r (∑ i ∈ range (256 + g.val.length), ((if 256 < i then 2 else 1) * w i : ℤ) * (x i : Fp)) ⦄ := by
  have hP : P < 2 ^ 49 := by decide
  unfold list.form list.form_loop
  step as ⟨n, hn⟩
  have hn : n.val = 256 + g.val.length := by scalar_tac
  refine spec_bind (index_loop _ (fun k (s : U128) => s.val ≤ k * 2 ^ 56 ∧ (s.val : Fp) = ∑ i ∈ range k, ((if 256 < i then 2 else 1) * w i : ℤ) * (x i : Fp))
    (fun s => s.val < 2 ^ 110 ∧ (s.val : Fp) = ∑ i ∈ range n.val, ((if 256 < i then 2 else 1) * w i : ℤ) * (x i : Fp)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    obtain ⟨w1, w2, w3⟩ := hw i.val (by omega)
    simp only [list.form_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (Pₘ := fun (y : I64 × U64) => y.1.val = w i.val ∧ y.2.val = x i.val) ?_ ?_
    · split
      · have c1 : i.val < 256 := by scalar_tac
        rw [if_pos c1, getElem!_pos c.val _ (by omega), getElem!_pos u.val _ (by omega)] at w3
        simp only [sat c i (by omega), sat u i (by omega), bind_tc_ok, spec_ok, w3, and_self]
      · have c1 : ¬ i.val < 256 := by scalar_tac
        step as ⟨a, ha⟩
        have ha : a.val = i.val - 256 := by scalar_tac
        rw [sat cc a (by omega), bind_tc_ok]
        step as ⟨b, hb⟩
        have hb : b.val = a.val := by scalar_tac
        rw [if_neg c1, ← ha, getElem!_pos cc.val _ (by omega), getElem!_pos g.val _ (by omega)] at w3
        simp only [sat g b (by omega), bind_tc_ok, spec_ok, w3, hb, and_self]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    simp only [uncurry_apply_pair]
    refine spec_bind (Pₘ := fun (v : U64) => v.val ≤ P ∧ (v.val : Fp) * (w i.val).natAbs = w i.val * x i.val) ?_ fun v ⟨v1, v2⟩ => ?_
    · split
      · have neg : w i.val < 0 := by scalar_tac
        step with largeP_spec as ⟨p, hp⟩
        have ev : (core.num.U64.wrapping_sub p b).val = P - x i.val := by
          simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, hp, hb]; omega
        rw [ev, Nat.cast_sub w2.le, ZMod.natCast_self, ← Int.cast_natCast (R := Fp) (Int.natAbs _), Int.ofNat_natAbs_of_nonpos neg.le]
        exact ⟨by omega, by push_cast; ring⟩
      · have pos : 0 ≤ w i.val := by scalar_tac
        rw [spec_ok, hb, ← Int.cast_natCast (R := Fp) (Int.natAbs _), Int.natAbs_of_nonneg pos, mul_comm]
        exact ⟨w2.le, rfl⟩
    have et : (UScalar.cast_fromBool .U64 (decide (i > u.len))).val = if 256 < i.val then 1 else 0 := by
      by_cases c1 : 256 < i.val
      · rw [decide_eq_true (by scalar_tac), if_pos c1]; rfl
      · rw [decide_eq_false (by scalar_tac), if_neg c1]; rfl
    have : (UScalar.cast_fromBool .U64 (decide (i > u.len))).val ≤ 1 := by rw [et]; split <;> omega
    step as ⟨t, ht⟩
    have ab : (⟨BitVec.ofNat 64 a.val.natAbs⟩ : U64).val = (w i.val).natAbs := by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, ha]; exact Nat.mod_eq_of_lt (by have := abs_le.1 w1; omega)
    simp only [core.num.I64.unsigned_abs, bind_tc_ok]
    have w4 : (w i.val).natAbs ≤ 49 := by have := abs_le.1 w1; omega
    have b1 : t.val * (w i.val).natAbs ≤ 2 * 49 := Nat.mul_le_mul (by omega) w4
    refine spec_bind (U64.mul_spec (x := t) (by rw [ab]; scalar_tac)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ab] at hy
    have b2 : v.val * y.val ≤ 2 ^ 49 * 98 := Nat.mul_le_mul (by omega) (by omega)
    have es : (core.num.U128.wrapping_add s (core.num.U128.wrapping_mul (UScalar.cast .U128 v) (UScalar.cast .U128 y))).val = s.val + v.val * y.val := by
      simp only [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, Scalar.size_eq,
        U64.cast_U128_val_eq, UScalarTy.numBits]
      omega
    rw [es, sum_range_succ, ← h2, hy, ht, et]
    refine ⟨by rw [← et, ← ht, ← hy]; omega, ?_⟩
    push_cast
    split_ifs <;> simp [← v2, mul_assoc] <;> ring
  · rintro it it' s e ⟨h1, h2⟩
    simp only [list.form_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by omega, h2⟩
  · rintro s ⟨h1, h2⟩
    refine spec_mono (Large.reduceP_spec s h1) fun r hr => ⟨hr ▸ Nat.mod_lt _ (by decide), ?_⟩
    rw [resP, hr, ZMod.natCast_mod, h2, hn]
theorem form_spec (W : Words64) (c cc : Slice I64) (u g : Slice U64) (y : Chal) (hc : IntsAre c.val y) (hy : Sparse y) (hu : Sized 256 P u.val)
    (hg : IntsAre cc.val (Common.Negacyclic.mul y (Common.Negacyclic.conj y)) ∧ Sized 128 P g.val ∨ g.val = []) :
    list.form c cc u g ⦃ r => IsP r (formOn y ((nats u.val)[·]!) ((nats g.val)[·]!)) ⦄ := by
  have lg : g.val.length ≤ 128 ∧ g.val.length ≤ cc.val.length := by
    rcases hg with ⟨a, b⟩ | e
    · rw [a.length, b.1]; omega
    · simp [e]
  refine spec_mono (form_sum W c cc u g (fun i => if i < 256 then (c.val[i]!).val else (cc.val[i - 256]!).val)
    (fun i => if i < 256 then (u.val[i]!).val else (g.val[i - 256]!).val) hu.1 lg.1 hc.length.ge lg.2 fun i hi => ?_) fun r hr => ?_
  · by_cases c1 : i < 256
    · simp only [c1, if_true, and_self, and_true]
      exact ⟨by rw [ints_at hc ⟨i, c1⟩]; exact (hy.1 _).trans (by norm_num), Large.redP_get hu.2 i⟩
    · simp only [c1, if_false, and_self, and_true]
      rcases hg with ⟨a, b⟩ | e
      · exact ⟨by rw [ints_at a ⟨i - 256, by omega⟩]; exact twice_le hy _, Large.redP_get b.2 _⟩
      · simp [e] at hi; omega
  · convert hr using 1
    rw [formOn, weigh, sum_range_add, sum_range (n := 256)]
    refine congrArg₂ _ (sum_congr rfl fun i _ => by
      rw [if_neg (show ¬ 256 < i.val by omega), if_pos i.isLt, if_pos i.isLt, ints_at hc i, nats_get, one_mul]) ?_
    rcases hg with ⟨a, b⟩ | e
    · rw [b.1, sum_range]
      refine sum_congr rfl fun i _ => ?_
      have := ints_at a (i.castLE (by norm_num))
      simp only [Fin.val_castLE] at this
      rw [if_neg (show ¬ 256 + i.val < 256 by omega), if_neg (show ¬ 256 + i.val < 256 by omega), Nat.add_sub_cancel_left, this, nats_get,
        MoulinTables.Two.weight]
      by_cases z : i = 0
      · subst z; rfl
      · rw [if_neg z, if_pos (by have : i.val ≠ 0 := fun c => z (Fin.ext c); omega)]
    · simp [e, nats]
theorem forms : Forms := fun W => ⟨form_spec W, sparse_ball, fun _ z a => embed_spec z a⟩

theorem shl_spec (n : Usize) (h : n.val < 64) : (1#u64 <<< n : Result U64) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  step as ⟨r, hr⟩
  have := Nat.pow_lt_pow_right (a := 2) (by norm_num) h
  rw [hr, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using this)]
variable [X : Ext] {aes : Cipher}
theorem ball_spec (S : Sound aes) (hash : Array U8 48#usize) : moulin_core.fips.ball hash ⦃ r => IntsAre r.val (ballOf (bytes hash.val)) ⦄ := by
  have := Refine.Moulin.Fips.ball_spec (X := X.toFrazil.toMoulinCore) hash
  rwa [show X.toFrazil.toMoulinCore.H = H by rw [S.hashes]; rfl] at this
omit X in
theorem scaled_near {x} (h : IsModulus x P) (a b : U64) {n : ℕ} (hb : b.val = 2 ^ n) (ha : a.val < 2 ^ n) :
    frazil.draw.Modulus.scaled x a b ⦃ r => IsP r (near P (a.val : ZMod (2 ^ n)) : ℕ) ⦄ :=
  spec_mono (Draw.scaled_spec h a b (by rw [hb]; positivity)) fun r hr => ⟨hr ▸ Nat.mod_lt _ (by decide), by
    rw [resP, hr, ZMod.natCast_mod, near, ZMod.val_cast_of_lt ha, hb]⟩
theorem number_told_spec (S : Sound aes) (hash : Array U8 48#usize) (u : Slice U32) (o : U32) (hu : Sized 256 (2 ^ 17) u.val) (ho : o.val < 2 ^ 22) :
    rebuild.number_told hash u o ⦃ r => IsP r (numberTold (bytes hash.val) (nats u.val) o.val) ⦄ := by
  unfold rebuild.number_told rebuild.number_told_loop
  step with largeP_spec as ⟨p, hp⟩
  refine spec_bind (Draw.new_spec S.words p (by rw [hp]; decide) (by rw [hp]; decide)) fun m hm => ?_
  rw [hp] at hm
  step with ball_spec S hash as ⟨c, hc⟩
  refine spec_bind (list_loop _ resP (fun i => (near P ((nats u.val)[i]! : ZMod (2 ^ 17)) : ℕ)) (·.val < P) _ _ rfl ?_ ?_) fun v ⟨v1, v2⟩ => ?_
  · intro i it it' x hi e lx
    have hi : i.val < u.val.length := by simpa using hi
    have := hu.1
    simp only [rebuild.number_told_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat u i hi, lift]
    step as ⟨b, hb⟩
    refine spec_bind (scaled_near hm _ b (n := 17) (by rw [hb]; simp [U64.size, U64.numBits]) (by simpa using hu.2 _ (List.getElem_mem hi))) fun y hy => ?_
    step as ⟨x', hx'⟩
    exact ⟨_, _, rfl, hx', by rw [hy.2, nats_at hi]; simp, hy.1⟩
  · intro it it' x e
    simp only [rebuild.number_told_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  have lv : v.val.length = 256 := by simpa [hu.1] using congrArg List.length v1
  simp only [lift, bind_tc_ok]
  refine spec_bind (form_spec S.words _ _ _ _ _ (by simpa using hc) (sparse_ball _) (by simpa using ⟨lv, v2⟩) (.inr rfl)) fun f hf => ?_
  refine spec_bind (shl_spec _ (by simp)) fun b hb => ?_
  refine spec_bind (scaled_near hm _ b (n := 22) (by rw [hb, CIRCLE_val]) (by simpa using ho)) fun y hy => ?_
  refine spec_mono (Large.addP_spec f y hf.1 hy.1) fun r hr => ?_
  convert hr using 1
  rw [hf.2, hy.2, numberTold, formOn, formOn]
  refine congrArg₂ _ (congrArg₂ _ (funext fun i => ?_) (funext fun i => by simp [nats, show (Std.Array.empty U64).val = [] from rfl])) (by simp)
  have := congrArg (·[i.val]?) v1
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < v.val.length by omega), Slice.len_val, Slice.length, hu.1,
    List.getElem?_range i.isLt, Option.map_some, Option.some.injEq] at this
  rw [deref_val, nats_at (l := v.val) (by omega), ← this]; rfl

end Refine.FrazilRobust.Proof.Parts
