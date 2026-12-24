import Refine.Pingo.Proof.Names.Commit
import Refine.Mldsa.Proof.Sample
/-! # Masks, locks and the challenge -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Mldsa (AllRed Poly)

theorem Nm.halves_loop (v : Std.Array U8 2560#usize) (i : Usize) (h : i.val < 256) :
    names.shift_loop0_loop0_loop0 ⟨0#usize, 5#usize⟩ v i 0#u64 0#u64 ⦃ x y =>
      x.val = number (((bytes v.val).drop (10 * i.val)).take 5) ∧ y.val = number (((bytes v.val).drop (10 * i.val + 5)).take 5) ⦄ := by
  unfold names.shift_loop0_loop0_loop0
  have lv : v.val.length = 2560 := v.property
  refine index_loop _ (fun j s => s.1.val = number (((bytes v.val).drop (10 * i.val)).take j) ∧
    s.2.val = number (((bytes v.val).drop (10 * i.val + 5)).take j)) _ _ _ _ (by simp) (by simp [number]) ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e ⟨h1, h2⟩
    have hj : j.val < 5 := hj
    simp only [names.shift_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨s, hs, _⟩
    step as ⟨a', ha'⟩
    step as ⟨a5, ha5⟩
    step as ⟨b', hb'⟩
    step as ⟨c', hc'⟩
    step as ⟨d', hd'⟩
    step as ⟨s', hs', _⟩
    refine ⟨_, rfl, Nm.or_byte v.val _ _ (by omega) (by omega) x s h1 ?_, Nm.or_byte v.val _ _ (by omega) (by omega) y s' h2 ?_⟩
    · rw [hs, hc, hd]; simp only [hb, ha]
    · rw [hs', hc', hd']; simp only [hb', ha5, ha']
  · rintro it it' ⟨x, y⟩ e h
    simpa [names.shift_loop0_loop0_loop0.body, e] using h
theorem Nm.number_ten (l : Bytes) (a : ℕ) (h : a + 10 ≤ l.length) :
    number ((l.drop a).take 10) = number ((l.drop a).take 5) + 2 ^ 40 * number ((l.drop (a + 5)).take 5) := by
  have e : (l.drop a).take 10 = (l.drop a).take 5 ++ (l.drop (a + 5)).take 5 := by
    rw [← List.drop_drop, ← List.take_add]
  have n : ((l.drop a).take 5).length = 5 := by simp; omega
  rw [e, number, List.map_append, Nat.ofDigits_append, List.length_map, n]
  rfl

/-- The word at place i of polynomial l. -/
def Nm.wordAt (z : List Poly) (l i : ℕ) : ℕ := ((z[l]!).val[i]!).val
theorem Nm.row_loop (up : Bool) (z : Slice Poly) (high : U32) (v : Std.Array U8 2560#usize) (l : Usize) (hl : l.val < z.length)
    (hh : high.val = 2 ^ 40 % Fips204.q) (hz : ∀ i < 256, Nm.wordAt z.val l.val i < Fips204.q) :
    names.shift_loop0_loop0 ⟨0#usize, 256#usize⟩ up z high v l ⦃ r => r.length = z.length ∧ (∀ k ≠ l.val, r.val[k]! = z.val[k]!) ∧
      ∀ i < 256, Nm.wordAt r.val l.val i < Fips204.q ∧ (Nm.wordAt r.val l.val i : Fq) = if up then
        (Nm.wordAt z.val l.val i : Fq) + (number (((bytes v.val).drop (10 * i)).take 10) : ℕ) else
        (Nm.wordAt z.val l.val i : Fq) - (number (((bytes v.val).drop (10 * i)).take 10) : ℕ) ⦄ := by
  unfold names.shift_loop0_loop0
  refine index_loop _ (fun j (r : Slice Poly) => r.length = z.length ∧ (∀ k ≠ l.val, r.val[k]! = z.val[k]!) ∧
    (∀ i, j ≤ i → Nm.wordAt r.val l.val i = Nm.wordAt z.val l.val i) ∧
    ∀ i < j, Nm.wordAt r.val l.val i < Fips204.q ∧ (Nm.wordAt r.val l.val i : Fq) = if up then
        (Nm.wordAt z.val l.val i : Fq) + (number (((bytes v.val).drop (10 * i)).take 10) : ℕ) else
        (Nm.wordAt z.val l.val i : Fq) - (number (((bytes v.val).drop (10 * i)).take 10) : ℕ)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e ⟨r1, r2, r3, r4⟩
    have hi : i.val < 256 := hi
    have lv : v.val.length = 2560 := v.property
    have q0 : 0 < Fips204.q := by decide
    simp only [names.shift_loop0_loop0.body, e, bind_tc_ok]
    step with Nm.halves_loop v i hi as ⟨x, y, hx, hy⟩
    have b5 : ∀ a, number (((bytes v.val).drop a).take 5) < 2 ^ 52 := fun a =>
      (number_lt _).trans_le ((Nat.pow_le_pow_right (by norm_num) (List.length_take_le 5 _)).trans (by norm_num))
    step with Mldsa.reduce_spec y (hy ▸ b5 _) as ⟨a, ha⟩
    step with Mldsa.mul_spec a high (ha ▸ Nat.mod_lt _ q0) (hh ▸ Nat.mod_lt _ q0) as ⟨b, b1, b2⟩
    step with Mldsa.reduce_spec x (hx ▸ b5 _) as ⟨c, hc⟩
    step with Mldsa.add_spec b c b1 (hc ▸ Nat.mod_lt _ q0) as ⟨m, m1, m2⟩
    have vm : (m.val : Fq) = (number (((bytes v.val).drop (10 * i.val)).take 10) : ℕ) := by
      rw [m2, b2, ha, hc, hh, Nm.number_ten _ _ (by simp; omega), ← hx, ← hy]
      simp only [show Fips204.q = Common.q from rfl, ZMod.natCast_mod]
      push_cast; ring
    refine spec_bind (Pₘ := fun w => w.val < Fips204.q ∧ (w.val : Fq) = if up then (Nm.wordAt z.val l.val i.val : Fq) + m.val
      else (Nm.wordAt z.val l.val i.val : Fq) - m.val) ?_ fun w ⟨w1, w2⟩ => ?_
    · have old := r3 i.val le_rfl
      have lt := hz i.val hi
      rw [← old] at lt ⊢
      cases up <;> simp only [Bool.false_eq_true, if_false, if_true]
      all_goals
        step as ⟨p, hp⟩
        step with Mldsa.read_spec p i (by simpa using hi) as ⟨u, hu⟩
        have eu : u.val = Nm.wordAt r.val l.val i.val := by rw [hu, hp, Nm.bang_eq]; rfl
        rw [← eu] at lt ⊢
      · exact Mldsa.sub_spec u m lt m1
      · exact Mldsa.add_spec u m lt m1
    · step as ⟨p, put, hp, hput⟩
      step as ⟨p', hp'⟩
      have at' : ∀ j, Nm.wordAt (put p').val l.val j = if j = i.val then w.val else Nm.wordAt r.val l.val j := fun j => by
        rw [Nm.wordAt, hput, Slice.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac), if_pos rfl, hp', Mldsa.set_get _ _ _ _ (by simpa using hi),
          hp, Nm.bang_eq]
        split_ifs <;> rfl
      refine ⟨_, rfl, by simp [hput, r1], fun k hk => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hput, Slice.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac), if_neg hk]; exact r2 k hk
      · rw [at', if_neg (by omega)]; exact r3 j (by omega)
      · rw [at']
        split_ifs with c
        · subst c; exact ⟨w1, by rw [w2, vm, if_pos ‹_›]⟩
        · subst c; exact ⟨w1, by rw [w2, vm, if_neg ‹_›]⟩
        · simpa [*] using r4 j (by omega)
        · simpa [*] using r4 j (by omega)
  · intro it it' r e ⟨r1, r2, _, r4⟩
    simp only [names.shift_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, r1, r2, r4⟩

theorem shift_spec {f i} (s) (up) (z : Slice Poly) (hs : Gives s f i) (hl : z.length = 5) (hz : AllRed z.val 5) :
    names.shift s up z ⦃ s' r => Gives s' f (i + 12800) ∧ r.length = 5 ∧ AllRed r.val 5 ∧
      flat r.val = if up then flat z.val + vector f i else flat z.val - vector f i ⦄ := by
  unfold names.shift
  step as ⟨a, ha, _⟩
  have va : a.val = 2 ^ 40 := by rw [ha]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  step with Mldsa.reduce_spec a (by omega) as ⟨high, hh⟩
  rw [va] at hh
  refine spec_bind (Pₘ := fun t => Gives t.1 f (i + 2560 * 5) ∧ t.2.1.length = 5 ∧ ∀ l < 5, ∀ x < 256, Nm.wordAt t.2.1.val l x < Fips204.q ∧
    (Nm.wordAt t.2.1.val l x : Fq) = if up then (Nm.wordAt z.val l x : Fq) + (number (read f (i + 10 * (256 * l + x)) 10) : ℕ)
      else (Nm.wordAt z.val l x : Fq) - (number (read f (i + 10 * (256 * l + x)) 10) : ℕ)) ?_ ?_
  · unfold names.shift_loop0
    refine index_loop _ (fun j t => Gives t.1 f (i + 2560 * j) ∧ t.2.1.length = 5 ∧ (∀ l, j ≤ l → t.2.1.val[l]! = z.val[l]!) ∧
      ∀ l < j, ∀ x < 256, Nm.wordAt t.2.1.val l x < Fips204.q ∧
      (Nm.wordAt t.2.1.val l x : Fq) = if up then (Nm.wordAt z.val l x : Fq) + (number (read f (i + 10 * (256 * l + x)) 10) : ℕ)
        else (Nm.wordAt z.val l x : Fq) - (number (read f (i + 10 * (256 * l + x)) 10) : ℕ)) _ _ _ _ (by simp) 
      ⟨by simpa using hs, hl, fun _ _ => rfl, fun l h => absurd h (by simp)⟩ ?_ ?_
    · rintro l it it' ⟨t, w, b⟩ hi e ⟨t1, t2, t3, t4⟩
      have hi : l.val < 5 := by rw [← hl]; simpa using hi
      dsimp only at t1 t2 t3 t4
      simp only [names.shift_loop0.body, e, bind_tc_ok, lift, Array.to_slice_mut]
      step with Mldsa.squeeze_spec t _ t1 as ⟨t', y, y1, y2, y3⟩
      have lb : b.to_slice.val.length = 2560 := by simp
      rw [lb] at y1 y2 y3
      have eb : (b.from_slice y).val = y.val := by simp [Array.from_slice, y1]
      have old : ∀ x, Nm.wordAt w.val l.val x = Nm.wordAt z.val l.val x := fun x => by rw [Nm.wordAt, t3 _ le_rfl]; rfl
      step with Nm.row_loop up w high (b.from_slice y) l (by omega) hh (fun x hx => old x ▸ hz.2 _ hi x hx) as ⟨r, r1, r2, r3⟩
      refine ⟨_, rfl, by simpa [Nat.mul_succ, Nat.add_assoc] using y3, r1.trans t2, fun k hk => ?_, fun k hk x hx => ?_⟩
      · exact (r2 k (by omega)).trans (t3 k (by omega))
      · by_cases c : k = l.val
        · subst c
          have := r3 x hx
          rwa [eb, y2, Nm.read_part _ _ _ _ _ (by omega), old, show i + 2560 * l.val + 10 * x = i + 10 * (256 * l.val + x) by ring] at this
        · have : Nm.wordAt r.val k x = Nm.wordAt w.val k x := by rw [Nm.wordAt, r2 k c]; rfl
          dsimp only
          rw [this]; exact t4 k (by omega) x hx
    · rintro it it' ⟨t, w, b⟩ e ⟨t1, t2, _, t4⟩
      simp only [names.shift_loop0.body, e, bind_tc_ok]
      have : z.len.val = 5 := by simpa using hl
      rw [this] at t1 t4
      exact (spec_ok _).2 ⟨_, rfl, t1, t2, t4⟩
  · rintro ⟨t, w, b⟩ ⟨t1, t2, t3⟩
    dsimp only at t1 t2 t3 ⊢
    step with Nm.wipe_array b
    refine ⟨t1, t2, ⟨t2.ge, fun l hl' x hx => (t3 l hl' x hx).1⟩, funext fun x => ?_⟩
    have e := (t3 (x.val / 256) (by omega) (x.val % 256) (by omega)).2
    rw [Nat.div_add_mod] at e
    have v : vector f i x = (number (read f (i + 10 * x.val) 10) : ℕ) := by
      have := number_lt (read f (i + 10 * x.val) 10)
      rw [show (read f (i + 10 * x.val) 10).length = 10 by simp [Mldsa.read]] at this
      simp only [vector, Seeds.vector, Fin.ofNat]
      rw [Nat.mod_eq_of_lt (this.trans_le (by norm_num))]
    cases up <;> simp only [Bool.false_eq_true, if_false, if_true, Pi.add_apply, Pi.sub_apply, v] at e ⊢ <;> exact e

theorem challenge_spec (h : Slice U8) (hh : 48 ≤ h.length) : names.challenge h ⦃ c x =>
    let y := Common.sampleInBall fun i => Fips204.real.H ((bytes h.val).take 48) i.val
    Mldsa.Red c ∧ (∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = y k) ∧ IntsAre x.val y ⦄ := by
  unfold names.challenge names.challenge_loop
  simp only [params.FORMAT, glaze.params.Format.set, bind_tc_ok]
  step with Mldsa.challenge_common h hh as ⟨c, c1, c2, c3⟩
  refine spec_bind (fill_loop _ (fun j y => y.val = Common.modpm (c.val[j]!).val Fips204.q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 256 := hi
    simp only [names.challenge_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec c i hi as ⟨p, hp⟩
    step with Mldsa.centre_spec p (hp ▸ c1 _ hi) as ⟨u, hu⟩
    step as ⟨z, hz⟩
    exact ⟨IScalar.cast .I64 u, by rw [← hp, ← hu]; simp, by rw [hz]⟩
  · intro it it' y e
    simp [names.challenge_loop.body, e]
  · rintro r ⟨hr, -⟩
    refine (spec_ok _).2 ⟨c1, fun k => ?_, ?_⟩
    · have := congrFun c3 k
      rwa [Mldsa.rq_get] at this
    · refine List.ext_getElem (by rw [ints_length, List.length_ofFn]; exact r.property) fun k h1 h2 => ?_
      have hk : k < 256 := by rwa [List.length_ofFn] at h2
      have := congrFun c2 ⟨k, hk⟩
      simp only [ints, List.getElem_map, List.getElem_ofFn]
      rw [Nm.bang_eq, hr k (by simp) hk]
      refine Eq.trans ?_ this
      show _ = (Mldsa.centre1 (Mldsa.rq c))[k]
      rw [Mldsa.centre1, Vector.getElem_map, Mldsa.rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (c1 k hk)]

end Refine.Pingo
