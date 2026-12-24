import Refine.Frazil.Statement.SecondDraw
import Refine.Frazil.Proof.Draw
import Refine.Frazil.Proof.Sources
/-! # The loops on the masks of a move -/
noncomputable section
namespace Refine.Frazil.Second
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.SeedEngine.Batch (bitK lanesOf)
open Refine.Mldsa (read)
open Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.Frazil.Sources (lend lendZ)
variable [X : Ext]

theorem readZ {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem cast32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by scalar_tac

theorem add_long_spec (W : Words64) (m : fixed.Masks) (s : Usize) (x : Slice U32) (w : U32) (hs : s.val < 32) (hx : x.val.length = 1280)
    (hl : 1280 * s.val + 1280 ≤ m.long.val.val.length) (hb : ∀ i < 1280, nth m.long.val.val (1280 * s.val + i) + nth x.val i * w.val < 2 ^ 64) :
    fixed.Masks.add_long m s x w ⦃ r => r.large = m.large ∧ r.long.val.val.length = m.long.val.val.length ∧ ∀ n, nth r.long.val.val n =
      nth m.long.val.val n + if 1280 * s.val ≤ n ∧ n < 1280 * s.val + 1280 then nth x.val (n - 1280 * s.val) * w.val else 0 ⦄ := by
  have big := usize_big
  unfold fixed.Masks.add_long fixed.Masks.add_long_loop
  refine index_loop _ (fun k (r : fixed.Masks) => r.large = m.large ∧ r.long.val.val.length = m.long.val.val.length ∧ ∀ n, nth r.long.val.val n =
      nth m.long.val.val n + if 1280 * s.val ≤ n ∧ n < 1280 * s.val + k then nth x.val (n - 1280 * s.val) * w.val else 0) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun n => by rw [if_neg (by simp)]; rfl⟩ ?_ ?_
  · rintro i it it' y hi nx ⟨a, l, p⟩
    have hi : i.val < 1280 := by simpa [hx] using hi
    simp only [fixed.Masks.add_long_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, readZ, lendZ, places_spec]
    step as ⟨u, hu⟩
    step as ⟨b, hb'⟩
    step as ⟨c, hc⟩
    step as ⟨v, hv⟩
    step as ⟨b2, hb2⟩
    step as ⟨c2, hc2⟩
    step as ⟨_, back, _, hback⟩
    have ev : v.val = nth m.long.val.val (1280 * s.val + i.val) := by
      have := p c.val
      rw [if_neg (by omega), Nat.add_zero, nth_get (by omega)] at this
      rw [hv, this, hc, hb']
    have eu : u.val = nth x.val i.val := by rw [hu, nth_get]
    have bd := hb i.val hi
    refine ⟨_, rfl, a, by simp [hback, l], fun n => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    split
    · subst n
      rw [add_mul64 _ _ _ (by rw [cast32, cast32, ev, eu]; exact bd), cast32, cast32, ev, eu, if_pos (by omega), hc2, hb2]
      simp
    · rw [p n]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' y nx h
    simp only [fixed.Masks.add_long_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hx] using h⟩

theorem add_large_spec (m : fixed.Masks) (x : Slice U64) (a b : U64) (h) (hx : x.val.length = 128) (hl : m.large.val.val.length ≤ 256)
    (hb : ∀ i < m.large.val.val.length, nth m.large.val.val i + nth x.val (i % 128) * (if i < 128 then a.val else b.val) < 2 ^ 128) :
    fixed.Masks.add_large m x (Array.make 2#usize [a, b] h) ⦃ r => r.long = m.long ∧ r.large.val.val.length = m.large.val.val.length ∧
      ∀ i < m.large.val.val.length, nth r.large.val.val i = nth m.large.val.val i + nth x.val (i % 128) * if i < 128 then a.val else b.val ⦄ := by
  have g := Proof.GAMMA_val
  unfold fixed.Masks.add_large fixed.Masks.add_large_loop
  simp only [readZ, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U128)) => z.val.val.length = m.large.val.val.length ∧
      ∀ i < m.large.val.val.length, nth z.val.val i = nth m.large.val.val i +
        if i < k then nth x.val (i % 128) * if i < 128 then a.val else b.val else 0)
    (fun z => z.val.val.length = m.large.val.val.length ∧ ∀ i < m.large.val.val.length,
      nth z.val.val i = nth m.large.val.val i + nth x.val (i % 128) * if i < 128 then a.val else b.val) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_)
    fun z hz => (spec_ok _).2 ⟨rfl, hz⟩
  · rintro i it it' y hi nx ⟨l, p⟩
    have hi : i.val < m.large.val.val.length := by simpa using hi
    simp only [fixed.Masks.add_large_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, readZ, lendZ]
    step as ⟨j, hj⟩
    have : j.val < 128 := by rw [hj, g]; omega
    step as ⟨u, hu⟩
    step as ⟨k, hk⟩
    have hk2 : k.val < 2 := by rw [hk, g]; omega
    step as ⟨w, hw⟩
    step as ⟨v, hv⟩
    step as ⟨_, back, _, hback⟩
    have ew : w.val = if i.val < 128 then a.val else b.val := by
      rw [g] at hk
      split
      · simp [hw, show k.val = 0 by omega, Array.make]
      · simp [hw, show k.val = 1 by omega, Array.make]
    have eu : u.val = nth x.val (i.val % 128) := by rw [hu, ← nth_get, hj, g]
    have ev : v.val = nth m.large.val.val i.val := by
      have := p i.val hi
      rw [if_neg (by omega), Nat.add_zero, nth_get (by omega)] at this
      rw [hv, this]
    refine ⟨_, rfl, by simp [hback, l], fun n hn => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    split
    · subst n
      rw [add_mul128 _ _ _ (by rw [ev, eu, ew]; exact hb _ hi), ev, eu, ew, if_pos (Nat.lt_succ_self _)]
    · rw [p n hn]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨l, p⟩
    simp only [fixed.Masks.add_large_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun i hi => by rw [p i hi, if_pos (by simpa using hi)]⟩

theorem reduce_masks (m : fixed.Masks) : fixed.Masks.reduce m ⦃ r =>
    (r.long.val.val.length = m.long.val.val.length ∧ ∀ i < m.long.val.val.length, nth r.long.val.val i = nth m.long.val.val i % q) ∧
    r.large.val.val.length = m.large.val.val.length ∧ ∀ i < m.large.val.val.length, nth r.large.val.val i = nth m.large.val.val i % P ⦄ := by
  unfold fixed.Masks.reduce fixed.Masks.reduce_loop0 fixed.Masks.reduce_loop1
  simp only [readZ, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U64)) => z.val.val.length = m.long.val.val.length ∧
      ∀ i < m.long.val.val.length, nth z.val.val i = if i < k then nth m.long.val.val i % q else nth m.long.val.val i)
    (fun z => z.val.val.length = m.long.val.val.length ∧ ∀ i < m.long.val.val.length, nth z.val.val i = nth m.long.val.val i % q)
    _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun z hz => ?_
  · rintro i it it' y hi nx ⟨l, p⟩
    have hi : i.val < m.long.val.val.length := by simpa using hi
    simp only [fixed.Masks.reduce_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, readZ, lendZ]
    step as ⟨v, hv⟩
    refine spec_bind (Refine.SeedEngine.Proof.reduce_word_spec v) fun u hu => ?_
    step as ⟨_, back, _, hback⟩
    have := p i.val hi
    rw [if_neg (by omega), nth_get (by omega), ← hv] at this
    refine ⟨_, rfl, by simp [hback, l], fun n hn => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    split
    · subst n; rw [cast32, hu, this, if_pos (by omega)]
    · rw [p n hn]; exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨l, p⟩
    simp only [fixed.Masks.reduce_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun i hi => by rw [p i hi, if_pos (by simpa using hi)]⟩
  refine spec_bind (index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U128)) => z.val.val.length = m.large.val.val.length ∧
      ∀ i < m.large.val.val.length, nth z.val.val i = if i < k then nth m.large.val.val i % P else nth m.large.val.val i)
    (fun z => z.val.val.length = m.large.val.val.length ∧ ∀ i < m.large.val.val.length, nth z.val.val i = nth m.large.val.val i % P)
    _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun z1 hz1 => (spec_ok _).2 ⟨hz, hz1⟩
  · rintro i it it' y hi nx ⟨l, p⟩
    have hi : i.val < m.large.val.val.length := by simpa using hi
    simp only [fixed.Masks.reduce_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, readZ, lendZ]
    step as ⟨v, hv⟩
    refine spec_bind (inP.2.2.1 v).1 fun u hu => ?_
    step as ⟨_, back, _, hback⟩
    have := p i.val hi
    rw [if_neg (by omega), nth_get (by omega), ← hv] at this
    refine ⟨_, rfl, by simp [hback, l], fun n hn => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    split
    · subst n; rw [widen, hu, this, if_pos (by omega)]
    · rw [p n hn]; exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨l, p⟩
    simp only [fixed.Masks.reduce_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun i hi => by rw [p i hi, if_pos (by simpa using hi)]⟩

theorem residues_spec {σ : Source} (R : Real X σ.aes) (hk : Seeded σ.keys) (pc : seed_engine.pieces.Pieces) (hp : Opens pc σ.keys σ.title)
    (a : Usize) (ha : a.val < σ.keys.sets.val.length) (words : Slice U64) (hw : WordsAt (σ.tape a.val) words.val 0 0 384) (x : Slice U32)
    (hx : x.val.length = 1280) : fixed.residues pc a words x ⦃ r => r.val.length = 1280 ∧ ∀ i < 1280, nth r.val i = σ.residue a.val i ⦄ := by
  have hq := Q_val
  have wl := hw.1
  have sp := (((Sources.hands R.words _ _ R.cipher _ hk).2 pc _ hp).2.2 a ha).2.2
  unfold fixed.residues fixed.residues_loop
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = 1280 ∧ ∀ i < k, nth r.val i = σ.residue a.val i) _ _ _ _ (by simp) ⟨hx, by simp⟩ ?_ ?_
  · rintro i it it' y hi nx ⟨l, p⟩
    have hi : i.val < 1280 := by simpa [hx] using hi
    simp only [fixed.residues_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, ct.open]
    step as ⟨i1, e1⟩
    step as ⟨u, hu⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨v, hv⟩
    step as ⟨y1, h1⟩
    have l1 : y1.val.length = 1280 := by simp [h1, l]
    step as ⟨z, hz⟩
    have ez : z.val = string (σ.tape a.val) i.val := by
      have w := hw.2 (i.val / 2) (by omega)
      rw [Nat.zero_add, nth_get (by omega)] at w
      rw [hz, ← nth_get, h1, Slice.set_val_eq, nth_set (by omega), if_pos rfl, Scalar.and_low (k := 23) rfl, UScalar.cast_val_eq, hv,
        Nat.shiftRight_eq_div_pow, hu, e4, e3, Nat.mod_mod_of_dvd _ (by norm_num [UScalarTy.numBits])]
      simp only [e1]
      rw [w, half_word _ 0 _ _ (by omega), string]; simp
    have keep : ∀ {r : List U32} {t : U32}, r = y.val.set i.val t → t.val = σ.residue a.val i.val → ∀ j < i.val + 1, nth r j = σ.residue a.val j :=
      fun e et j hj => by
        rw [e, nth_set (by omega)]
        split
        · subst j; exact et
        · exact p j (by omega)
    split
    · rename_i c
      have c : ¬ string (σ.tape a.val) i.val < q := by
        simp only [ge_iff_le, UScalar.le_equiv, decide_eq_true_eq] at c
        rw [ez, hq] at c; simp only [q]; omega
      refine spec_bind (sp i).1 fun w hw' => ?_
      step as ⟨s, hs⟩
      refine ⟨_, rfl, by simp [hs, l1], keep (t := w) (by simp [hs, h1]) ?_⟩
      rw [hw']; exact (if_neg c).symm
    · rename_i c
      have c : string (σ.tape a.val) i.val < q := by
        simp only [ge_iff_le, UScalar.le_equiv, decide_eq_true_eq] at c
        rw [ez, hq] at c; simp only [q]; omega
      refine (spec_ok _).2 ⟨_, rfl, l1, keep (by rw [h1, Slice.set_val_eq]) ?_⟩
      rw [hz, ← nth_get, h1, Slice.set_val_eq, nth_set (by omega), if_pos rfl] at ez
      rw [ez]; exact (if_pos c).symm
  · rintro it it' y nx h
    simp only [fixed.residues_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hx] using h⟩

end Refine.Frazil.Second
