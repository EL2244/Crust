import Refine.GlazeJoined.Proof.Ntt
/-! # The transform of size 64 on rows -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Finset
open Glaze (F Holds Canon fp)
open Glaze.Argument (Fps Rows eval)
open glaze_proof.field (Fp)

theorem setSlice_end {α : Type} (l s : List α) (a : ℕ) (h : a ≤ l.length) (hs : s.length = l.length - a) : l.setSlice! a s = l.take a ++ s := by
  simp [List.setSlice!, hs, Nat.add_sub_cancel' h, List.take_of_length_le hs.le]
/-- The values in blocks of B after m stages, by decimation in frequency. -/
def dif (a : ℕ → F) (w : F) (m B p : ℕ) : F := ∑ u ∈ range (2 ^ m), a (p % B + B * u) * w ^ ((p % B + B * u) * rev m (p / B))
theorem dif_step (a : ℕ → F) (w : F) (m h b t : ℕ) (ht : t < h) (hw : w ^ (h * 2 ^ m) = -1) :
    let g := dif a w m (2 * h); let p := 2 * h * b + t
    dif a w (m + 1) h p = g p + g (p + h) ∧ dif a w (m + 1) h (p + h) = (g p - g (p + h)) * w ^ (t * 2 ^ m) := by
  intro g p
  have h0 : 0 < h := by omega
  have d1 : p / h = 2 * b ∧ p % h = t := by
    rw [show p = h * (2 * b) + t by simp only [p]; ring]; exact Mldsa.Sponge.mul_add_div' h _ t ht
  have d2 : (p + h) / h = 2 * b + 1 ∧ (p + h) % h = t := by rw [Nat.add_div_right _ h0, Nat.add_mod_right]; omega
  have d3 : p / (2 * h) = b ∧ p % (2 * h) = t := Mldsa.Sponge.mul_add_div' _ _ t (by omega)
  have d4 : (p + h) / (2 * h) = b ∧ (p + h) % (2 * h) = t + h := by
    rw [show p + h = 2 * h * b + (t + h) by simp only [p]; ring]; exact Mldsa.Sponge.mul_add_div' _ _ _ (by omega)
  have r1 : rev (m + 1) (2 * b) = rev m b := by rw [rev]; simp
  have r2 : rev (m + 1) (2 * b + 1) = 2 ^ m + rev m b := by rw [rev, show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega, mul_one]
  simp only [g, dif, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2, r1, r2, pow_succ', sum_pairs, ← sum_add_distrib, ← sum_sub_distrib, sum_mul]
  refine ⟨sum_congr rfl fun u _ => ?_, sum_congr rfl fun u _ => ?_⟩
  · rw [show h * (2 * u) = 2 * h * u by ring, show t + h * (2 * u + 1) = t + h + 2 * h * u by ring]
  · have e (k : ℕ) : w ^ ((t + h * k) * (2 ^ m + rev m b)) = w ^ ((t + h * k) * rev m b) * w ^ (t * 2 ^ m) * (-1) ^ k := by
      rw [← hw, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [e, e, pow_succ (-1 : F), pow_mul (-1 : F), show h * (2 * u) = 2 * h * u by ring, show t + h * (2 * u + 1) = t + h + 2 * h * u by ring]
    simp only [neg_one_sq, one_pow]; ring

theorem fn_get {x : Slice Fp} {n g} (h : Fn x.val n g) (i : Usize) (hi : i.val < n) : Slice.index_usize x i ⦃ v => Canon v ∧ fp v = g i.val ⦄ := by
  have l : i.val < x.val.length := h.length ▸ hi
  step as ⟨v, hv⟩
  exact hv ▸ h.get l
theorem fn_put {x : Slice Fp} {n g} (h : Fn x.val n g) (i : Usize) (hi : i.val < n) (v : Fp) (c : Canon v) :
    Slice.update x i v ⦃ r => Fn r.val n (Function.update g i.val (fp v)) ⦄ := by
  have l : i.val < x.val.length := h.length ▸ hi
  step as ⟨r, hr⟩
  rw [hr, Slice.set_val_eq]; exact h.set _ c rfl

theorem butterflies_spec (x : Slice Fp) (L : ℕ) (f : ℕ → F) (hx : Fn x.val L f) (apart width : Usize) (w : Fp) (cw : Canon w)
    (h1 : width.val ≤ apart.val) (h2 : apart.val + width.val ≤ L) : tree.butterflies x apart width w ⦃ r => Fn r.val L fun n =>
      if n < width.val then f n + f (n + apart.val) else if apart.val ≤ n ∧ n < apart.val + width.val then (f (n - apart.val) - f n) * fp w else f n ⦄ := by
  unfold tree.butterflies
  have len := hx.length
  step with core.slice.Slice.split_at_mut.spec x apart (by simp; omega) as ⟨lo, hi, back, _, _, e1, e2, e3⟩
  have l0 : Fn lo.val apart.val f := by
    have := hx.slice 0 apart.val (by omega); simpa [e1] using this
  have h0 : Fn hi.val (L - apart.val) fun i => f (apart.val + i) := by
    have := hx.slice apart.val (L - apart.val) (by omega)
    rwa [List.take_of_length_le (by simp; omega), ← e2] at this
  refine spec_bind (Pₘ := fun (q : Slice Fp × Slice Fp) => Fn q.1.val apart.val (fun n => if n < width.val then f n + f (n + apart.val) else f n) ∧
    Fn q.2.val (L - apart.val) fun n => if n < width.val then (f n - f (apart.val + n)) * fp w else f (apart.val + n)) ?_ ?_
  · unfold tree.butterflies_loop
    refine index_loop _ (fun k (q : Slice Fp × Slice Fp) => Fn q.1.val apart.val (fun n => if n < k then f n + f (n + apart.val) else f n) ∧
      Fn q.2.val (L - apart.val) fun n => if n < k then (f n - f (apart.val + n)) * fp w else f (apart.val + n)) _ _ _ _ (by simp)
      ⟨by simpa using l0, by simpa using h0⟩ ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
      simp only [tree.butterflies_loop.body, e, bind_tc_ok]
      step with fn_get ha i (by omega) as ⟨u, cu, hu⟩
      step with fn_get hb i (by omega) as ⟨v, cv, hv⟩
      step as ⟨s, cs, hs⟩
      step with fn_put ha i (by omega) s cs as ⟨a', ha'⟩
      step as ⟨d, cd, hd⟩
      step as ⟨t, ct, ht⟩
      step with fn_put hb i (by omega) t ct as ⟨b', hb'⟩
      simp only [lt_self_iff_false, if_false] at hu hv
      refine ⟨_, rfl, ha'.congr fun n _ => ?_, hb'.congr fun n _ => ?_⟩ <;> rw [Function.update_apply] <;> split_ifs with c <;>
        first | omega | rfl | simp only [c, hs, ht, hd, hu, hv, add_comm i.val]
    · rintro it it' ⟨a, b⟩ e h
      simp only [tree.butterflies_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine (spec_ok _).2 ?_
    rw [(e3 a b ha.length (hb.length.trans (by rw [← len]))).1]
    have := Fn.append (g := fun n => if n < width.val then f n + f (n + apart.val) else
      if apart.val ≤ n ∧ n < apart.val + width.val then (f (n - apart.val) - f n) * fp w else f n) (ha.congr fun n hn => by
        rw [if_neg (show ¬ (apart.val ≤ n ∧ _) by omega)]) (hb.congr fun n hn => by
        rw [if_neg (show ¬ apart.val + n < width.val by omega), Nat.add_sub_cancel_left]
        exact if_congr (by omega) rfl rfl)
    rwa [Nat.add_sub_cancel' (by omega)] at this

/-- The 64 rows of x, each of W values, hold g. -/
def Flat (x : List Fp) (W : ℕ) (g : ℕ → ℕ → F) : Prop := Fn x (64 * W) fun n => g (n / W) (n % W)
theorem coset : tree.COSET.val = 64 := by unfold tree.COSET; rfl
theorem row_of {W n r : ℕ} (h0 : 0 < W) : n / W = r ↔ r * W ≤ n ∧ n < r * W + W := by
  rw [Nat.div_eq_iff h0]; omega

theorem pair_spec {β : Type} (k : Slice Fp → Result β) (post : β → Prop) (x : Slice Fp) (W : Usize) (g : ℕ → ℕ → F) (hx : Flat x.val W.val g) (hW : 0 < W.val ∧ W.val ≤ 256) (a d : Usize) (r h : ℕ)
    (ha : a.val = r * W.val) (hd : d.val = h * W.val) (h1 : 1 ≤ h) (h2 : r + h < 64) (w : Fp) (cw : Canon w)
    (hk : ∀ y : Slice Fp, (Flat y.val W.val fun p => if p = r then g r + g (r + h) else if p = r + h then (g r - g (r + h)) * fun _ => fp w else g p) →
      k y ⦃ post ⦄) :
    (do let (s, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice Fp) x { start := a }
        let s1 ← tree.butterflies s d W w
        k (back s1)) ⦃ post ⦄ := by
  have len := hx.length
  have b1 : (r + h + 1) * W.val ≤ 64 * W.val := Nat.mul_le_mul_right _ (by omega)
  have b2 : 1 * W.val ≤ h * W.val := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.add_mul] at b1
  step as ⟨s, back, e1, _, e2⟩
  have hs : Fn s.val (64 * W.val - a.val) fun i => g ((a.val + i) / W.val) ((a.val + i) % W.val) := by
    have := Fn.slice hx a.val (64 * W.val - a.val) (by omega)
    rwa [List.take_of_length_le (by simp; omega), ← e1] at this
  step with butterflies_spec s _ _ hs d W w cw (by omega) (by omega) as ⟨t, ht⟩
  refine hk _ ?_
  rw [e2, setSlice_end _ _ _ (by omega) (ht.length.trans (by rw [len]))]
  have := Fn.append (l := x.val.take a.val) (n := a.val) (g := fun n => (if n / W.val = r then g r + g (r + h) else
    if n / W.val = r + h then (g r - g (r + h)) * fun _ => fp w else g (n / W.val)) (n % W.val))
    (by simpa using (Fn.slice hx 0 a.val (by omega)).congr fun n hn => by
          rw [if_neg (by rw [row_of hW.1]; omega), if_neg (by rw [row_of hW.1, Nat.add_mul]; omega), Nat.zero_add])
    (ht.congr fun n hn => by
      have k1 : (a.val + (n + d.val)) / W.val = (a.val + n) / W.val + h ∧ (a.val + (n + d.val)) % W.val = (a.val + n) % W.val := by
        rw [← Nat.add_assoc, hd, Nat.add_mul_div_right _ _ hW.1, Nat.add_mul_mod_self_right]; simp
      by_cases c1 : n < W.val
      · have q : (a.val + n) / W.val = r := by rw [row_of hW.1]; omega
        rw [if_pos c1, if_pos q, k1.1, k1.2, q]; rfl
      · have q : (a.val + n) / W.val ≠ r := by rw [Ne, row_of hW.1]; omega
        rw [if_neg c1, if_neg q]
        by_cases c2 : d.val ≤ n ∧ n < d.val + W.val
        · have q1 : (a.val + n) / W.val = r + h := by rw [row_of hW.1, Nat.add_mul]; omega
          have q2 : (a.val + (n - d.val)) / W.val = r := by rw [row_of hW.1]; omega
          have q3 : (a.val + (n - d.val)) % W.val = (a.val + n) % W.val := by
            rw [show a.val + n = a.val + (n - d.val) + h * W.val by omega, Nat.add_mul_mod_self_right]
          rw [if_pos c2, if_pos q1, q1, q2, q3]; rfl
        · rw [if_neg c2, if_neg (by rw [row_of hW.1, Nat.add_mul]; omega)])
  rwa [Nat.add_sub_cancel' (by omega)] at this

variable (W : Usize) (hW : 0 < W.val ∧ W.val ≤ 256) (pw : Slice Fp) (w : F) (hp : Fn pw.val 32 (w ^ ·))
include hW hp
/-- One stage with blocks of 2 h: the rows below 2 h b + k and their partners are done. -/
theorem block_spec (x : Slice Fp) (g g' : ℕ → ℕ → F) (h b : Usize) (m : ℕ) (hm : h.val * 2 ^ m = 32) (hb : b.val < 2 ^ m)
    (step : ∀ t < h.val, let p := 2 * h.val * b.val + t; g' p = g p + g (p + h.val) ∧ g' (p + h.val) = (g p - g (p + h.val)) * fun _ => w ^ (t * 2 ^ m))
    (hx : Flat x.val W.val fun p => if p < 2 * h.val * b.val then g' p else g p) :
    tree.transform_loop0_loop0_loop0 ⟨0#usize, h⟩ x W pw h b ⦃ y => Flat y.val W.val fun p => if p < 2 * h.val * (b.val + 1) then g' p else g p ⦄ := by
  unfold tree.transform_loop0_loop0_loop0
  have h0 : 0 < h.val := Nat.pos_of_ne_zero fun z => by simp [z] at hm
  have top : 2 * h.val * (b.val + 1) ≤ 64 := by
    have := Nat.mul_le_mul_left (2 * h.val) (show b.val + 1 ≤ 2 ^ m from hb); rw [Nat.mul_assoc 2 h.val (2 ^ m)] at this; omega
  rw [Nat.mul_succ] at top ⊢
  generalize hB : 2 * h.val * b.val = B at *
  refine index_loop _ (fun k (y : Slice Fp) => Flat y.val W.val fun p => if p < B + k ∨ B + h.val ≤ p ∧ p < B + h.val + k then g' p else g p) _ _ _ _ (by simp)
    (Fn.congr hx fun n _ => congrFun (if_congr (by simp) rfl rfl) _) ?_ ?_
  · intro k it it' y hk e hy
    simp only [tree.transform_loop0_loop0_loop0.body, e, bind_tc_ok]
    have c := coset
    have km : k.val * 2 ^ m < 32 := by rw [← hm]; exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    have e1 : i1.val = 2 ^ m := by rw [h1, hi, c, show 64 / 2 = h.val * 2 ^ m from hm.symm, Nat.mul_div_cancel_left _ h0]
    step as ⟨i2, h2⟩
    · rw [e1]; scalar_tac
    step with fn_get hp i2 (by rw [h2, e1]; exact km) as ⟨v, cv, hv⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    · rw [h3, hB]; scalar_tac
    rw [h3, hB] at h4
    step as ⟨i5, h5⟩
    have b5 : i5.val * W.val ≤ 64 * 256 := Nat.mul_le_mul (by omega) hW.2
    have b7 : h.val * W.val ≤ 64 * 256 := Nat.mul_le_mul (by omega) hW.2
    step as ⟨i6, h6⟩
    have d : ∃ i7, h * W = ok i7 ∧ i7.val = h.val * W.val := by
      have := Usize.mul_spec (x := h) (y := W) (by scalar_tac)
      exact (spec_imp_exists this)
    obtain ⟨i7, e7, h7⟩ := d
    simp only [e7, bind_tc_ok]
    refine pair_spec (fun x1 => ok (ControlFlow.cont (it', x1))) _ y W _ hy hW i6 i7 i5.val h.val h6 h7 h0 (by omega) v cv fun z hz =>
      (spec_ok _).2 ⟨z, rfl, Fn.congr hz fun n _ => congrFun ?_ _⟩
    obtain ⟨s1, s2⟩ := step k.val hk
    rw [h5, h4, hv, h2, e1, if_neg (show ¬ (B + k.val < B + k.val ∨ _) by omega), if_neg (show ¬ (B + k.val + h.val < B + k.val ∨ _) by omega)]
    split_ifs with c1 c2 c3 <;> first | omega | rfl | rw [c1, s1] | rw [c3, s2]
  · intro it it' y e hy
    simp only [tree.transform_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, Fn.congr hy fun n _ => ?_⟩
    exact congrFun (if_congr (by omega) rfl rfl) _

theorem stage_spec (x : Slice Fp) (g g' : ℕ → ℕ → F) (h n : Usize) (m : ℕ) (hm : h.val * 2 ^ m = 32) (hn : n.val = 2 ^ m)
    (step : ∀ b < 2 ^ m, ∀ t < h.val, let p := 2 * h.val * b + t
      g' p = g p + g (p + h.val) ∧ g' (p + h.val) = (g p - g (p + h.val)) * fun _ => w ^ (t * 2 ^ m)) (hx : Flat x.val W.val g) :
    tree.transform_loop0_loop0 ⟨0#usize, n⟩ x W pw h ⦃ y => Flat y.val W.val g' ⦄ := by
  unfold tree.transform_loop0_loop0
  refine index_loop _ (fun b (y : Slice Fp) => Flat y.val W.val fun p => if p < 2 * h.val * b then g' p else g p) _ _ _ _ (by simp)
    (by simpa using hx) ?_ ?_
  · intro b it it' y hb e hy
    simp only [tree.transform_loop0_loop0.body, e, bind_tc_ok]
    exact spec_bind (block_spec W hW pw w hp y g g' h b m hm (hn ▸ hb) (step _ (hn ▸ hb)) hy) fun z hz => (spec_ok _).2 ⟨z, rfl, hz⟩
  · intro it it' y e hy
    simp only [tree.transform_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, Fn.congr hy fun i hi => congrFun (if_pos ?_) _⟩
    rw [hn, Nat.mul_assoc, hm, Nat.div_lt_iff_lt_mul hW.1]; exact hi
/-- Row r ends with the values at the power of w whose exponent is r with its six bits reversed. -/
theorem transform_spec (hw : w ^ 32 = -1) (x : Slice Fp) (g : ℕ → ℕ → F) (hx : Flat x.val W.val g) :
    tree.transform x W pw ⦃ y => Flat y.val W.val fun r c => ∑ u ∈ range 64, g u c * w ^ (u * rev 6 r) ⦄ := by
  unfold tree.transform tree.transform_loop0
  have c := coset
  step as ⟨h, hh⟩
  refine loop.spec_decr_nat (fun q => q.2.val) (fun q => ∃ m ≤ 6, q.2.val = 2 ^ (6 - m) / 2 ∧
    Flat q.1.val W.val fun r c => dif (g · c) w m (2 ^ (6 - m)) r) _ _ _ ?_ ⟨0, by omega, by dsimp only; omega, ?_⟩
  · rintro ⟨y, h⟩ ⟨m, hm, h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold tree.transform_loop0.body
    split
    · have h0 : 1 ≤ h.val := by scalar_tac
      have m6 : m < 6 := by by_contra z; rw [show m = 6 by omega] at h1; omega
      have e1 : h.val * 2 ^ m = 32 ∧ 2 ^ (6 - m) = 2 * h.val ∧ 2 ^ (6 - (m + 1)) = h.val := by rw [h1]; interval_cases m <;> simp
      step as ⟨i, hi⟩
      step as ⟨n, hn⟩
      refine spec_bind (stage_spec W hW pw w hp y _ (fun r c => dif (g · c) w (m + 1) h.val r) h n m e1.1
        (by rw [hn, hi, c, show 64 / 2 = h.val * 2 ^ m from e1.1.symm, Nat.mul_div_cancel_left _ h0]) (fun b _ t ht => ?_) h2) fun z hz => ?_
      · rw [e1.2.1]
        exact ⟨funext fun c => (dif_step _ w m h.val b t ht (e1.1 ▸ hw)).1, funext fun c => (dif_step _ w m h.val b t ht (e1.1 ▸ hw)).2⟩
      · step as ⟨h', hh'⟩
        exact ⟨⟨m + 1, by omega, by rw [hh', e1.2.2], e1.2.2 ▸ hz⟩, by omega⟩
    · have m6 : m = 6 := by
        have : h.val = 0 := by scalar_tac
        rw [this] at h1; interval_cases m <;> simp at h1 ⊢
      subst m6
      exact (spec_ok _).2 (Fn.congr h2 fun n _ => by simp [dif, Nat.mod_one])
  · refine Fn.congr hx fun n hn => ?_
    have : n / W.val < 64 := by rw [Nat.div_lt_iff_lt_mul hW.1]; exact hn
    simp [dif, rev, Nat.mod_eq_of_lt this]

end Refine.GlazeJoined.Tree
