import Refine.GlazeLasting.Proof.Session.Project
/-! # The reply to Project -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64)
open Refine.MoulinUnaided (secret_new secret_deref)
open MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Wire (Came coinOf unpack formOf)
open MoulinUnaided.Ring (big wrap wrap_eq)

theorem shl_count (n : Usize) (hn : n.val ≤ 32) : (UScalar.hcast .I128 n <<< 72#u32 : Result I128) ⦃ t => t.val = n.val * 2 ^ 72 ⦄ := by
  have c2 : (UScalar.hcast .I128 n).val = n.val := hcast_up n (by omega)
  step as ⟨t, ht⟩
  rw [ht, c2, Int.shiftLeft_eq, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]
  exact bmod_small (by rw [abs_lt]; omega)
theorem sub_two (x y z : I128) (h1 : |x.val| ≤ 2 ^ 100) (h2 : |y.val| ≤ 2 ^ 100) (h3 : |x.val - y.val - z.val| ≤ 2 ^ 100) :
    (x - y : Result I128) ⦃ a => a.val = x.val - y.val ∧ (a - z : Result I128) ⦃ b => b.val = x.val - y.val - z.val ⦄ ⦄ := by
  rw [abs_le] at h1 h2 h3
  step as ⟨a, ha⟩
  refine ⟨ha, ?_⟩
  step as ⟨b, hb⟩
  omega
theorem add_square {len : moulin_mpc.ring.int192.I192} {k : ℕ} (z : I128) (hk : k < 48) (h4 : 0 ≤ big len) (h5 : big len ≤ k * 2 ^ 158) (hz : |z.val| ≤ 2 ^ 79)
    {β} {g : _ → Result β} {post} (next : ∀ l, big l = big len + z.val ^ 2 → 0 ≤ big l → big l ≤ (k + 1 : ℕ) * 2 ^ 158 → g l ⦃ post ⦄) :
    (do let i7 ← moulin_mpc.ring.int192.I192.from_i128 z
        let i8 ← moulin_mpc.ring.int192.I192.mul_i128 i7 z
        let l ← moulin_mpc.ring.int192.I192.add len i8
        g l) ⦃ post ⦄ := by
  have q : 0 ≤ z.val ^ 2 ∧ z.val ^ 2 ≤ 2 ^ 158 := ⟨sq_nonneg _, by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans (by norm_num)⟩
  refine spec_bind (MoulinUnaided.Ring.from_i128_spec z) fun p hp => spec_bind (MoulinUnaided.Ring.mul_i128_spec p z) fun p2 hp2 => spec_bind (MoulinUnaided.Ring.big_add len p2) fun l hl => ?_
  rw [hp, ← sq] at hp2
  generalize z.val ^ 2 = y at *
  rw [wrap_eq (x := y) (by rw [abs_lt]; omega)] at hp2
  rw [hp2, wrap_eq (x := big len + y) (by rw [abs_lt]; omega)] at hl
  exact next l hl (by omega) (by push_cast; omega)
theorem sum_step {Z : ℕ → ℤ} {a b z : ℤ} {k : ℕ} (h : a = (((List.range k).map Z).map (· ^ 2)).sum) (h' : b = a + z ^ 2) (e : z = Z k) :
    b = (((List.range (k + 1)).map Z).map (· ^ 2)).sum := by simp [List.range_succ, h, h', e]
theorem length_loop (z0 : alloc.vec.Vec I128) (sums : alloc.vec.Vec U128) (n : Usize) {S : List ℕ} {W : List ℤ} (lz : z0.val.length = 48) (ls : sums.val.length = 48)
    (h0 : ∀ j (hj : j < z0.val.length), z0.val[j].val = W[j]!) (hs : nats sums.val = S) (lS : S.length = 48) (small : ∀ x ∈ S, x < 2 ^ 78) (hn : n.val ≤ 32)
    (sZ : ∀ k < 48, |((S[k]! : ℕ) : ℤ) - n.val * (2 : ℤ) ^ 72 - W[k]!| ≤ 2 ^ 79) : let Z (k : ℕ) : ℤ := ((S[k]! : ℕ) : ℤ) - n.val * 2 ^ 72 - W[k]!
    session.Session.projected_loop ⟨0#usize, params.MASKS⟩ z0 sums n moulin_mpc.ring.int192.I192.ZERO ⦃ r => r.1.val.map (·.val) = (List.range 48).map Z ∧
      big r.2 = (((List.range 48).map Z).map (· ^ 2)).sum ∧ 0 ≤ big r.2 ∧ big r.2 ≤ 48 * 2 ^ 158 ⦄ := by
  intro Z
  have := masks_val; have := z_bits_val
  unfold session.Session.projected_loop
  refine (index_loop _ (fun k (r : alloc.vec.Vec I128 × _) => r.1.val.length = 48 ∧ (∀ j < 48, r.1.val[j]!.val = if j < k then Z j else W[j]!) ∧
      big r.2 = (((List.range k).map Z).map (· ^ 2)).sum ∧ 0 ≤ big r.2 ∧ big r.2 ≤ k * 2 ^ 158) _ _ _ _ (by simp)
      ⟨lz, fun j hj => ?_, by simp [MoulinUnaided.Ring.big_zero]⟩ ?_ ?_)
  · rw [getElem!_pos z0.val j (by omega), if_neg (by simp)]; exact h0 j (by omega)
  · rintro k it it' ⟨v, len⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    have hi : k.val < 48 := by omega
    dsimp only at h1 h2 h3 h4 h5
    simp only [session.Session.projected_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨x, hx⟩
    have ex : x.val = S[k.val]! := by rw [hx]; exact get_of_map (f := UScalar.val) hs _
    have sx : x.val < 2 ^ 78 := small _ (by rw [ex, getElem!_pos S _ (by omega)]; exact List.getElem_mem _)
    have c1 : (UScalar.hcast .I128 x).val = x.val := hcast_up x (by omega)
    step as ⟨b, hb⟩
    obtain rfl : b = 72#u32 := by scalar_tac
    refine spec_bind (shl_count n hn) fun t ht => ?_
    have eo := h2 _ hi
    rw [if_neg (lt_irrefl _)] at eo
    have sz' := sZ _ hi
    rw [← ex, ← eo, ← ht, ← c1] at sz'
    refine spec_bind (sub_two _ t v.val[k.val]! (by rw [c1, abs_le]; omega) (by rw [ht, abs_le]; omega) (sz'.trans (by norm_num))) fun a ⟨_, ha⟩ => ?_
    rw [← alloc.vec.Vec.index_slice_index, MoulinUnaided.Wire.vec_at v (by omega), bind_tc_ok]
    refine spec_bind ha fun z hz => ?_
    have ez : z.val = Z k.val := by rw [hz, c1, ht, eo, ex]
    have sz2 : |z.val| ≤ 2 ^ 79 := by rw [hz]; exact sz'
    clear_value Z
    clear sZ sz' ha hz
    step as ⟨u, back, hu, hback⟩
    refine add_square z hi h4 h5 sz2 fun l2 a1 a2 a3 => (spec_ok _).2 ⟨_, rfl, by simp [hback, h1], fun j hj => ?_, ?_, a2, a3⟩
    · by_cases c : j = k.val
      · subst c; simp [hback, h1, hi, ez]
      · have := h2 j hj
        simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
        rw [this]; simp [show j ≤ k.val ↔ j < k.val by omega]
    · exact sum_step h3 a1 ez
  · rintro it it' ⟨v, len⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.projected_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, map_of_get (f := fun x : I128 => x.val) h1 fun j hj => by simpa [hj] using h2 j hj, by simpa using h3⟩

variable [X : glaze_lasting.Ext] (w : Words64) {s : session.Session} {σ : Sess}
include w
theorem projected_law [Streams.Laws] {Y y} (i : Usize) (h : SessionIs s σ) (hy : Came Y y σ.size i.val (σ.plan.fields σ.size .project)) :
    Runs (s.projected Y i) (projected σ y i.val).run fun r => Goes σ 4 (fun _ _ => True) r.1 r.2 := by
  have f := h.fine; have := masks_val; have := z_bits_val; have sz := f.size
  unfold session.Session.projected projected
  refine turn_gate h.numbers.2.1 3#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 3 := st
  have hz := f.z; rw [if_neg (by omega)] at hz
  have lz : s.z.val.length = 48 := by rw [← hz.1, ← h.integers.2.2]; simp
  simp only [ended]
  refine came_runs hy (wide_of w) rfl (by simp) (by simp) sz.2 fun sums hs => ?_
  generalize hS : unpack (73 + Nat.clog 2 σ.size) 48 (y.common.getD i.val []) = S at hs ⊢
  have lS : S.length = 48 := hS ▸ unpack_length ..
  have ls : sums.val.length = 48 := by simp [← lS, ← hs, nats]
  have small : ∀ x ∈ S, x < 2 ^ 78 := fun x hx => (unpack_lt _ _ _ x (hS ▸ hx)).trans_le (Nat.pow_le_pow_right (by omega) (by have := clog_small sz.2; omega))
  refine Runs.step (spec_mono (Streams.Laws.len h.pairs) fun n hn => ?_)
  have hn : n.val = σ.size := hn
  let Z (k : ℕ) : ℤ := ((S[k]! : ℕ) : ℤ) - σ.size * 2 ^ 72 - σ.z[k]!
  have eZ : List.zipWith (fun (x : ℕ) (own : ℤ) => (x : ℤ) - σ.size * 2 ^ 72 - own) S σ.z = (List.range 48).map Z :=
    List.ext_getElem (by simp [hz.1, lS]) fun k p q => by
      have : k < 48 := by simpa using q
      simp [Z, hz.1, lS, this]
  have sZ (k) (hk : k < 48) : |Z k| ≤ 2 ^ 79 := by
    have a := small S[k]! (by rw [getElem!_pos S k (by omega)]; exact List.getElem_mem _)
    have b := abs_le.1 (hz.2 st σ.z[k]! (by rw [getElem!_pos σ.z k (by omega)]; exact List.getElem_mem _))
    simp only [Z, abs_le]; omega
  rw [eZ]
  refine Runs.step (spec_mono (length_loop s.z sums n lz ls (fun j hj => get_of_map (f := fun x : I128 => x.val) h.integers.2.2 _) hs lS small (hn ▸ sz.2) (hn ▸ sZ)) ?_)
  rw [hn]
  rintro ⟨z, len⟩ ⟨g1, g2, g3, g4⟩
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
  have c : (UScalar.cast .U64 n).val = σ.size := by rw [← hn]; scalar_tac
  refine Runs.step ?_; step as ⟨m, hm⟩
  refine Runs.step (spec_mono beta_z_spec fun b hb => Runs.step (spec_mono (MoulinUnaided.Ring.mul_u64_spec b m) fun t ht => ?_))
  have em : (m.val : ℤ) = σ.size - 1 := by omega
  rw [hb, em, wrap_eq (x := 36 * 2 ^ 140 * ((σ.size : ℤ) - 1)) (by rw [abs_lt]; clear * - sz; omega)] at ht
  dsimp only at g1 g2 g3 g4
  refine Runs.step (spec_mono (MoulinUnaided.Ring.less_spec t len (by rw [abs_lt]; clear * - sz ht g3 g4; omega)) fun v hv => ?_)
  refine gate (check_alike _ _ (by rw [decide_eq_true_eq, hv.eq_zero, ht, ← g2, not_lt])) (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ _ _ => Runs.some ?_
  have ph := f.phase (by omega)
  exact (spec_ok _).2 (went trivial
    { h with
      numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, integers := ⟨h.integers.1, h.integers.2.1, g1⟩
      fine := { f with
        keys := by simpa [st, Sess.size] using f.keys
        phase := fun _ => ⟨ph.1, ph.2.1, fun _ => ph.2.2 (by omega)⟩
        z := by simp
        verdict := fun _ => f.verdict (by omega), squares := nofun } } ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

end Refine.GlazeLasting.Session
