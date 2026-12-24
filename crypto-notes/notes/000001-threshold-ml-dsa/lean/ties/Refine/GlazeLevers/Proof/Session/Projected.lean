import Refine.GlazeLevers.Proof.Session.Project
/-! # The reply to Project -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64 text)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big wrap wrap_eq)
open MoulinUnaided.Wire (Came unpack)

theorem add_square {len : moulin_mpc.ring.int192.I192} {k : ℕ} (z : I128) (hk : k < 99) (h4 : 0 ≤ big len) (h5 : big len ≤ k * 2 ^ 166) (hz : |z.val| ≤ 2 ^ 83)
    {β} {g : _ → Result β} {post} (next : ∀ l, big l = big len + z.val ^ 2 → 0 ≤ big l → big l ≤ (k + 1 : ℕ) * 2 ^ 166 → g l ⦃ post ⦄) :
    (do let i7 ← moulin_mpc.ring.int192.I192.from_i128 z
        let i8 ← moulin_mpc.ring.int192.I192.mul_i128 i7 z
        let l ← moulin_mpc.ring.int192.I192.add len i8
        g l) ⦃ post ⦄ := by
  have q : 0 ≤ z.val ^ 2 ∧ z.val ^ 2 ≤ 2 ^ 166 := ⟨sq_nonneg _, by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans (by norm_num)⟩
  refine spec_bind (MoulinUnaided.Ring.from_i128_spec z) fun p hp => spec_bind (MoulinUnaided.Ring.mul_i128_spec p z) fun p2 hp2 => spec_bind (MoulinUnaided.Ring.big_add len p2) fun l hl => ?_
  rw [hp, ← sq] at hp2
  generalize z.val ^ 2 = y at *
  rw [wrap_eq (x := y) (by rw [abs_lt]; omega)] at hp2
  rw [hp2, wrap_eq (x := big len + y) (by rw [abs_lt]; omega)] at hl
  exact next l hl (by omega) (by push_cast; omega)
theorem length_loop (z0 : alloc.vec.Vec I128) (sums : alloc.vec.Vec U128) (n : Usize) {S : List ℕ} {W : List ℤ} (m : Usize) (few : m.val ≤ 99) (bits : U32) {H : ℤ}
    (hb : 74 ≤ bits.val ∧ bits.val ≤ 77) (hH : H = 2 ^ (bits.val - 1)) (lz : z0.val.length = m.val) (ls : sums.val.length = m.val)
    (h0 : ∀ j (hj : j < z0.val.length), z0.val[j].val = W[j]!) (hs : nats sums.val = S) (lS : S.length = m.val) (small : ∀ x ∈ S, x < 2 ^ 82) (hn : n.val ≤ 32)
    (sZ : ∀ k < m.val, |((S[k]! : ℕ) : ℤ) - n.val * H - W[k]!| ≤ 2 ^ 83) : let Z (k : ℕ) : ℤ := ((S[k]! : ℕ) : ℤ) - n.val * H - W[k]!
    session.Session.projected_loop ⟨0#usize, m⟩ z0 sums n moulin_mpc.ring.int192.I192.ZERO bits ⦃ r => r.1.val.map (·.val) = (List.range m.val).map Z ∧
      big r.2 = (((List.range m.val).map Z).map (· ^ 2)).sum ∧ 0 ≤ big r.2 ∧ big r.2 ≤ m.val * 2 ^ 166 ⦄ := by
  intro Z
  have sH := half_size hb hH
  have most : (n.val : ℤ) * H ≤ 32 * 2 ^ 76 := mul_le_mul (by omega) sH.2.1 (by omega) (by norm_num)
  have least : (0 : ℤ) ≤ n.val * H := mul_nonneg (by omega) (by omega)
  unfold session.Session.projected_loop
  refine (index_loop _ (fun k (r : alloc.vec.Vec I128 × _) => r.1.val.length = m.val ∧ (∀ j < m.val, r.1.val[j]!.val = if j < k then Z j else W[j]!) ∧
      big r.2 = (((List.range k).map Z).map (· ^ 2)).sum ∧ 0 ≤ big r.2 ∧ big r.2 ≤ k * 2 ^ 166) _ _ _ _ (by simp)
      ⟨lz, fun j hj => ?_, by simp [MoulinUnaided.Ring.big_zero]⟩ ?_ ?_)
  · rw [getElem!_pos z0.val j (by omega), if_neg (by simp)]; exact h0 j (by omega)
  · rintro k it it' ⟨v, len⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [session.Session.projected_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨x, hx⟩
    have ex : x.val = S[k.val]! := by rw [hx]; exact get_of_map (f := UScalar.val) hs _
    have sx : x.val < 2 ^ 82 := small _ (by rw [ex, getElem!_pos S _ (by omega)]; exact List.getElem_mem _)
    have c1 : (UScalar.hcast .I128 x).val = x.val := hcast_up x (by omega)
    step as ⟨b, eb⟩
    refine spec_bind (shl_of _ n.val (hcast_up n (by omega)) hn b (by omega)) fun t ht => ?_
    rw [eb, ← hH] at ht
    have eo := h2 _ hi
    rw [if_neg (lt_irrefl _)] at eo
    have sz' := sZ _ hi
    rw [← ex, ← eo, ← ht, ← c1] at sz'
    refine spec_bind (sub_two _ t v.val[k.val]! (by rw [c1, abs_le]; omega) (by rw [ht, abs_le]; omega) (sz'.trans (by norm_num))) fun a ⟨_, ha⟩ => ?_
    rw [← alloc.vec.Vec.index_slice_index, MoulinUnaided.Wire.vec_at v (by omega), bind_tc_ok]
    refine spec_bind ha fun z hz => ?_
    have ez : z.val = Z k.val := by rw [hz, c1, ht, eo, ex]
    have sz2 : |z.val| ≤ 2 ^ 83 := by rw [hz]; exact sz'
    clear_value Z
    clear sZ sz' ha hz
    step as ⟨u, back, hu, hback⟩
    refine add_square z (by omega) h4 h5 sz2 fun l2 a1 a2 a3 => (spec_ok _).2 ⟨_, rfl, by simp [hback, h1], fun j hj => ?_, ?_, a2, a3⟩
    · by_cases c : j = k.val
      · subst c; simp [hback, h1, hi, ez]
      · have := h2 j hj
        simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
        rw [this]; simp [show j ≤ k.val ↔ j < k.val by omega]
    · exact sum_step h3 a1 ez
  · rintro it it' ⟨v, len⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.projected_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, map_of_get (f := fun x : I128 => x.val) h1 fun j hj => by simpa [hj] using h2 j hj, h3⟩

variable [X : glaze_lasting_levers.Ext] (w : Words64) {s : session.Session} {σ : Sess}
include w
theorem projected_law [Streams.Laws] [Class.Laws] {Y y} (i : Usize) (h : SessionIs s σ) (hy : Came Y y σ.size i.val (σ.plan.fields .project)) :
    Runs (s.projected Y i) (projected σ y i.val).run fun r => Goes σ 4 (fun _ _ => True) r.1 r.2 := by
  have f := h.fine; have sz := f.size; have sm := sess_small σ
  unfold session.Session.projected projected
  refine turn_gate h.numbers.2.1 3#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 3 := st
  have hz := f.z; rw [if_neg (by omega)] at hz
  have lz : s.z.val.length = σ.plan.rows := by rw [← hz.1, ← h.integers.2.2]; simp
  simp only [ended]
  refine came_runs hy (wide_of w) rfl (by omega) (by unfold Sess.kind at sm; omega) sz.2 fun sums hs => ?_
  change nats _ = unpack (σ.kind.zBits + _) _ _ at hs
  generalize hH : (2 : ℤ) ^ (σ.kind.zBits - 1) = H
  have sH := half_size ⟨sm.2.2.2.2.1, sm.2.2.2.2.2.1⟩ hH.symm
  have most : (σ.size : ℤ) * H ≤ 32 * 2 ^ 76 := mul_le_mul (by omega) sH.2.1 (by omega) (by norm_num)
  have least : (0 : ℤ) ≤ σ.size * H := mul_nonneg (by omega) (by omega)
  generalize hS : unpack (σ.kind.zBits + Nat.clog 2 σ.size) σ.plan.rows (y.common.getD i.val []) = S at hs ⊢
  have lS : S.length = σ.plan.rows := hS ▸ unpack_length ..
  have ls : sums.val.length = σ.plan.rows := by simp [← lS, ← hs, nats]
  have small : ∀ x ∈ S, x < 2 ^ 82 := fun x hx => (unpack_lt _ _ _ x (hS ▸ hx)).trans_le (Nat.pow_le_pow_right (by omega) (by have := clog_small sz.2; omega))
  refine Runs.step (spec_mono (Streams.Laws.len h.pairs) fun n hn => ?_)
  have hn : n.val = σ.size := hn
  let Z (k : ℕ) : ℤ := ((S[k]! : ℕ) : ℤ) - σ.size * H - σ.z[k]!
  have eZ : List.zipWith (fun (x : ℕ) (own : ℤ) => (x : ℤ) - σ.size * H - own) S σ.z = (List.range σ.plan.rows).map Z :=
    List.ext_getElem (by simp [hz.1, lS]) fun k p q => by
      have : k < σ.plan.rows := by simpa using q
      simp [Z, hz.1, lS, this]
  have sZ (k) (hk : k < σ.plan.rows) : |Z k| ≤ 2 ^ 83 := by
    have a := small S[k]! (by rw [getElem!_pos S k (by omega)]; exact List.getElem_mem _)
    have b := abs_le.1 (hz.2 st σ.z[k]! (by rw [getElem!_pos σ.z k (by omega)]; exact List.getElem_mem _))
    simp only [Z, abs_le]; omega
  rw [eZ]
  refine Runs.step (spec_mono (constants_spec (s := ended s) h.plan) fun c ⟨cr, _, zb, _, _, _, _, hb, _⟩ => ?_)
  rw [sess_rows] at cr
  refine Runs.step (spec_mono (length_loop s.z sums n c.rows (by omega) c.z_bits (by omega) (zb ▸ hH.symm) (cr ▸ lz) (cr ▸ ls)
    (fun j hj => get_of_map (f := fun x : I128 => x.val) h.integers.2.2 _) hs (cr ▸ lS) small (hn ▸ sz.2) (by rw [hn, cr]; exact sZ)) ?_)
  rw [hn, cr]
  rintro ⟨z, len⟩ ⟨g1, g2, g3, g4⟩
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
  have cc : (UScalar.cast .U64 n).val = σ.size := by rw [← hn]; scalar_tac
  refine Runs.step ?_; step as ⟨m, hm⟩
  refine Runs.step (spec_mono (MoulinUnaided.Ring.mul_u64_spec c.beta_z m) fun t ht => ?_)
  have em : (m.val : ℤ) = σ.size - 1 := by omega
  have bz : σ.kind.betaZ < 2 ^ 160 := (kind_sizes σ.plan.cls).2.2.2.2
  have b1 : (σ.kind.betaZ : ℤ) * ((σ.size : ℤ) - 1) ≤ 2 ^ 160 * 32 := mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
  have b0 : (0 : ℤ) ≤ σ.kind.betaZ * ((σ.size : ℤ) - 1) := mul_nonneg (by omega) (by omega)
  rw [hb, em, wrap_eq (x := σ.kind.betaZ * ((σ.size : ℤ) - 1)) (by rw [abs_lt]; clear * - b0 b1; omega)] at ht
  dsimp only at g1 g2 g3 g4
  refine Runs.step (spec_mono (MoulinUnaided.Ring.less_spec t len (by rw [abs_lt]; clear * - sm b0 b1 ht g3 g4; omega)) fun v hv => ?_)
  refine gate (check_alike _ _ (by rw [decide_eq_true_eq, hv.eq_zero, ht, ← g2, not_lt])) (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ _ _ => Runs.some ?_
  have ph := f.phase (by omega); rw [if_neg (by omega)] at ph
  exact (spec_ok _).2 (went trivial
    { h with
      numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, integers := ⟨h.integers.1, h.integers.2.1, g1⟩
      fine := { f with
        tags := by simpa [st, Sess.size] using f.tags
        keys := by simpa [st, Sess.size] using f.keys
        phase := fun _ => ⟨ph.1, ph.2.1, fun _ => ph.2.2 (by omega)⟩
        z := by simp
        verdict := fun _ => f.verdict (by omega), products := nofun, cleared := nofun } } ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩)


end Refine.GlazeLevers.Session
