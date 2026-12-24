import Refine.GlazeSamples.Proof.Setup.Keys.HoldTrees
/-! # The keys of all trees -/
noncomputable section
namespace Refine.GlazeSamples.Keys.Own.Holding
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open GlazeLasting.Trees (sec_deref sec_mut sec_new sl_at sl_up vec_at vec_mut get_set)
open MoulinUnaided.Ring (big wrap_eq big_add mul_i64_spec less_spec Mask)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Leaves.Own (add32 sub32 mul32)
open _root_.Refine.GlazeSamples.Tie.Weighing (q2_lt lanes4)
open GlazeLasting.Setup.Turns (zd zm zn filled slice_range)
open GlazeLasting.Trees (Grown title)
open GlazeJoined (cut)
open Glaze (Runs strs)
open _root_.Refine.GlazeSamples.Tags (Holds)
open Glaze (Flow)

theorem grow {α β} [Inhabited α] {R : α → β → Prop} {l l' n m f} (h : Holds R l n f) (e : List.length l' = m) (h' : ∀ i < m, R l'[i]! (f (n + i))) :
    Holds R (l ++ l') (n + m) f := ⟨by rw [List.length_append, h.1, e], fun i hi => by
  rw [List.getElem_append]
  split
  · exact h.2 i _
  · next c =>
    have l1 := h.1
    have lt : i - l.length < l'.length := by simp at hi; omega
    have := h' (i - l.length) (e ▸ lt)
    rwa [getElem!_pos l' _ lt, show n + (i - l.length) = i by omega] at this⟩
theorem ext32 (v : alloc.vec.Vec I32) (s : Slice I32) (h : v.val.length + s.val.length ≤ Usize.max) :
    moulin_core.secret.SecretVec.extend_from_slice I32.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => alloc.vec.Vec.val r = v.val ++ s.val ⦄ := by
  unfold moulin_core.secret.SecretVec.extend_from_slice moulin_core.secret.SecretVec.room
  simp only [bind_tc_ok]
  refine spec_bind (extend_spec' _ ?_ v s h) fun r e => (spec_ok _).2 e
  exact fun _ => rfl
theorem ext192 (v : alloc.vec.Vec I192) (s : Slice I192) (h : v.val.length + s.val.length ≤ Usize.max) :
    moulin_core.secret.SecretVec.extend_from_slice I192.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => alloc.vec.Vec.val r = v.val ++ s.val ⦄ := by
  unfold moulin_core.secret.SecretVec.extend_from_slice moulin_core.secret.SecretVec.room
  simp only [bind_tc_ok]
  refine spec_bind (extend_spec' _ ?_ v s h) fun r e => (spec_ok _).2 e
  exact fun _ => rfl

section
variable (G : Grown) (sid : Bytes) (j h : ℕ) (D : ℕ → List ℕ) (P : ℕ → Bytes) (m : Bytes)
def gone (τ : ℕ) : ℕ := (D (τ / 20))[τ % 20]!
def flows (τ : ℕ) : ℕ → Flow := leaf sid j h τ (G.turned (names sid j h (τ / 20)) (depth (τ / 20)) (τ % 20) (D (τ / 20)) (P (τ / 20))) (gone D τ)
def away (τ y : ℕ) : ℤ := gone D τ - (y ^^^ gone D τ : ℕ)
def num (τ : ℕ) : ℤ := gone D τ + least (τ / 20)
def keyed (x : ℕ) : ℤ := vector (x / 9984) (flows G sid j h D P (x / 9984)) (away D (x / 9984)) (x % 9984) +
  num D (x / 9984) * got (m.drop (19200 + 17560 * (x / 9984))) (x % 9984)
def masked (x : ℕ) : ℤ := (residue (x / 4) (flows G sid j h D P (x / 4)) (away D (x / 4)) (x % 4) + moved m x * num D (x / 4)) % Q2
variable {D} {τ : ℕ} (hD : gone D τ < 2 ^ depth (τ / 20))
include hD
theorem num_le : -32 ≤ num D τ ∧ num D τ < 32 ∧ (20 ≤ τ → 0 ≤ num D τ) := by
  unfold num least; unfold depth at hD
  split <;> rename_i c <;> simp only [c, if_true, if_false] at hD <;> omega
theorem sum_le (i) : |vector τ (flows G sid j h D P τ) (away D τ) i| ≤ 64 * (64 * 1705) := by
  have top : 2 ^ depth (τ / 20) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (depth_le _).2
  refine vector_le _ _ _ fun y hy => ?_
  have := Nat.xor_lt_two_pow hy hD
  rw [away, abs_le]; omega
end
theorem keyed_le {G sid j h D P m x} (hD : gone D (x / 9984) < 2 ^ depth (x / 9984 / 20)) : |keyed G sid j h D P m x| ≤ 2 ^ 23 := by
  have a := sum_le G sid j h P hD (x % 9984); have b := num_le hD
  have c : |num D (x / 9984) * got (m.drop (19200 + 17560 * (x / 9984))) (x % 9984)| ≤ 32 * 8192 := by
    rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; omega) (got_le _ _) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add a c).trans (by norm_num))
theorem got_take (b : Bytes) {i} (hi : i < 9984) : got (b.take 17472) i = got b i := by
  rw [got, got, List.drop_take, List.take_take, min_eq_left (by omega)]

variable [X : Ext] [T : GlazeLasting.Trees.Laws] {G : Grown} [O : GlazeLasting.Trees.Grows G] [L : Leaves.Laws] [W : Wide.Laws]
theorem sums_spec {f a b} (hs : f = params.Form.SAMPLES) (sid : Std.Array U8 64#usize) (m : Slice U8) (j h cut each start n : Usize) (mv : alloc.vec.Vec I192)
    (held : alloc.vec.Vec glaze_lasting.trees.Punctured) {D P} (hm : 721600 ≤ m.length) (hc : cut.val = 17472) (he : each.val = 17560) (hst : start.val = 19200)
    (hn : n.val = 40) (lv : mv.val.length = 160) (hv : ∀ x < 160, big mv.val[x]! = moved (bytes m.val) x) (lh : held.val.length = 2)
    (hp : ∀ t < 2, Punct held.val[t]! (depth t) (D t) (P t)) (t0 u0 : alloc.vec.Vec I32) (k0 : alloc.vec.Vec I192) (e1 : t0.val = []) (e2 : u0.val.length = 40) (e3 : k0.val = []) :
    setup.keys.hold_loop2 ⟨0#usize, n⟩ f a b sid m j h cut each start mv held t0 u0 k0 ⦃ r =>
      Holds (·.val = ·) (alloc.vec.Vec.val r.1) (9984 * 40) (keyed G (bytes sid.val) j.val h.val D P (bytes m.val)) ∧ Holds (·.val = ·) (alloc.vec.Vec.val r.2.1) 40 (num D) ∧
      Holds (big · = ·) (alloc.vec.Vec.val r.2.2) (4 * 40) (masked G (bytes sid.val) j.val h.val D P (bytes m.val)) ⦄ := by
  have := c20; have := lanes4; have := Tags.room
  obtain ⟨q0, q1⟩ := q2_lt
  simp only [Slice.length] at hm
  unfold setup.keys.hold_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec I32 × alloc.vec.Vec I32 × alloc.vec.Vec I192) =>
    Holds (·.val = ·) r.1.val (9984 * k) (keyed G (bytes sid.val) j.val h.val D P (bytes m.val)) ∧ (r.2.1.val.length = 40 ∧ ∀ τ < k, r.2.1.val[τ]!.val = num D τ) ∧
      Holds (big · = ·) r.2.2.val (4 * k) (masked G (bytes sid.val) j.val h.val D P (bytes m.val))) _ _ _ _ (by simp)
    ⟨⟨by simp [e1], by simp [e1]⟩, ⟨e2, by simp⟩, by simp [e3], by simp [e3]⟩ ?_ ?_
  · rintro x it it' ⟨tr, ms, mk⟩ hx nx ⟨h1, ⟨l2, h2⟩, h3⟩
    dsimp only at h1 l2 h2 h3
    have l1 := h1.1; have l3 := h3.1
    simp only [setup.keys.hold_loop2.body, nx, bind_tc_ok, lift, sec_deref, sec_mut, uncurry_apply_pair, vec_mut ms x (by omega)]
    step as ⟨t, ht⟩
    rw [c20] at ht
    have : each.val * x.val ≤ 17560 * 39 := by rw [he]; omega
    step as ⟨i2, e2⟩; step as ⟨p0, ea⟩
    rw [he] at e2
    have pt := hp t.val (by omega)
    rw [GlazeLasting.Trees.vec_atu held t (by omega), bind_tc_ok]
    generalize held.val[t.val]! = p at pt ⊢
    rw [ht] at pt
    refine spec_bind (known_spec (G := G) (s := ⟨f, a, b⟩) hs sid j h x (by omega) pt) fun sums ⟨s1, s2⟩ => ?_
    step as ⟨c, ec⟩
    rw [c20] at ec
    obtain ⟨d1, d2⟩ := pt.at (show c.val < 20 by omega)
    rw [ec] at d2
    replace d2 : gone D x.val < 2 ^ depth (x.val / 20) := d2
    have nb := num_le d2; have lb := least_le (x.val / 20)
    have top : 2 ^ depth (x.val / 20) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (depth_le _).2
    rw [GlazeLasting.Trees.vec_atu _ c (by rw [pt.2.1]; omega), bind_tc_ok]
    refine spec_bind (offset_spec (s := ⟨f, a, b⟩) hs t) fun o ho => ?_
    have cz : (UScalar.hcast .I32 (alloc.vec.Vec.val p.digits)[c.val]!).val = gone D x.val := by
      rw [UScalar.hcast_val_eq, d1, ec]; exact Int.bmod_eq_of_le (by simp) (by have : gone D x.val < 64 := by omega
                                                                               simp [gone] at this ⊢; omega)
    have eν := sub32 (UScalar.hcast .I32 (alloc.vec.Vec.val p.digits)[c.val]!) o (by rw [cz, ho, ht, abs_lt]; omega)
    rw [cz, ho, ht, sub_neg_eq_add] at eν
    replace eν : _ = num D x.val := eν
    generalize core.num.I32.wrapping_sub _ o = ν at eν ⊢
    step as ⟨i8, e8⟩; step as ⟨u, eu, lu⟩
    have back : (ms.set x ν).index_usize x = ok ν := by
      rw [GlazeLasting.Trees.vec_atu _ x (by simpa [l2] using (by omega : x.val < 40)), alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_pos rfl]
    simp only [back, bind_tc_ok]
    step as ⟨s0, bk, es, eb⟩
    replace es : s0 = sums.val[0]! := by rw [es, getElem!_pos _ 0 (by simp)]
    rw [← es] at s1 s2
    have ll := s1.1
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (add_spec u ν _ (by simp at lu ⊢; omega) ll (by rw [eν, abs_le]; omega) fun i hi => ?_) fun s3 ⟨l4, h4⟩ => ?_
    · exact (Tie.Weighing.held s1 hi).symm ▸ (sum_le G _ _ _ P d2 i).trans (by norm_num)
    have at0 (z) : (bk z).index_usize 0#usize = ok z := by rw [eb]; simp [Array.index_usize, Array.set_val_eq]
    simp only [at0, bind_tc_ok]
    refine spec_bind (ext32 tr _ (by simp only [deref_val, Slice.length] at l4 ⊢; show _ + s3.val.length ≤ _; omega)) fun tr' et => ?_
    step as ⟨i10, e10⟩; step as ⟨i11, e11⟩; step as ⟨i12, e12⟩
    rw [lanes4] at e10 e12
    step as ⟨pm, em, lm⟩
    have lm' : pm.val.length = 4 := by simp at lm; omega
    have am (l) (hl : l < 4) : big pm.val[l]! = moved (bytes m.val) (4 * x.val + l) := by
      rw [← hv _ (by omega), getElem!_pos _ l (by omega), getElem!_pos mv.val _ (by omega)]; simp [em, List.slice, e10]
    have ar (l) (hl : l < 4) := Tie.Weighing.held s2 hl
    refine spec_bind (more_spec _ pm ν (by simp [s2.1]) (by simp [lm']) (by rw [eν, abs_le]; omega)
      (fun l hl => by rw [deref_val, ar l hl]; exact ⟨(residue_lt ..).1, (residue_lt ..).2.trans q1⟩)
      fun l hl => by rw [am l hl]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast Wide.Own.number_lt22 _⟩) fun z ⟨lz, hz⟩ => ?_
    refine spec_bind (ext192 mk _ (by rw [deref_val]; omega)) fun mk' ek => (spec_ok _).2 ⟨_, rfl, ?_, by simpa using l2, fun τ hτ => ?_, ?_⟩
    · dsimp only
      rw [et, Nat.mul_succ, deref_val, vec_mk_val]
      refine grow h1 l4 fun i hi => ?_
      have := h4 i hi
      rw [show bytes u.val = ((bytes m.val).drop (19200 + 17560 * x.val)).take 17472 by
        rw [eu, List.slice, bytes_take, bytes_drop, show i8.val - p0.val = 17472 by omega, show p0.val = 19200 + 17560 * x.val by omega], got_take _ hi, eν] at this
      rw [keyed, show (9984 * x.val + i) / 9984 = x.val by omega, show (9984 * x.val + i) % 9984 = i by omega]
      exact this.trans (congrArg (· + _) (Tie.Weighing.held s1 hi))
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split
      · next e => rw [eν, e]
      · exact h2 τ (by omega)
    · dsimp only
      rw [ek, Nat.mul_succ, deref_val]
      refine grow h3 lz fun l hl => ?_
      rw [masked, show (4 * x.val + l) / 4 = x.val by omega, show (4 * x.val + l) % 4 = l by omega]
      exact (hz l hl).trans (by rw [deref_val, ar l hl, am l hl, eν]; rfl)
  · rintro it it' ⟨tr, ms, mk⟩ nx ⟨h1, ⟨l2, h2⟩, h3⟩
    simp only [setup.keys.hold_loop2.body, nx, bind_tc_ok, uncurry_apply_pair]
    rw [hn] at h1 h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, ⟨l2, fun i hi => by rw [← h2 i (l2 ▸ hi), getElem!_pos _ i hi]⟩, h3⟩

end Refine.GlazeSamples.Keys.Own.Holding
