import Refine.FrazilRobust.Proof.Ahead.Root
import Refine.FrazilRobust.Proof.Ahead.Cover
/-! # The wires of the run for u -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (at_vec at_slice)
open Refine.Frazil.Proof (BOTH_val)
open Refine.SeedEngine.Proof.Gr (nats_at each_loop)

theorem flatMap_grid {α : Type} (F : ℕ → ℕ → List α) (m c : ℕ) :
    (List.range (m * c)).flatMap (fun k => F (k / c) (k % c)) = (List.range m).flatMap fun i => (List.range c).flatMap (F i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [Nat.mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
theorem write_next {α : Type} {done x : List α} {z : α} {n} (h : x.length ≤ n) :
    (done ++ List.replicate n z).setSlice! done.length x = (done ++ x) ++ List.replicate (n - x.length) z := by
  simp [List.setSlice!, h]
theorem vec_slice {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (x : List α) : (v.setSlice! i x).val = v.val.setSlice! i x := by simp [alloc.vec.Vec.setSlice!]; rfl

theorem lay_spec (n : Nonce) (c : Usize) (x minus : Slice U64) {m} (hc : c.val < m) (hm : m ≤ 8) (hx : n.x.val.val.length = m * 2816)
    (hr : n.drawn.r.val.length = m * 256) (lx : x.val.length = 2816) (lm : minus.val.length = 256) :
    ahead.lay (some n) c x minus ⦃ u v => u.val.length = 2816 ∧ v.val.length = 256 ∧ nats u.val = ((nats n.x.val.val).drop (2816 * c.val)).take 2816 ∧
      nats v.val = ((negWide (nats n.drawn.r.val)).drop (256 * c.val)).take 256 ⦄ := by
  have := BOTH_val; have := usize_big
  unfold ahead.lay ahead.lay_loop
  simp only [unwrap_eq, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = n.x.val.val.length - i.val := ls
  have hl : frazil.profile.BOTH.val ≤ s.val.length := by rw [ls, hi, BOTH_val]; omega
  step as ⟨s1, hs1, ls1⟩
  step as ⟨u, hu⟩
  refine spec_bind (each_loop _ (fun j (v : U64) => v.val = (2 ^ 64 - (n.drawn.r.val[256 * c.val + j]!).val) % 2 ^ 64) _ _ (by simp [lm]) ?_ ?_)
    fun v ⟨l, p, _⟩ => (spec_ok _).2 ⟨by rw [hu]; scalar_tac, l.trans lm, by rw [hu, hs1, hs, hi]; simp [List.slice, nats, List.map_take, List.map_drop], ?_⟩
  · rintro j it it' y hj en l -
    have hj : j.val < 256 := by simpa using hj
    simp only [ahead.lay_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [SeedEngine.Proof.Roots.vget' _ b (by omega), bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨t, ht⟩
    exact ⟨w, by rw [hw, hb, ha], by rw [ht]⟩
  · rintro it it' y en
    simp only [ahead.lay_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · refine List.ext_getElem (by simp [negWide]; omega) fun j h1 h2 => ?_
    have hj : j < 256 := by simpa [l, lm] using h1
    rw [← getElem!_pos, nats_at, p j (by simpa using hj), getElem!_pos _ _ (by omega)]; simp [negWide, nats]

variable [X : Ext] [L : Laws]
theorem give_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (C : Core b) (F : b.AllFormed) (A : Ahead) (eA : A.source = b.work.source ∧ A.nonces = b.work.nonces)
    (h : Holder) (eh : h.keys = b.holder.keys ∧ h.share = b.holder.share) (r : Run) (row : batch.Row) (k : Usize)
    (hk : k.val < min b.work.source.slots.val b.work.source.order.attempts.val) (hr : row.minus.val < r.plan.nodes.val.length ∧
      (SeedEngine.Batch.node r.plan row.minus.val).count.val = 256 * inSlotOf b.work.source.order.attempts.val b.work.source.slots.val k.val) :
    let s := b.work.source; let count := inSlotOf s.order.attempts.val s.slots.val k.val
    Tracks (Ahead.give A h r row k) (fun r' x => x = .ok r' ∧ r'.plan = r.plan) (do
      let M ← ask (Run.give_wide r row.x (wordsOf (laid s.slots.val k.val b.degree count 2816 fun y => (heldNonce b.work y).elim [] (nats ·.x.val.val))))
      let M ← ask (Run.give_wide M row.minus (wordsOf (laid s.slots.val k.val b.degree count 256 fun y =>
        (heldNonce b.work y).elim [] fun n => negWide (nats n.drawn.r.val))))
      ask (Run.give_wide M row.key (wordsOf (keyPlanes b.holder.share k.val)))) := by
  intro s count
  have R := holder_row H
  have N := counts_of W R.robust C.source.1
  have := N.attempts; have := R.m; have := BOTH_val; have := usize_big
  have hc : count ≤ 128 := (slot_le _ _ _ N.slots.1).trans N.attempts
  have deg : b.degree = deg b.holder.share.group.profile := R.deg
  unfold Ahead.give Ahead.give_loop
  rw [eh.1, eh.2]
  refine .step (small_m R) fun e he => ?_
  rw [← deg] at he
  have : e.m.val * count ≤ 8 * 128 := Nat.mul_le_mul (by omega) hc
  simp only [plan_eq, bind_tc_ok, (node_eq _ _ hr.1).2]
  refine .step (Usize.div_spec _ (by simp)) fun c ec => ?_
  have ec : c.val = count := by rw [ec, hr.2]; simp [count, s]
  refine .step (Usize.mul_spec (by rw [BOTH_val]; omega)) fun i1 e1 => .step (Usize.mul_spec (by rw [e1, ec, Nat.mul_right_comm, BOTH_val]; omega)) fun i2 e2 => ?_
  refine .step (alloc.vec.from_elem_spec _ _ _ rfl) fun x ⟨hx, _⟩ => .step (Usize.mul_spec (by simp; omega)) fun i3 e3 => ?_
  refine .step (Usize.mul_spec (by rw [e3, ec, Nat.mul_right_comm]; simp; omega)) fun i4 e4 => .step (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_
  refine .step (Usize.mul_spec (by rw [ec]; omega)) fun n en => ?_
  rw [ec] at e2 e4 en
  let f (y : ℕ) := (heldNonce b.work y).elim [] (nats ·.x.val.val)
  let g (y : ℕ) := (heldNonce b.work y).elim [] fun n => negWide (nats n.drawn.r.val)
  refine .step (index_loop _ (fun j (v : alloc.vec.Vec U64 × alloc.vec.Vec U64) => ∃ u w, u.length = 2816 * j ∧ w.length = 256 * j ∧
      v.1.val = u ++ List.replicate (2816 * (n.val - j)) 0#u64 ∧ v.2.val = w ++ List.replicate (256 * (n.val - j)) 0#u64 ∧
      nats u = (List.range j).flatMap (fun i => ((f (s.slots.val * (i % count) + k.val)).drop (2816 * (i / count))).take 2816) ∧
      nats w = (List.range j).flatMap (fun i => ((g (s.slots.val * (i % count) + k.val)).drop (256 * (i / count))).take 256))
    (fun v => nats v.1.val = laid s.slots.val k.val b.degree count 2816 f ∧ nats v.2.val = laid s.slots.val k.val b.degree count 256 g) _ n (x, z) (by simp)
    ⟨[], [], rfl, rfl, by rw [hx, e2, e1, en]; simp; ring, by rw [hz, e4, e3, en]; simp; ring, rfl, rfl⟩ ?_ ?_) ?_
  · rintro j it it' ⟨x, z⟩ hj nx ⟨u, w, lu, lw, hx, hz, eu, ew⟩
    dsimp only at hx hz
    have c0 : 0 < count := Nat.pos_of_ne_zero fun c => by rw [en, c] at hj; omega
    have in1 : s.slots.val * (j.val % count) + k.val < s.order.attempts.val := slot_lt (lt_min_iff.1 hk).1 (Nat.mod_lt _ c0)
    have in2 : j.val / count < b.degree := (Nat.div_lt_iff_lt_mul c0).2 (he ▸ en ▸ hj)
    obtain ⟨y, hy, full⟩ := F _ in1
    have drew := C.nonces.2 _ y hy
    obtain ⟨ly, at'⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 hy)
    have lx : x.val.length = 2816 * n.val := by rw [hx]; simp; omega
    have lz : z.val.length = 256 * n.val := by rw [hz]; simp; omega
    simp only [Ahead.give_loop.body, nx, bind_tc_ok, uncurry_apply_pair, eA.1, eA.2]
    step as ⟨a1, h1⟩
    rw [ec] at h1
    step as ⟨a2, h2⟩
    step as ⟨a3, h3⟩
    have h3 : a3.val = s.slots.val * (j.val % count) + k.val := by rw [h3, h2, h1]
    rw [get_eq _ a3 (by omega), bind_tc_ok, show b.work.nonces.val[a3.val] = some y by simp only [h3, at']]
    step as ⟨a4, h4⟩
    step as ⟨a5, h5⟩
    step as ⟨a6, h6⟩
    step as ⟨a7, h7⟩
    step as ⟨p, back, _, lp, hb⟩
    step as ⟨a8, h8⟩
    step as ⟨a9, h9⟩
    step as ⟨a10, h10⟩
    step as ⟨p', back', _, lp', hb'⟩
    refine spec_bind (lay_spec y a4 p p' (m := b.degree) (by rw [h4, ec]; exact in2) (by omega) full.1.1 drew.2.2.1 (by scalar_tac) (by scalar_tac)) ?_
    rintro ⟨p1, p2⟩ ⟨l1, l2, q1, q2⟩
    rw [BOTH_val] at h5
    have h8 : a8.val = 256 * j.val := by simpa using h8
    refine (spec_ok _).2 ⟨_, rfl, u ++ p1.val, w ++ p2.val, by simp; omega, by simp; omega, ?_, ?_, ?_, ?_⟩
    · rw [hb, vec_slice, hx, show a5.val = u.length by omega, write_next (by omega)]; congr 2; omega
    · rw [hb', vec_slice, hz, show a8.val = w.length by omega, write_next (by omega)]; congr 2; omega
    · rw [nats_append, eu, q1, List.range_succ, List.flatMap_append, List.flatMap_singleton, h4, ec]; simp only [f, Option.mem_def.1 hy, Option.elim]
    · rw [nats_append, ew, q2, List.range_succ, List.flatMap_append, List.flatMap_singleton, h4, ec]; simp only [g, Option.mem_def.1 hy, Option.elim]
  · rintro it it' ⟨x, z⟩ nx ⟨u, w, -, -, hx, hz, eu, ew⟩
    simp only [Ahead.give_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    rw [en, he] at eu ew
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hx, eu, laid] using flatMap_grid (fun c a => ((f (s.slots.val * a + k.val)).drop (2816 * c)).take 2816) _ _,
      by simpa [hz, ew, laid] using flatMap_grid (fun c a => ((g (s.slots.val * a + k.val)).drop (256 * c)).take 256) _ _⟩
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  rw [wordsOf_of hx, wordsOf_of hz]
  refine .ask fun r1 u1 => .ask fun r2 u2 => .tail (.ask fun r3 u3 => .pure ?_)
  have lk : k.val < b.holder.share.ring.val.length := H.holds.share.vectors.ring.1 ▸ (lt_min_iff.1 hk).1.trans_le N.slots.2
  rw [keyPlanes, wordsOf_nats, getElem!_pos b.holder.share.ring.val k.val lk] at u3
  simp only [uncurry_apply_pair, u1, u2, bind_tc_ok, Share.points, at_slice _ k (show k.val < b.holder.share.ring.deref.val.length by simpa using lk),
    clone_eq core.clone.CloneU64 fun _ => rfl, deref_val, u3]
  exact (spec_ok _).2 ⟨rfl, by rw [give_plan _ _ _ _ u3, give_plan _ _ _ _ u2, give_plan _ _ _ _ u1]⟩

end Refine.FrazilRobust.Proof.Ahead
