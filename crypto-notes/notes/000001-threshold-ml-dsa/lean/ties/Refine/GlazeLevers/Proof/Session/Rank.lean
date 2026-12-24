import Refine.GlazeLevers.Proof.Session.Multiply
import Refine.GlazeLevers.Proof.Session.Long
import Refine.GlazeSamples.Proof.Session
/-! # What the coordinator hands to the own rank -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false
open _root_.Moulin (Fp)
open MoulinUnaided.Wire (Holding formOf unpack)
open GlazeLasting.Ring (slotsOf)

theorem word_get {l : List U64} {v : List Fp} (h : Holding l v) {i} (hi : i < v.length) : Word l[i]! v[i]! := by
  rw [getElem!_pos l i (h.size_eq ▸ hi)]; exact word_at h _
theorem holding_get {l : List U64} {v : List Fp} (e : l.length = v.length) (h : ∀ i < l.length, Word l[i]! v[i]!) : Holding l v :=
  List.ext_getElem (by simp [nats, e]) fun i h1 h2 => by
    have a : i < l.length := by simpa [nats] using h1
    have := h i a; rw [getElem!_pos v i (e ▸ a), getElem!_pos l i a] at this; simpa [nats, Word] using this
theorem rank_at {s r c x : ℕ} (hr : r < s) (hx : x < 256 * (ranked c s r).length) : let p := 256 * (r + s * (x / 256)) + x % 256
    p / 256 < c ∧ p / 256 % s = r ∧ 256 * (p / 256 / s) + p % 256 = x ∧ ∀ q, q / 256 % s = r → 256 * (q / 256 / s) + q % 256 = x → q = p := by
  intro p
  have e : p / 256 = r + s * (x / 256) := by omega
  have m : r + s * (x / 256) ∈ ranked c s r := by rw [ranked_eq hr]; exact List.mem_map.2 ⟨x / 256, List.mem_range.2 (by omega), rfl⟩
  refine ⟨e ▸ (ranked_mem.1 m).1, e ▸ (ranked_mem.1 m).2, by rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr]; omega, fun q a b => ?_⟩
  have := Nat.mod_add_div (q / 256) s
  rw [a, show q / 256 / s = x / 256 by omega] at this; omega
theorem rank_in {s r c q : ℕ} (hr : r < s) (a : q / 256 < c) (b : q / 256 % s = r) : 256 * (q / 256 / s) + q % 256 < 256 * (ranked c s r).length := by
  have m : q / 256 ∈ ranked c s r := ranked_mem.2 ⟨a, b⟩
  rw [ranked_eq hr] at m
  obtain ⟨i, hi, e⟩ := List.mem_map.1 m
  have := List.mem_range.1 hi
  rw [← e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr]; omega
/-- A loop that moves each place of the own rank, by the entry of the list that falls to it. -/
theorem rank_loop {α : Type} [Inhabited α] {σ : Sess} (pl : σ.pairs.place < σ.size) (few : σ.size ≤ 32) {c} (hc : c ≤ 640) (rank signers n : Usize) (hr : rank.val = σ.pairs.place)
    (hs : signers.val = σ.size) (hn : n.val = 256 * (ranked c σ.size σ.pairs.place).length) (v : alloc.vec.Vec α) (lv : 256 * c ≤ v.val.length)
    (Moved : ℕ → ℕ → α → Prop) (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (step : Usize → Usize → alloc.vec.Vec α → Span → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (go : ∀ x it it' t, nextOf it = ok (some x, it') → body (it, t) = do
      let i ← x / glaze_lasting_samples.params.DEGREE
      let i1 ← signers * i
      let i2 ← rank + i1
      let i3 ← glaze_lasting_samples.params.DEGREE * i2
      let i4 ← x % glaze_lasting_samples.params.DEGREE
      let p ← i3 + i4
      step x p t it') (stop : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (.done t))
    (one : ∀ x p (t : alloc.vec.Vec α) it, x.val < n.val → p.val < t.val.length → p.val < v.val.length → t.val[p.val]! = v.val[p.val]! →
      step x p t it ⦃ r => ∃ (t' : alloc.vec.Vec α) (y : α), r = .cont (it, t') ∧ t'.val = t.val.set p.val y ∧ Moved p.val x.val y ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.val.length = v.val.length ∧ ∀ q, if σ.Owns c q then Moved q (σ.within q) r.val[q]! else r.val[q]! = v.val[q]! ⦄ := by
  have := degree_val; have := big_size
  refine index_loop _ (fun k (r : alloc.vec.Vec α) => r.val.length = v.val.length ∧
    ∀ q, if σ.Owns c q ∧ σ.within q < k then Moved q (σ.within q) r.val[q]! else r.val[q]! = v.val[q]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · intro x it it' t hx e ⟨l, all⟩
    obtain ⟨a1, a2, a3, a4⟩ := rank_at pl (hn ▸ hx)
    have := ranked_le c σ.size σ.pairs.place
    have : σ.size * (x.val / 256) ≤ 32 * 640 := Nat.mul_le_mul few (by omega)
    rw [go x it it' t e]
    step as ⟨i, hi⟩
    rw [degree_val] at hi
    refine spec_bind (Usize.mul_spec (by rw [hs, hi]; omega)) fun i1 h1 => ?_
    rw [hs, hi] at h1
    step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨p, hp⟩
    rw [degree_val] at h3 h4
    have ep : p.val = 256 * (σ.pairs.place + σ.size * (x.val / 256)) + x.val % 256 := by omega
    rw [← ep] at a1 a2 a3 a4
    have old := all p.val
    rw [if_neg fun z => by have := z.2; unfold Sess.within at this; omega] at old
    refine spec_mono (one x p t it' hx (by omega) (by omega) old) fun r ⟨t', y, er, ey, hy⟩ => ⟨t', er, by simp [ey, l], fun q => ?_⟩
    rw [ey, set_get _ (by omega)]
    by_cases z : q = p.val
    · rw [if_pos z, if_pos (z ▸ ⟨⟨a1, a2⟩, by unfold Sess.within; omega⟩), z, show σ.within p.val = x.val from a3]; exact hy
    · have := all q
      rw [if_neg z]
      simpa only [show (σ.Owns c q ∧ σ.within q < x.val + 1) ↔ (σ.Owns c q ∧ σ.within q < x.val) from and_congr_right fun o =>
        ⟨fun h => lt_of_le_of_ne (by omega) fun e => z (a4 q o.2 e), fun h => by omega⟩] using this
  · intro it it' t e ⟨l, all⟩
    rw [stop it it' t e]
    refine (spec_ok _).2 ⟨_, rfl, l, fun q => ?_⟩
    simpa only [show (σ.Owns c q ∧ σ.within q < n.val) ↔ σ.Owns c q from and_iff_left_of_imp fun o => hn ▸ rank_in pl o.1 o.2] using all q

variable [X : glaze_lasting_levers.Ext] (w : Words64) {s : session.Session} {σ : Sess}
include w
theorem own_rank_spec {v c b} (hv : formOf v = ⟨256 * (ranked c σ.size σ.pairs.place).length, b, 0⟩) (hc : c ≤ 640) (hb : b ≤ 128) (x : Slice U8) (bound : Usize) :
    session.Session.own_rank v x bound ⦃ r => Alike (fun u y => nats u.val = y ∧ y.length = 256 * (ranked c σ.size σ.pairs.place).length ∧ ∀ z ∈ y, z < bound.val) r
      (σ.ownRank c b bound.val (bytes x.val)) ⦄ := by
  have := ranked_le c σ.size σ.pairs.place
  obtain ⟨fine, len, -⟩ := fine_form w (n := (ranked c σ.size σ.pairs.place).length) (b := b) (by omega) hb
  have e : 256 * (ranked c σ.size σ.pairs.place).length * b / 8 = 32 * (ranked c σ.size σ.pairs.place).length * b := by rw [mul_assoc, mul_assoc]; omega
  unfold session.Session.own_rank Sess.ownRank
  simp only [lift, bind_tc_ok]
  refine spec_bind (len_one hv (by omega) hb) fun n hn => ?_
  rw [check_eq, e, ← hn]
  by_cases c1 : x.len = n
  swap
  · rw [need_neg fun z => c1 (UScalar.eq_of_val_eq (by simpa using z))]; simp [c1, branch_err, residual_err, Alike, Bind.bind, Except.bind]
  have lx : x.val.length = n.val := by rw [← c1]; simp
  rw [need_pos (by simpa using lx)]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok]
  refine spec_bind (Long.read_long (hv ▸ fine) (by rw [hv, len, lx, hn])) fun u hu => ?_
  rw [hv] at hu
  generalize hU : unpack b _ (bytes x.val) = U
  have hu : nats u.val = U := hu.trans hU
  have lu := nats_len hu
  unfold session.Session.own_rank_loop
  refine spec_bind (all_loop _ (fun k => U[k]! < bound.val) _ _ _ (by simp) ?_ ?_) fun g hg => ?_
  · intro k it it' y _ hk e
    simp only [session.Session.own_rank_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    exact ⟨_, rfl, by rw [← nats_at hu (by simpa using hk), ← ha]; simp [Nat.mod_eq_of_lt (show bound.val < 340282366920938463463374607431768211456 by have := w.max; have := bound.hBounds; scalar_tac)]⟩
  · intro it it' y e
    simp only [session.Session.own_rank_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have all : g = true ↔ ∀ z ∈ U, z < bound.val := by
    rw [hg, List.forall_mem_iff_forall_getElem]
    exact ⟨fun a k hk => by have := a.2 k (by simp) (by simp; omega); rwa [getElem!_pos U k hk] at this, fun a => ⟨rfl, fun k _ hk => by
      rw [getElem!_pos U k (by simp at hk; omega)]; exact a k _⟩⟩
  rw [check_eq]
  cases g
  · rw [need_neg (by simpa using all)]; simp [branch_err, residual_err, Alike, Bind.bind, Except.bind]
  · rw [need_pos (all.1 rfl)]
    simpa [branch_ok, Alike, Bind.bind, Except.bind, pure, Except.pure] using ⟨hu, hU ▸ unpack_length .., all.1 rfl⟩
theorem multiplied_law [T : Streams.Laws] [Class.Laws] [R : Ring.Laws] (x : Slice U8) (h : SessionIs s σ) :
    Runs (s.multiplied x) (multiplied σ (bytes x.val)).run fun r => Goes σ 8 (fun _ _ => True) r.1 r.2 := by
  have f := h.fine; have sz := f.size; have fs := fits_small f.plan; have wd := widths sz.1 sz.2; have := big_size
  have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have q := (PairsIs.at h.pairs).2.1
  unfold session.Session.multiplied multiplied
  refine turn_gate h.numbers.2.1 7#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 7 := st
  simp only [ended]
  refine Runs.step (spec_mono (T.len h.pairs) fun n hn => ?_)
  have hn : n.val = σ.size := hn
  refine Runs.step (spec_mono (carry_form_spec s.plan (h.plan ▸ f.plan) n (by omega) (by omega) _ (by omega)) fun v hv => Runs.step ?_)
  rw [h.plan, hn, q] at hv
  step as ⟨i, hi⟩
  rw [← hn, ← hi, hn]
  refine gate (own_rank_spec w hv (by omega) (by omega) x i) (fun e _ => by simp [residual_err, stopped h.plan]) fun u cy _ ⟨hu, lu, su⟩ => ?_
  have := ranked_le σ.plan.products.length σ.size σ.pairs.place
  refine Runs.step (spec_mono (carried_spec u.deref (deref_val u ▸ hu) (lu ▸ Dvd.intro _ rfl) (by omega) fun z m => (su z m).trans (by omega)) fun off ho => Runs.some ?_)
  have lo : (Ring.carried cy).length = cy.length := by simp [Ring.carried, GlazeLasting.Ring.slotsOf_length]
  have l1 := ho.size_eq; have l2 := h.slots.2.size_eq; have l3 := f.products (by omega)
  unfold session.Session.multiplied_loop
  refine spec_bind (rank_loop pl sz.2 (c := σ.plan.products.length) (by omega) _ n off.len q hn (by simp; omega) s.products (by omega)
    (fun p x b => Word b (σ.products[p]! - (Ring.carried cy)[x]!)) _ (fun x p t it => do
      let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) t p
      let f1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) off x
      let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) t p
      ok (.cont (it, back f2))) (fun x it it' t e => ?_) (fun it it' t e => ?_) fun x p t it hx hp hp' same => ?_) fun r ⟨lr, all⟩ => (spec_ok _).2 ?_
  · simp only [session.Session.multiplied_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut]
  · simp only [session.Session.multiplied_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · have hx : x.val < off.val.length := by simpa using hx
    rw [MoulinUnaided.Wire.vec_at t hp, bind_tc_ok, MoulinUnaided.Wire.vec_at off hx, bind_tc_ok, same]
    refine spec_bind (MoulinUnaided.fp_sub (word_get h.slots.2 (by omega)) (word_get ho (by omega))) fun y hy => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨_, y, rfl, by simp [hb], hy⟩
  · refine went trivial { h with
      numbers := ⟨h.numbers.1, by simp [session.READY], h.numbers.2.2⟩, slots := ⟨h.slots.1, ?_⟩
      fine := { f with tags := by simpa [st, Sess.size] using f.tags, keys := by simpa [st, Sess.size] using f.keys, phase := nofun, z := by simpa [st] using f.z
                       verdict := nofun, products := fun _ => by simpa using l3, cleared := fun _ => f.cleared (by omega) } } ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
    refine holding_get (by rw [List.length_mapIdx]; exact lr.trans l2) fun k hk => ?_
    have hk : k < s.products.val.length := hk.trans_eq lr
    have old := word_get h.slots.2 (i := k) (by omega)
    have := all k
    rw [getElem!_pos (List.mapIdx _ _) k (by simp; omega), List.getElem_mapIdx, ← getElem!_pos σ.products k (by omega)]
    split at this <;> rename_i o
    · rw [if_pos o]; exact (getElem!_pos σ.products k (by omega)).symm ▸ this
    · rw [if_neg o, this]; exact old

end Refine.GlazeLevers.Session
