import Refine.FrazilRobust.Proof.Ahead.Root
import Refine.FrazilRobust.Proof.Ahead.Hold
/-! # The pass of the run for u -/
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
open frazil_robust.commit (At)
open Refine.Frazil.Batch (at_vec)
open _root_.MoulinTables.Two (near)

theorem waiting_spec {x} (hx : IsModulus x P) (n : Nonce) (shown : alloc.vec.Vec U32) (hu : Sized 256 P n.drawn.u.val) (hs : Sized 256 (2 ^ 17) shown.val)
    (hl : Sized 1280 q n.drawn.lanes.val) :
    ahead.waiting (some n) x shown ⦃ r => r = some (waitingOn n (nats shown.val)) ∧ FitReady (waitingOn n (nats shown.val)) ⦄ := by
  have := hu.1; have := hs.1
  unfold ahead.waiting ahead.waiting_loop
  simp only [clone_eq core.clone.CloneU32 fun _ => rfl, clone_eq core.clone.CloneU64 fun _ => rfl, bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.Roots.rewrite_loop _ (fun j (v : U64) =>
    v.val = ((n.drawn.u.val[j]!).val + near P ((shown.val[j]!).val : ZMod (2 ^ 17))) % P) _ _ (by simp) ?_ ?_) fun u ⟨l, p⟩ => ?_
  · rintro j it it' y hj en l e
    have hj : j.val < 256 := by simpa [hu.1] using hj
    have l : y.val.length = 256 := by simpa [hu.1] using l
    simp only [ahead.waiting_loop.body, en, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Roots.vget y j (by omega), e,
      SeedEngine.Proof.Roots.vget shown j (by omega), lift_eq]
    refine spec_bind (Pₘ := fun c : U64 => c.val = 2 ^ 17) (by step; simp [*, U64.size, U64.numBits]) fun c hc => ?_
    rw [← bind_assoc]
    refine spec_bind (raise_spec hx _ _ c (hu.2 _ (Batch.get_mem (by omega))) hc (by simpa using hs.2 _ (Batch.get_mem (by omega)))) fun w hw => ?_
    simp only [at_mut y j (by omega), bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨w, by simpa using hw, rfl⟩
  · rintro it it' y en
    simp only [ahead.waiting_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
  have l : u.val.length = 256 := by simpa [hu.1] using l
  have e : nats u.val = List.zipWith (fun u (v : ℕ) => (u + near P (v : ZMod (2 ^ 17))) % P) (nats n.drawn.u.val) (nats shown.val) :=
    List.ext_getElem (by simp; omega) fun j h1 h2 => by
      have hj : j < 256 := by simpa [l] using h1
      rw [← getElem!_pos, SeedEngine.Proof.Gr.nats_at, p j (by simpa [hu.1] using hj), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]; simp [nats]
  simp only [waitingOn, wordsOf_of e, numbers32_of rfl, zero_digest, toVec_nil]
  refine (spec_ok _).2 ⟨rfl, ⟨hl, ⟨l, fun x hx => ?_⟩, hs⟩, by simp⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show x ∈ u.val from hx)
  rw [← getElem!_pos, p j (by simpa [hu.1, l] using hj)]; exact Nat.mod_lt _ (by decide)

theorem opening_le {p t} (R : Row p t) (a : Site) (j) : openingSize p a j ≤ 2 ^ 14 := by
  have := R.n
  have : a.sent 0 j ≤ 1280 := by unfold Site.sent; split <;> simp [places]
  unfold openingSize; omega

variable [X : Ext] [L : Laws]
theorem all_shown_spec (W : Words64) {g t s} (R : Row g.profile t) (I : IsSource g s) (O : Opening) (r : Run) (n : Usize) (hn : n.val = s.order.attempts.val)
    (hO : O.rows.val.length = min s.slots.val s.order.attempts.val) (h : ∀ a ∈ O.rows.val.zipIdx, a.1.shown.val < r.store.publics.val.length ∧
      Sized (256 * inSlotOf s.order.attempts.val s.slots.val a.2) (2 ^ 17) ((heardIn r.store.publics).wide a.1.shown.val)) :
    ahead.all_shown O s r n ⦃ v => v.val.map (nats ·.val) = (List.range n.val).map (openedU (heardIn r.store.publics) s O) ⦄ := by
  have N := counts_of W R.robust I
  have := N.attempts
  unfold ahead.all_shown ahead.all_shown_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U32)) => v.val.map (nats ·.val) = (List.range k).map (openedU (heardIn r.store.publics) s O))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi en hv
    have k : slotOf s i.val < O.rows.val.length := hO ▸ lt_min (Nat.mod_lt _ N.slots.1) ((Nat.mod_le ..).trans_lt (hn ▸ hi))
    have z := h (_, _) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem k))
    have l : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [ahead.all_shown_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind ((L.describes W _ _ r _ _ g s (L.hearing.1 r) R.robust I i).2 O (hn ▸ hi) ⟨_, List.getElem?_eq_getElem k, z.1, z.2.1⟩) fun u hu => ?_
    rw [push_eq v u (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [toVec_val (by simp; omega), List.range_succ, List.map_append, List.map_append, hv]; simp [hu]⟩
  · rintro it it' v en hv
    simp only [ahead.all_shown_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
omit X L in
theorem opened_bounded {p s} (N : Counts p s) {O : Opening} {n h} (hO : O.rows.val.length = min s.slots.val s.order.attempts.val)
    (H : ∀ a ∈ O.rows.val.zipIdx, a.1.shown.val < n ∧ Sized (256 * inSlotOf s.order.attempts.val s.slots.val a.2) (2 ^ 17) (h.wide a.1.shown.val))
    {y} (hy : y < s.order.attempts.val) : Bounded 256 (2 ^ 17) (openedU h s O y) := by
  have k : slotOf s y < O.rows.val.length := hO ▸ lt_min (Nat.mod_lt _ N.slots.1) ((Nat.mod_le ..).trans_lt hy)
  have z := (H (_, _) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem k))).2
  have : y / s.slots.val < inSlotOf _ _ (slotOf s y) := in_slot N.slots.1 hy
  rw [openedU, List.getElem?_eq_getElem k]
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi := List.mem_range.1 hi
  rw [SeedEngine.Proof.Gr.nats_at]
  exact (Nat.mod_le ..).trans_lt (z.2 _ (Batch.get_mem (by rw [z.1]; dsimp only; omega)))

theorem open_one_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) {a} {y : ℕ} (ea : siteIn a = b.site y) (F : (siteIn a).Fits b.group.profile) {n}
    (D : b.Drew y n) (G : b.Formed y n) (audited : Bool) (ha : audited = true ↔ y ∈ nats b.work.audited.val) (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 30) :
    ahead.open_one n (b.group.profile, a, b.holder.keys.me) audited out ⦃ r => bytes r.val = bytes out.val ++ sentAtPass b y n ∧
      r.val.length ≤ out.val.length + 2 ^ 14 ⦄ := by
  have R := holder_row H
  have me := holder_me H
  have := R.n; have := usize_big
  have hx : n.x.val.val.length = deg b.holder.share.group.profile * 2816 := G.1.1.trans (congrArg (· * 2816) R.deg)
  unfold ahead.open_one sentAtPass
  simp only [uncurry_apply_pair, sends_eq W R.robust F (show b.holder.keys.me.val < 32 by omega), bind_tc_ok, unwrap_eq, whole_eq,
    clone_eq core.clone.CloneU32 fun _ => rfl, copy_eq core.clone.CloneU64 fun _ => rfl, copy_eq seed_engine.k.K.Insts.CoreCloneClone fun _ => rfl, deref_val, toVec_self]
  by_cases M : b.Member y
  swap
  · have M' : (siteIn a).members.testBit b.holder.keys.me.val = false := by rw [ea]; exact Bool.eq_false_iff.2 M
    simp [M', M]
  have M' : (siteIn a).members.testBit b.holder.keys.me.val = true := ea ▸ M
  simp only [M', if_true, M, not_true, if_false]
  cases audited
  · rw [if_neg (by simp), if_neg (by simpa using ha)]
    have := size_le R (b.site y) b.me
    have := G.2.2 M
    step as ⟨u, hu⟩
    have : u.val.length = out.val.length + 32 := by simp [hu]
    refine spec_mono (extend_spec u _ (by simp; unfold Bench.group at *; omega)) fun v hv => ⟨by simp [hv, hu], ?_⟩
    simp [hv, hu]; unfold Bench.group at *; omega
  · rw [if_pos rfl, if_pos (ha.1 rfl)]
    refine spec_bind (part_spec W R F 0#usize _ (by simp) me _ (by simpa using hx)) fun u ⟨hu, su⟩ => ?_
    refine spec_bind (part_spec W R F 1#usize _ (by simp) me _ (by simpa using hx)) fun v ⟨hv, sv⟩ => ?_
    have s1 : (siteIn a).sent 1 b.holder.keys.me.val = 1536 := by simp [Site.sent, Site.panel, M', places]
    obtain ⟨-, -, size, put⟩ := L.openings W _ a b.holder.keys.me R.robust (by omega)
    have fit : (shownIn ⟨n.salt.val, n.keys.val, Array.make 2#usize [u.val, v.val], n.drawn.mask⟩).Fits b.group.profile (siteIn a) b.holder.keys.me.val :=
      ⟨⟨by simp [shownIn], by simpa [shownIn, elsK, M] using D.2.2.2.2⟩, bounded_of su, bounded_of (s1 ▸ sv), bounded_of D.1⟩
    refine spec_mono (put _ out fit (by omega)) fun r hr => ⟨?_, ?_⟩
    · rw [hr]; simp only [deref_val, ea] at hu hv
      exact congrArg _ (congrArg Shown.bytes (by simp only [shownIn, Bench.centres]; congr 1))
    · have := opening_le R (siteIn a) b.holder.keys.me.val
      rw [← bytes_length, hr, List.length_append, bytes_length, (size _ fit).1]; exact Nat.add_le_add_left this _

theorem room_spec (W : Words64) {h : Holder} (H : FitHolder h) (A : Ahead) (I : IsSource h.share.group A.source) (l : A.nonces.val.length ≤ 128) :
    Ahead.room A h ⦃ _ => True ⦄ := by
  have R := holder_row H
  have me := holder_me H
  have := R.n; have := usize_big
  unfold Ahead.room Ahead.room_loop
  simp only [group_eq, bind_tc_ok]
  refine index_loop _ (fun k (n : Usize) => n.val ≤ 2 ^ 14 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' n hi en hn
    have hi : i.val < 128 := by simp at hi; omega
    simp only [Ahead.room_loop.body, en, bind_tc_ok, uncurry_apply_pair, me_eq]
    refine spec_bind (site_spec W R.robust I i hi) fun a _ => spec_bind (L.openings W _ a h.keys.me R.robust (by omega)).1 fun c hc => ?_
    have := opening_le R (siteIn a) h.keys.me.val
    step as ⟨k, hk⟩
    exact ⟨_, rfl, by omega⟩
  · rintro it it' n en -
    simp only [Ahead.room_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩

theorem pass_one_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (I : IsSource b.group b.work.source) {x} (hx : IsModulus x P) (A : Ahead)
    (eA : A.source = b.work.source ∧ A.audited = b.work.audited) (held : stock.Held) (y : Usize) (hy : y.val < 128) (lh : y.val < held.attempts.val.length) {n}
    (hn : A.nonces.val[y.val]? = some (some n)) (D : b.Drew y.val n) (G : b.Formed y.val n) (shown : alloc.vec.Vec U32) (hs : Sized 256 (2 ^ 17) shown.val)
    (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 30) :
    Ahead.pass_one A (b.holder, x) held (y, shown) out ⦃ good A' held' out' => good = true ∧ bytes out'.val = bytes out.val ++ sentAtPass b y.val n ∧
      out'.val.length ≤ out.val.length + 2 ^ 14 ∧ FitReady (waitingOn n (nats shown.val)) ∧ if y.val ∈ nats b.work.audited.val then A' = A ∧ held' = held else
        A' = { A with nonces := A.nonces.set y none } ∧ held' = { held with attempts := held.attempts.set y (some (waitingOn n (nats shown.val))) } ⦄ := by
  have R := holder_row H
  obtain ⟨ln, hn⟩ := List.getElem?_eq_some_iff.1 hn
  obtain ⟨w, ew, rfl, fit⟩ := spec_imp_exists (waiting_spec hx n shown D.2.2.2.1 hs D.2.1)
  unfold Ahead.pass_one ahead.open_at
  simp only [uncurry_apply_pair, group_eq, me_eq, bind_tc_ok, at_vec _ y ln, hn, holds_eq, ew, at_mut _ y lh, at_mut _ y ln, eA.1, eA.2, if_true]
  refine spec_bind (site_spec W R.robust I y hy) fun a ⟨ea, F⟩ => spec_bind ((((L.sets W).2 0#usize (by simp)).2.2.1 _).1 y) fun c hc => ?_
  have hc : c = true ↔ y.val ∈ nats b.work.audited.val := by
    rw [hc, deref_val]; exact ⟨mem_nats, fun h => by obtain ⟨z, hz, e⟩ := List.mem_map.1 h; rwa [← UScalar.eq_of_val_eq e]⟩
  rw [bind_assoc]
  refine spec_bind (open_one_spec W H ea F D G c hc out lo) fun o ⟨ho, l⟩ => ?_
  simp only [bind_tc_ok, uncurry_apply_pair, if_true]
  cases c
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, ho, l, fit, (if_neg (by simpa using hc)).mpr ⟨rfl, rfl⟩⟩
  · simp only [if_true, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, ho, l, fit, (if_pos (hc.1 rfl)).mpr ⟨rfl, rfl⟩⟩

end Refine.FrazilRobust.Proof.Ahead
