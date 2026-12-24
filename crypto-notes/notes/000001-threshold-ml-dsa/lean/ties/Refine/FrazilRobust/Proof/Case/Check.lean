import Refine.FrazilRobust.Proof.Case.Early
import Refine.SeedEngineFirm.Proof.Record
/-! # The kind 5 -/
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
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.letter (Reader)
open seed_engine.firm.dispute (Basic)
open frazil_robust.ahead (Ahead)
open Refine.Frazil.Sources (window window_read)
open Refine.SeedEngineFirm (logIn logOf)
variable [X : Ext] {aes : Cipher} {sh : Share} {k : Keys}

omit X in
theorem negate_spec (out r : Slice U64) (h : out.val.length ≤ r.val.length) :
    case.negate out r ⦃ x => x.val.length = out.val.length ∧ ∀ j < out.val.length, (x.val[j]!).val = (2 ^ 64 - (r.val[j]!).val) % 2 ^ 64 ⦄ := by
  unfold case.negate case.negate_loop
  refine spec_mono (SeedEngine.Proof.Gr.each_loop _ (fun j (v : U64) => v.val = (2 ^ 64 - (r.val[j]!).val) % 2 ^ 64) _ _ (by simp) ?_ ?_) fun x ⟨l, p, _⟩ => ⟨l, by simpa using p⟩
  · intro i it it' y hi e ly _
    have hi : i.val < out.val.length := by simpa using hi
    simp only [case.negate_loop.body, e, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Roots.sget r i (by omega), core.num.U64.wrapping_neg]
    step as ⟨y', hy⟩
    exact ⟨_, BitVec.toNat_neg _, by rw [hy]⟩
  · intro it it' y e
    simp [case.negate_loop.body, e]
omit X in
theorem minus_spec (W : Words64) (x : Slice draw.OfAttempt) (κ slot m count : Usize) (f : ℕ → List ℕ) (hm : m.val ≤ 8) (hc : count.val ≤ 128)
    (hx : ∀ a < count.val, ∃ z ∈ x.val[κ.val * a + slot.val]?, negWide (nats z.r.val) = f (κ.val * a + slot.val) ∧ z.r.val.length = m.val * 256) :
    case.minus x (κ, slot) m count ⦃ r => nats r.val = laid κ.val slot.val m.val count.val 256 f ⦄ := by
  have := huge W
  have := x.property
  have : m.val * count.val ≤ 8 * 128 := Nat.mul_le_mul hm hc
  have : m.val * 256 * count.val = 256 * (m.val * count.val) := by ring
  simp only [case.minus, case.minus_loop]
  step as ⟨a, ha⟩
  refine spec_bind (Usize.mul_spec (x := a) (y := count) (by rw [ha]; scalar_tac)) fun b hb => spec_bind (zeros_spec _ _ rfl b) fun o ho => ?_
  step as ⟨n, hn⟩
  rw [laid, ← range_mul, ← hn]
  have near (k : ℕ) (h : k < n.val) : k % count.val < count.val ∧ k / count.val < m.val :=
    ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero fun c => by simp [hn, c] at h), Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hn])⟩
  refine runs_loop 256 n _ (fun k h => ?_) o (by rw [ho, List.length_replicate, hb, ha, hn]; omega) ?_ ?_
  · obtain ⟨z, -, e, l⟩ := hx _ (near k h).1
    have := (near k h).2
    rw [← e, List.length_take, List.length_drop, negWide, List.length_map, nats_length, l]; omega
  · intro k it it' y hk e ly
    obtain ⟨p, q⟩ := near _ hk
    simp only [case.minus_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_mut, alloc.vec.Vec.index, bind_assoc_eq, pure]
    step as ⟨i, hi⟩
    rw [← hi] at p ⊢
    obtain ⟨z, e1, e2, l⟩ := hx _ p
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e1
    step as ⟨i1, h1⟩
    step as ⟨u, hu⟩
    step as ⟨c, hc⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (window y.slice i2 i4 256 (by omega) (by show _ ≤ y.val.length; omega)) fun ⟨s, back⟩ ⟨s1, _, s3⟩ => ?_
    simp only [uncurry_apply_pair, bind_tc_ok, sat x u (by omega), hu, h1]
    step as ⟨i5, h5⟩
    refine spec_bind (from_spec _ i5 (by show _ ≤ (x.val[κ.val * i.val + slot.val]).r.val.length; omega)) fun t ht => ?_
    replace ht : t.val = (x.val[κ.val * i.val + slot.val]).r.val.drop i5.val := ht
    refine spec_bind (negate_spec s t (by rw [ht, List.length_drop]; omega)) fun s' ⟨t1, t2⟩ => ?_
    obtain ⟨b1, b2⟩ := s3 s' (t1.trans s1)
    refine (spec_ok _).2 ⟨_, rfl, b1, fun j => ?_⟩
    show ((back s').val[j]!).val = _
    rw [b2, h2]
    split
    · rw [t2 _ (by omega), List.getElem!_take_of_lt _ _ _ (by omega), List.getElem!_drop, ← e2, ht, List.getElem!_drop, h5, hc, ← nats_get, negWide,
        getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, getElem!_pos (nats _) _ (by simp; omega)]
    · rfl
  · intro it it' y e
    simp [case.minus_loop.body, e]
omit X in
theorem laid_map (κ slot m count len : ℕ) (f : ℕ → List ℕ) (g : ℕ → ℕ) : laid κ slot m count len (fun a => (f a).map g) = (laid κ slot m count len f).map g := by
  simp [laid, List.map_flatMap]
omit X in
theorem set_of_spec (l : Slice Usize) (hl : ∀ j ∈ nats l.val, j < 32) : case.set_of l ⦃ r => r.val = setOf (nats l.val) ⦄ := by
  unfold case.set_of case.set_of_loop
  refine index_loop _ (fun i (U : U32) => U.val = setOf ((nats l.val).take i)) _ _ _ _ (by simp) (by simp [setOf]) ?_ ?_
  · intro i it it' U hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [case.set_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi, lift]
    refine spec_bind (one_shift _ (hl _ (List.mem_map_of_mem (List.getElem_mem hi)))) fun a ha => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), setOf, List.foldl_append, ← setOf, ← h, UScalar.val_or, ha]
    simp [nats]
  · intro it it' U e h
    simp only [case.set_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem checked_runs (S : Sound aes) (G : Programs) (N : Nonces) (H : Holds sh k) (b more : Slice U8) {A} (hA : Recalls (degreeOf k.terms) A) (l : Slice Usize)
    (hl : ∀ j ∈ nats l.val, j < 32) :
    Tracks (case.checked (sh, k) (b, more, A) l) (Matches (· = ·)) (checkRows aes sh k (bytes b.val) (bytes more.val) A (nats l.val)) := by
  have W := S.words
  have := huge W
  have hp := H.share.group.row
  have C := SeedEngineFirm.Proof.records_holds W
  simp only [case.checked, checkRows, frazil.key.Share.impl.group, bind_tc_ok, show 128 = 64 + 64 from rfl, cut_add, lift]
  refine source_tracks W hp ⟨by simp, rfl⟩ l hl (by simp) fun s r u hs _ h => ?_
  have z := source_sizes hp hs
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_digest h (by simp) fun d _ _ h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_digest h (by simp) fun e r v h => ?_
  obtain ⟨t, et, ht⟩ := spec_imp_exists h.rest
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, List.take_left' (show (bytes d.val).length = 64 by simp), List.drop_left' (show (bytes d.val).length = 64 by simp), et]
  refine via (.plainly (ht ▸ C.2.2.2.1 t)) (by simp) ?_
  rintro ⟨rec, len⟩ _ el rfl
  have views : rec.views.val ≠ [] := fun c => by
    have := orElse_ok (ok_inj el)
    simp only [logOf] at this
    split at this
    · rename_i q
      simpa [logIn, c, q.1.ne'] using congrArg (·.views.length) (congrArg Prod.fst (Option.some.inj this))
    · cases this
  simp only [branch_ok, bind_tc_ok]
  refine .call (fun ⟨O, P⟩ eo => ?_) fun _ e => by simp [e]
  have lo := (G W _ k.terms s hp hs).2.2.2.1 O P eo
  simp only [eo, branch_ok, bind_tc_ok, uncurry_apply_pair, ne_digest, decide_eq_true_eq]
  refine .step ((sources_holds W).2.1 _ (by omega)) fun all ha => .step (SeedEngine.Proof.small_spec _ H.keys.1.valid) fun E ⟨hm, he, _⟩ => ?_
  have la : all.val.length = s.order.attempts.val := by simpa using congrArg List.length ha
  have lt (y) (m : y ∈ all.deref.val) : y.val < s.order.attempts.val := List.mem_range.1 (ha ▸ show y.val ∈ nats all.val from List.mem_map_of_mem (deref_val all ▸ m))
  refine .step (texts_spec W s _ more hA (by simp; omega)) fun tx htx => ?_
  obtain ⟨a, ea, h2⟩ := spec_imp_exists (beside_spec tx.deref)
  rw [deref_val] at h2 htx
  rw [← ha, ← htx, ← h2, ← ht, bytes_length]
  refine .test (fun c => .ask fun ⟨round, rings⟩ ey => ?_) fun c => ?_
  swap
  · by_cases c1 : len.val = t.val.length
    · rw [if_neg (by scalar_tac), ea, bind_tc_ok, if_pos fun q => c ⟨c1, q⟩]; simp
    · rw [if_pos (by scalar_tac)]; simp
  rw [if_neg (by scalar_tac), ea, bind_tc_ok, if_neg (by simp [c.2])]
  refine .step (C.2.1 rec views) fun n hn => ?_
  simp only [ey, bind_tc_ok, uncurry_apply_pair, ← hn]
  refine .test (fun c => ?_) fun c => by rw [if_pos (by scalar_tac)]; simp
  have v0 := List.length_pos_iff.2 views
  rw [if_neg (by scalar_tac), vix, vat _ 0#usize v0, bind_tc_ok, show (logIn rec).views[0]! = bytes rec.views.val[(0#usize : Usize).val].val by simp [logIn, v0]]
  refine .step ((G W _ k.terms s hp hs).2.2.2.2 d) fun nm hn => ?_
  simp only [← hn, ne_digest, bind_tc_ok, decide_eq_true_eq]
  refine .test (fun c => ?_) fun c => by rw [if_pos c]; simp
  rw [if_neg (not_not.2 c)]
  refine via (by simpa only [deref_val, runs_iff] using nonces_spec W G N H s all.deref tx.deref A hs (by simp; omega) lt hA) (by simp) ?_
  rintro x _ - ⟨rfl, lx, hx⟩
  refine .ask fun M em => .ask fun held eh => .demand fun ⟨lays, h64⟩ => ?_
  simp only [branch_ok, bind_tc_ok, em]
  refine .step (draws_holds aes S k _ s.rid s.slots _ _ H.keys.1 hp H.keys.2.1 z.1 z.2.1 (by simp; omega) fun y m => by
    have := lt y (by simpa using m); omega) fun ⟨dr, _⟩ ⟨hd, _⟩ => ?_
  obtain ⟨ld, hd⟩ := drew_at hd
  simp only [deref_val, la] at ld hd lx
  simp only [uncurry_apply_pair, giveRows, case.checked_loop]
  refine .both (P := fun M' r => r = .ok M') (Tracks.fold _ _ _ (fun _ M' r => r = .ok M' ∧ M'.plan = M.plan) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_
    (fun _ _ _ _ _ _ _ h => by cases h.1) fun _ _ _ _ e h => by simp [case.checked_loop.body, e, h.1]) ?_ fun _ _ h => by cases h
  · rintro i it it' M1 _ hi en ⟨⟨⟩, same⟩
    have hi : i.val < O.rows.val.length := by simpa using hi
    obtain ⟨y1, y2⟩ := lays (O.rows.val[i.val], i.val) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    have ring := H.share.vectors.ring.1
    have c128 := (inSlotOf_le (s := i.val) z.1).trans z.2.2.2.1
    have m8 := hm.bounds.2.1
    simp only [case.checked_loop.body, en, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi, frazil.key.Share.points, case.fill_holder,
      sat sh.ring.deref i (by simp; omega), Mirror.impl.plan, same, eh, Plan.count, vat M.plan.nodes _ y1, lift, alloc.vec.Vec.deref_mut, bind_assoc_eq,
      List.getElem_zipIdx, zero_add, deref_val]
    refine .step (Usize.div_spec _ (y := 256#usize) (by simp)) fun c hc => ?_
    have hc : c.val = inSlotOf s.order.attempts.val s.slots.val i.val := by
      rw [SeedEngine.Batch.node, getElem!_pos M.plan.nodes.val _ y1] at y2
      rw [hc, y2]; simp
    have inside (a) (h : a < c.val) : s.slots.val * a + i.val < s.order.attempts.val := of_its_slot (by omega) (hc ▸ h)
    refine .step (planes_spec W _ _ i _ c ((x.val.map (nats ·.val.val))[·]!) (by omega) (by omega) fun a h => ?_) fun p hp' =>
      .step (minus_spec W _ _ i _ c (minusR aes k s) (by omega) (by omega) fun a h => ?_) fun q hq => ?_
    · have := inside a h
      exact ⟨x.val[s.slots.val * a + i.val], by simp, by simp [lx, this], he ▸ hx _ (List.getElem_mem _)⟩
    · have lt := inside a h
      have := (hd _ lt (ld ▸ lt)).r
      rw [show all.val[s.slots.val * a + i.val].val = s.slots.val * a + i.val by simpa [nats, la, lt] using congrArg (·[s.slots.val * a + i.val]?) ha] at this
      exact ⟨dr.val[s.slots.val * a + i.val], by simp, by rw [this]; rfl, by
        rw [he]; exact (nats_length _).symm.trans ((congrArg List.length this).trans (Batch.planes_length ..))⟩
    refine .step (SeedEngine.Proof.Gr.cut_spec _ held h64) fun p' h1 => .step (SeedEngine.Proof.Gr.cut_spec _ held h64) fun q' h2 => ?_
    rw [laid_map, laid_map, ← he, ← hc, ← hp', ← hq, wordsOf_of (v := ⟨p'⟩) (l := (nats p.val).map _) h1, wordsOf_of (v := ⟨q'⟩) (l := (nats q.val).map _) h2,
      keyPlanes, getElem!_pos sh.ring.val _ (by omega), wordsOf_nats]
    refine .ask fun M2 e2 => .ask fun M3 e3 => .tail (.ask fun M4 e4 => .pure ?_)
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 sh.ring.val[i.val].deref fun _ _ => rfl)
    obtain rfl : v = sh.ring.val[i.val] := alloc.vec.Vec.ext _ _ (by rw [← deref_val sh.ring.val[i.val], hv]; rfl)
    simp only [e2, e3, ev, e4, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, (steady _ _ _ _ e4).trans ((steady _ _ _ _ e3).trans ((steady _ _ _ _ e2).trans same))⟩
  rintro M' _ ⟨⟩
  refine .step (set_of_spec l hl) fun U hU => ?_
  rw [set_of hU]
  refine .ask fun M'' e => .rich fun r' er => .pure ?_
  rw [dif_pos ⟨rec, rfl⟩] at er
  have same := (⟨rec, rfl⟩ : ∃ r, logIn r = logIn rec).choose_spec
  rw [Option.some.inj er] at same
  obtain rfl : r' = rec := by
    cases r'; cases rec
    simp only [logIn, SeedEngineFirm.Log.mk.injEq, bytes_inj] at same
    congr
    · exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ h => Std.Array.ext _ _ (bytes_inj.1 h)) same.1)
    · exact alloc.vec.Vec.ext _ _ same.2
  simp [e]

end Refine.FrazilRobust.Proof.Parts
