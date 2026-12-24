import Refine.GlazeLevers.Proof.Session.Small
import Refine.GlazeSamples.Proof.Session
/-! # Handed messages and hashes -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val messages_loop message fails tests_loop upload uploaded project projected early testEarly crossed multiply multiplied commit others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec
open GlazeSamples (Loaded Macs IsLoaded IsWrite IsOn Packed.Laws Load.Laws hashed blank dot modQ onQ)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeJoined (cut)

theorem read_shape {σ : Sess} {step ctx x count m} (h : σ.read step ctx x count = .ok m) :
    m.length = σ.others.length ∧ ∀ y ∈ m, y.1.length = count ∧ y.2.1.length = (132 * count + 7) / 8 := by
  unfold Sess.read need at h
  dsimp only at h
  split_ifs at h with _ _ all <;> cases h
  refine ⟨by simp [cut], fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (all z hz)
  simpa [hv] using unpackZ_length hv

variable [X : Ext] [Arith.Laws] {s : session.Session} {σ : Sess}
omit X in
theorem message_spec (x : Slice U8) (count : Usize) (hc : count.val ≤ 5) (lx : x.val.length = (132 * count.val + 7) / 8 + 64) : session.message x count ⦃ r =>
    let c := (132 * count.val + 7) / 8
    Option.Rel (fun a v => AreZ a.1.val v ∧ bytes a.2.1.val = (bytes x.val).take c ∧ bytes a.2.2.val = (bytes x.val).drop c) r (unpackZ count.val ((bytes x.val).take c)) ⦄ := by
  have := big_size
  unfold session.message
  step as ⟨c, hc'⟩
  have ec : c.val = (132 * count.val + 7) / 8 := by simp at hc'; omega
  step as ⟨u, hu, lu⟩
  have eu : bytes u.val = (bytes x.val).take c.val := by rw [hu, slice_bytes]; simp
  refine spec_bind (Arith.Laws.unpack u count (by omega)) fun r hr => ?_
  rw [eu, ec] at hr
  generalize unpackZ count.val _ = U at hr ⊢
  cases hr with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some hv =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step as ⟨u', hu', _⟩
    refine spec_bind (to_vec_val _ (fun _ => rfl) _) fun a ha => ?_
    step as ⟨t, ht, _⟩
    refine spec_bind (to_vec_val _ (fun _ => rfl) _) fun b hb => (spec_ok _).2 (.some ⟨hv, ?_, ?_⟩)
    · rw [ha, hu', slice_bytes, ec]; simp
    · rw [hb, ht, ← ec]; simp [bytes, List.map_drop]
omit [Arith.Laws] in
theorem context_spec (dg : Std.Array U8 64#usize) (x : Slice U8) (h : x.length < 2 ^ 32) :
    session.upload_context dg x ⦃ r => bytes r.val = GlazeSamples.Session.context (bytes dg.val) (bytes x.val) ⦄ := by
  unfold session.upload_context
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.Argument.labelled_after _ "glaze-samples/upload" (by decide) (by decide) (by decide)) fun a ha => ?_
  refine spec_bind (Glaze.Argument.after_string a _ ha (by simp)) fun x1 e1 => spec_bind (Glaze.Argument.after_string x1 x e1 h) fun x2 e2 => ?_
  refine spec_mono (Mldsa.digest64_spec x2 e2.2) fun r hr => ?_
  rw [hr, Mldsa.labelled_eq _ _ e2.1, GlazeSamples.Session.context, Glaze.digest]
  simp [Glaze.stream, Glaze.strings, Glaze.cshake]
omit [Arith.Laws] in
theorem tagged_spec [Streams.Laws] (hp : PairsIs s.pairs σ.pairs) (j : Usize) (step : U8) (cx : Std.Array U8 64#usize) (x : Slice U8) (hj : j.val < σ.size)
    (lx : x.val.length < 2 ^ 32) : s.tagged j step cx x ⦃ b => b = (σ.pairs.handed j.val step.val (bytes cx.val) (bytes x.val)).isSome ⦄ := by
  unfold session.Session.tagged
  simp only [lift, bind_tc_ok]
  refine spec_bind (Streams.Laws.handed j step _ x hp hj (by simp) (lx.trans (by norm_num))) fun r hr => (spec_ok _).2 ?_
  simp only [Array.val_to_slice] at hr
  rw [← hr]; cases r <;> simp
theorem read_spec [Streams.Laws] (hp : PairsIs s.pairs σ.pairs) (step : U8) (context : Std.Array U8 64#usize) (x : Slice U8) (count : Usize) (h1 : count.val ≤ 5) :
    s.read step context x count ⦃ r => Alike (MessagesAre ·.val) r (σ.read step.val (bytes context.val) (bytes x.val) count.val) ⦄ := by
  have := big_size; have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have few : σ.size ≤ 32 := hp.2.2.2.1; have cn := others_count pl
  have tag : glaze_lasting.pairs.TAG.val = 32 := by simp [glaze_lasting.pairs.TAG]
  unfold session.Session.read Sess.read
  refine spec_bind (others_spec hp) fun o ho => ?_
  have lo := GlazeLasting.Session.nats_length ho
  step as ⟨c, hc⟩; step as ⟨c1, hc1⟩; step as ⟨size, hsz⟩
  have es : size.val = c.val + 96 := by omega
  rw [← hc, ← es]
  have most (k) (hk : k ≤ σ.others.length) : size.val * k ≤ 2 ^ 20 * 32 := Nat.mul_le_mul (by omega) (by omega)
  have := most _ le_rfl
  have ll : o.len.val = σ.others.length := by simpa using lo
  step as ⟨t, ht⟩
  have ht : t.val = size.val * σ.others.length := by simpa [lo] using ht
  rw [check_eq]
  by_cases q : (bytes x.val).length = size.val * σ.others.length; swap
  · rw [need_neg q, decide_eq_false fun e => q (by rw [bytes_length, ← ht, ← e]; simp)]
    simp [branch_err, residual_err, Alike, Bind.bind, Except.bind]
  have lx : x.val.length = size.val * σ.others.length := by simpa using q
  have inside (k) (hk : k < σ.others.length) : size.val * k + size.val ≤ x.val.length := by
    rw [lx, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
  rw [need_pos q, decide_eq_true (UScalar.eq_of_val_eq (by simp [lx, ht]))]
  simp only [if_true, bind_tc_ok, branch_ok]
  unfold session.Session.read_loop0
  refine spec_bind (all_loop _ (fun k => (σ.pairs.handed σ.others[k]! step.val (bytes context.val)
    (cut size.val σ.others.length (bytes x.val))[k]!).isSome) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' y _ hi e
    have hi : i.val < σ.others.length := by simpa [lo] using hi
    have := inside _ hi; have := most _ hi
    simp only [session.Session.read_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, hj⟩; step as ⟨a, ha⟩; step as ⟨i1, hi1⟩
    step as ⟨b, hb⟩
    rw [hi1, Nat.mul_succ] at hb
    step as ⟨u, hu, lu⟩
    have ej : j.val = σ.others[i.val]! := by rw [hj]; exact nats_get ho _
    refine spec_bind (tagged_spec hp j step context u (ej ▸ (others_at hi).1) (by simp at lu; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [GlazeLasting.Session.cut_at _ hi, ← ej, show List.take size.val (List.drop (size.val * i.val) (bytes x.val)) = bytes u.val by
      rw [hu, slice_bytes, ha, hb, Nat.add_sub_cancel_left], hr]
    simp
  · intro it it' y e
    simp only [session.Session.read_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  rw [check_eq]
  cases b
  · rw [need_neg fun all => by simpa using hb.2 ⟨rfl, fun k _ hk => all k (by simpa [lo] using hk)⟩]
    simp [branch_err, residual_err, Alike, Bind.bind, Except.bind]
  rw [need_pos fun k hk => (hb.1 rfl).2 k (by simp) (by simpa [lo] using hk)]
  simp only [if_true, bind_tc_ok, branch_ok]
  generalize hP : cut size.val σ.others.length (bytes x.val) = parts
  have lP : parts.length = σ.others.length := by simp [← hP, cut]
  let f (m : Common.Bytes) := ((unpackZ count.val (m.take c.val)).getD [], m.take c.val, (m.drop c.val).take 64)
  unfold session.Session.read_loop1
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec _ × Bool => (r.2 = true ↔ ∀ m ∈ parts, (unpackZ count.val (m.take c.val)).isSome) ∧
    (r.2 = true → MessagesAre r.1.val (parts.map f)))
    (index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec zq.Zq × alloc.vec.Vec U8 × alloc.vec.Vec U8) × Bool) => r.1.val.length ≤ k ∧
      (r.2 = true ↔ ∀ m ∈ parts.take k, (unpackZ count.val (m.take c.val)).isSome) ∧
      (r.2 = true → MessagesAre r.1.val ((parts.take k).map f))) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, MessagesAre]) ?_ ?_) ?_
  · rintro i it it' ⟨out, ok⟩ hi e ⟨g0, g1, g2⟩
    have hi : i.val < σ.others.length := by simpa [lo] using hi
    have := inside _ hi; have := most _ hi
    have tk : parts.take (i.val + 1) = parts.take i.val ++ [((bytes x.val).drop (size.val * i.val)).take size.val] := by
      rw [List.take_add_one, ← GlazeLasting.Session.cut_at _ hi, hP]; simp [lP, hi]
    simp only [session.Session.read_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, tk]
    dsimp only at g0 g1 g2
    step as ⟨a, ha⟩; step as ⟨a', ha'⟩; step as ⟨b, hb⟩; step as ⟨b', hb'⟩; step as ⟨u, hu, lu⟩
    have eu : bytes u.val = (((bytes x.val).drop (size.val * i.val)).take size.val).take (c.val + 64) := by
      rw [hu, slice_bytes, ha, show b'.val - size.val * i.val = c.val + 64 by omega, List.take_take, min_eq_left (by omega)]
    refine spec_bind (message_spec u count h1 (by simp at lu; omega)) fun r hr => ?_
    dsimp only at hr
    rw [← hc, eu, List.take_take, min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left] at hr
    generalize hU : unpackZ count.val _ = U at hr
    cases hr with
    | none => exact (spec_ok _).2 ⟨_, rfl, g0.trans (Nat.le_succ _), by simp [hU], nofun⟩
    | some hv =>
      refine spec_bind (push_val _ _ (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, by simp [hy]; omega,
        by simpa only [List.forall_mem_append, List.forall_mem_singleton, hU, Option.isSome_some, and_true] using g1, fun ok' => ?_⟩
      rw [hy, List.map_append]
      exact List.rel_append (g2 ok') (.cons (by simpa only [f, hU, Option.getD_some] using hv) .nil)
  · rintro it it' ⟨out, ok⟩ e g
    simp only [session.Session.read_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lP, lo])] at g
    exact (spec_ok _).2 ⟨_, rfl, g.2⟩
  rintro ⟨out, ok⟩ ⟨g1, g2⟩
  simp only [Std.uncurry_apply_pair, check_eq]
  cases ok
  · rw [need_neg fun all => by simpa using g1.2 all]
    simp [branch_err, residual_err, Alike, Bind.bind, Except.bind]
  · rw [need_pos (g1.1 rfl)]
    simpa [branch_ok, Alike, Bind.bind, Except.bind, pure, Except.pure, f] using g2 rfl

theorem hashed_spec [Packed.Laws] (cx : Std.Array U8 64#usize) (p v : Usize) (m : Slice U8) (x : Slice zq.Zq) {y} (hx : AreZ x.val y) (hm : m.length < 2 ^ 32)
    (few : y.length < 2 ^ 20) : session.hashed cx (Array.make 2#usize [p, v]) m x ⦃ r => bytes r.val = hashed (bytes cx.val) p.val v.val (bytes m.val) y ⦄ := by
  have := big_size; have lx := hx.length
  unfold session.hashed
  step as ⟨p', hp⟩; step as ⟨v', hv⟩
  step as ⟨n, _⟩
  have : n.val < 2 ^ 30 := by simp at *; omega
  step as ⟨n', _⟩
  simp only [Store.zero_new, Store.zero_deref_mut, Store.zero_deref, bind_tc_ok, lift, Std.uncurry_apply_pair]
  refine spec_bind (Arith.Laws.pack x _ hx (by simp [alloc.vec.Vec.with_capacity]; omega)) fun o ho => ?_
  have lo : o.val.length < 2 ^ 32 := by rw [← bytes_length, ho]; simp [alloc.vec.Vec.with_capacity]; omega
  refine spec_mono (Packed.Laws.hash _ m _ p' v' (by simp) hm (by simpa using lo)) fun r hr => ?_
  rw [hr, deref_val, ho, hp, hv]; simp [hashed, alloc.vec.Vec.with_capacity]

end Refine.GlazeLevers.Session
