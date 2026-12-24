import Refine.GlazeLasting.Proof.Session.Small
/-! # The handed messages of a reply -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Words64)
open GlazeJoined (cut)
open MoulinUnaided.Engine (push_val)

theorem cut_at {w n : ℕ} (b : Common.Bytes) {k} (hk : k < n) : (cut w n b)[k]! = (b.drop (w * k)).take w := by simp [cut, hk]
theorem slice_bytes (x : List U8) (a b : ℕ) : bytes (x.slice a b) = ((bytes x).drop a).take (b - a) := by simp [List.slice, bytes, List.map_take, List.map_drop]
/-- What read gives has the count of the partners, and of the residues in each. -/
theorem read_shape {σ : Sess} {step ctx x size count m} (h : σ.read step ctx x size count = .ok m) :
    m.length = σ.others.length ∧ ∀ y ∈ m, y.1.length = count := by
  unfold Sess.read need at h
  dsimp only at h
  split_ifs at h with _ _ all <;> cases h
  refine ⟨by simp [cut], fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (all z hz)
  simpa [hv] using (unpackZ_length hv).1

variable [X : glaze_lasting.Ext] [Arith.Laws] [Streams.Laws] {s : session.Session} {σ : Sess}
theorem read_spec (hp : PairsIs s.pairs σ.pairs) (step : U8) (context : Std.Array U8 64#usize) (x : Slice U8) (size count : Usize)
    (h1 : (132 * count.val + 7) / 8 + 32 ≤ size.val) (h2 : size.val < 2 ^ 20) : s.read step context x size count ⦃ r =>
      Alike (fun v m => List.Forall₂ (fun a b => AreZ a.1.val b.1 ∧ bytes a.2.val = b.2) v.val m) r
        (σ.read step.val (bytes context.val) (bytes x.val) size.val count.val) ⦄ := by
  have := big_size; have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have few : σ.size ≤ 32 := hp.2.2.2.1; have cn := others_count pl
  have tag : pairs.TAG.val = 32 := by simp [pairs.TAG]
  unfold session.Session.read Sess.read
  refine spec_bind (others_spec hp) fun o ho => ?_
  have lo := nats_length ho
  have most (k) (hk : k ≤ σ.others.length) : size.val * k ≤ 2 ^ 20 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨c, hc⟩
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
    split
    · next c =>
      step as ⟨j, hj⟩; step as ⟨a, ha⟩; step as ⟨i1, hi1⟩
      step as ⟨b, hb⟩
      rw [hi1, Nat.mul_succ] at hb
      step as ⟨u, hu, lu⟩
      have ej : j.val = σ.others[i.val]! := by rw [hj]; exact nats_get ho _
      unfold session.Session.tagged
      simp only [lift, bind_tc_ok, LawfulMonad.bind_assoc]
      refine spec_bind (Streams.Laws.handed j step _ u hp (ej ▸ (others_at pl hi).1) (by simp) (by rw [lu]; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [cut_at _ hi, ← ej, show List.take size.val (List.drop (size.val * i.val) (bytes x.val)) = bytes u.val by
        rw [hu, slice_bytes, ha, hb, Nat.add_sub_cancel_left]]
      simp only [Array.val_to_slice] at hr
      rw [← hr]; cases r <;> simp [c]
    · next c => exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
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
  let f (m : Common.Bytes) := ((unpackZ count.val (m.take c.val)).getD [], (m.take (size.val - 32)).drop c.val)
  unfold session.Session.read_loop1
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec _ × Bool => (r.2 = true ↔ ∀ m ∈ parts, (unpackZ count.val (m.take c.val)).isSome) ∧
    (r.2 = true → List.Forall₂ (fun a b => AreZ a.1.val b.1 ∧ bytes a.2.val = b.2) r.1.val (parts.map f)))
    (index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec zq.Zq × alloc.vec.Vec U8) × Bool) =>
      (r.2 = true ↔ ∀ m ∈ parts.take k, (unpackZ count.val (m.take c.val)).isSome) ∧
      (r.2 = true → List.Forall₂ (fun a b => AreZ a.1.val b.1 ∧ bytes a.2.val = b.2) r.1.val ((parts.take k).map f))) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) ?_
  · rintro i it it' ⟨out, ok⟩ hi e ⟨g1, g2⟩
    have hi : i.val < σ.others.length := by simpa [lo] using hi
    have := inside _ hi; have := most _ hi
    have tk : parts.take (i.val + 1) = parts.take i.val ++ [((bytes x.val).drop (size.val * i.val)).take size.val] := by
      rw [List.take_add_one, ← cut_at _ hi, hP]; simp [lP, hi]
    simp only [session.Session.read_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, tk]
    dsimp only at g1 g2
    split; swap
    · next c => exact (spec_ok _).2 ⟨_, rfl, by simp only [List.forall_mem_append, ← g1]; simp [c], nofun⟩
    next fits =>
    step as ⟨a, ha⟩; step as ⟨a', ha'⟩; step as ⟨b, hb⟩; step as ⟨u, hu, lu⟩
    have eu : bytes u.val = (((bytes x.val).drop (size.val * i.val)).take size.val).take c.val := by
      rw [hu, slice_bytes, ha, hb, ha', Nat.add_sub_cancel_left, List.take_take, min_eq_left (by omega)]
    refine spec_bind (Arith.Laws.unpack u count (by omega)) fun r hr => ?_
    rw [eu] at hr
    generalize hU : unpackZ count.val _ = U at hr
    cases hr with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simp [hU], nofun⟩
    | some hv =>
      have lo' : out.val.length ≤ 32 := by have := (g2 fits).length_eq; simp at this; omega
      step as ⟨d, hd⟩; step as ⟨d', hd'⟩; step as ⟨i1, hi1⟩
      step as ⟨k, hk⟩
      rw [hi1, Nat.mul_succ] at hk
      step as ⟨k', hk'⟩; step as ⟨w, hw, lw⟩; step as ⟨z, hz⟩
      refine spec_bind (push_val _ _ (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, by simpa only [List.forall_mem_append, List.forall_mem_singleton, hU, Option.isSome_some, and_true, true_iff] using g1.1 fits, fun _ => ?_⟩
      rw [hy, List.map_append]
      refine List.rel_append (g2 fits) (.cons ⟨by simpa [f, hU] using hv, ?_⟩ .nil)
      rw [hz, hw, slice_bytes, hk', hk, hd', hd, tag]
      simp only [f, List.take_take, List.drop_take, List.drop_drop]
      congr 1; omega
  · rintro it it' ⟨out, ok⟩ e g
    simp only [session.Session.read_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lP, lo])] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  rintro ⟨out, ok⟩ ⟨g1, g2⟩
  simp only [Std.uncurry_apply_pair, check_eq, ← hc]
  cases ok
  · rw [need_neg fun all => by simpa using g1.2 all]
    simp [branch_err, residual_err, Alike, Bind.bind, Except.bind]
  · rw [need_pos (g1.1 rfl)]
    simpa [branch_ok, Alike, Bind.bind, Except.bind, pure, Except.pure, f] using g2 rfl

end Refine.GlazeLasting.Session
