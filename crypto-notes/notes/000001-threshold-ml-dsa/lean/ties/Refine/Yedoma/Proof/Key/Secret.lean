import Refine.Yedoma.Proof.Key.Pure
import Refine.Yedoma.Proof.Short
/-! # The secret vectors of a share -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open _root_.seed_engine (keys.Keys Abort)
open Refine.SeedEngine (Matches Words64 orOrder orElse pack split unpack unpackQ digest Either originBytes)
open Refine.SeedEngine.Seal (delta)
open Refine.SeedEngine.Proof
open Common (Bytes q)

@[step] theorem vector_bytes_spec (c : profile.Profile) (hc : (Profile.of c).Valid) :
    key.vector_bytes c ⦃ r => r.val = 352 * (23 + 10 * c.slots.val) ⦄ := by
  have := hc.slots.2.2
  have hs : c.slots.val ≤ 11 := this
  have := key_val
  unfold key.vector_bytes
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  rw [key_val] at h2
  omega

theorem secret_spec (W : Words64) (b : Slice U8) (bits : Usize) (m ov0 : U32) (hb : bits.val ≤ 30) (hm : 1 ≤ m.val) (hm' : m.val ≤ 2 ^ 31)
    (hl : 2816 * bits.val ≤ 8 * b.val.length) :
    key.secret b bits m ov0 ⦃ v o => nats v.val = split bits.val 2816 (number (bytes b.val)) ∧
      (o.val = 0 ↔ ov0.val = 0 ∧ ∀ x ∈ nats v.val, x < m.val) ⦄ := by
  have hk := key_val
  unfold key.secret
  step as ⟨out, ho⟩
  unfold key.secret_loop0
  refine index_loop _ (fun i (s : U32 × alloc.vec.Vec U32 × U64 × Usize × Usize) => s.2.1.val.length = 2816 ∧
    nats (s.2.1.val.take i) = split bits.val i (number (bytes b.val)) ∧ (s.1.val = 0 ↔ ov0.val = 0 ∧ ∀ x ∈ nats (s.2.1.val.take i), x < m.val) ∧
    s.2.2.2.1.val < 8 ∧ 8 * s.2.2.2.2.val = bits.val * i + s.2.2.2.1.val ∧
    s.2.2.1.val = number (bytes b.val) / 2 ^ (bits.val * i) % 2 ^ s.2.2.2.1.val) _ _ _ _ (by simp) ⟨by show out.val.length = 2816; rw [ho, List.length_replicate, hk], by simp [split, nats], by simp [nats], by simp, by simp,
      by simp [Nat.mod_one]⟩ ?_ ?_
  · rintro i it it' ⟨ov, v, x, u, c⟩ hi e ⟨h0, h1, hov, h2, h3, h4⟩
    dsimp only at h0 h1 hov h2 h3 h4
    simp only [key.secret_loop0.body, e, bind_tc_ok]
    have hi : i.val < 2816 := by omega
    have hk' : bits.val * i.val + bits.val ≤ 2816 * bits.val := by nlinarith
    have fill := Take.fill_spec W b bits x u c (bits.val * i.val) (by omega) h2 h3 (by omega) h4
    refine spec_bind (show key.secret_loop0_loop0 b bits x u c ⦃ _ ⦄ from fill) ?_
    rintro ⟨x1, u1, c1⟩ ⟨f1, f2, f3, f4⟩
    have p : 2 ^ bits.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hb
    have p0 : 0 < 2 ^ bits.val := by positivity
    step as ⟨y0, hy0⟩
    step as ⟨t, ht⟩
    have ht : t.val = 2 ^ bits.val := by
      rw [ht, Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits]; show _ < 2 ^ 32; omega)
    step as ⟨mk, hmk⟩
    step as ⟨old, back, hold, hback⟩
    step as ⟨y, hy⟩
    step as ⟨m1, hm1⟩
    obtain ⟨d, hd⟩ : ∃ d, u1.val = bits.val + d := ⟨u1.val - bits.val, by omega⟩
    have ey : y.val = number (bytes b.val) / 2 ^ (bits.val * i.val) % 2 ^ bits.val := by
      rw [hy, Scalar.and_low (k := bits.val) (by omega), hy0, UScalar.cast_val_eq,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show bits.val ≤ UScalarTy.U32.numBits by simp; omega)), f4, hd, pow_add, Nat.mod_mul_right_mod]
    have ylt : y.val < 2 ^ 30 := by rw [ey]; exact (Nat.mod_lt _ p0).trans_le p
    subst hback
    step as ⟨y', hy'⟩
    have ey' : y' = y := by rw [hy']; simp
    subst ey'
    step as ⟨g, hg⟩
    step as ⟨g1, hg1⟩
    step as ⟨ov1, hov1⟩
    step as ⟨x2, hx2⟩
    step as ⟨u2, hu2⟩
    have eg : g1.val = if m1.val < y'.val then 1 else 0 := by
      rw [hg1, hg]; exact Scalar.top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
    have et : (v.val.set i.val y').take (i.val + 1) = v.val.take i.val ++ [y'] := by
      rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega)]; rfl
    refine ⟨_, rfl, by simp [h0], ?_, ?_, by dsimp only; omega, by dsimp only; rw [mul_add]; omega, ?_⟩
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, et, nats_append, h1, split, split, List.range_succ, List.map_append]
      simp [nats, ey]
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, et, nats_append, hov1, UScalar.val_or, Nat.or_eq_zero_iff, hov, eg]
      simp only [List.mem_append, nats, List.map_cons, List.map_nil, List.mem_singleton]
      constructor
      · rintro ⟨⟨a, a'⟩, a''⟩
        refine ⟨a, fun z hz => hz.elim (a' z) fun e => ?_⟩
        split at a'' <;> omega
      · rintro ⟨a, a'⟩
        have := a' y'.val (.inr rfl)
        exact ⟨⟨a, fun z hz => a' z (.inl hz)⟩, by rw [if_neg (by omega)]⟩
    · dsimp only
      rw [hx2, f4, hd, Nat.shiftRight_eq_div_pow, pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one,
        show u2.val = d by omega]
  · rintro it it' ⟨ov, v, x, u, c⟩ e ⟨h0, h1, hov, -⟩
    dsimp only at h0 h1 hov
    simp only [key.secret_loop0.body, e, bind_tc_ok]
    rw [hk, List.take_of_length_le (by omega)] at h1 hov
    exact (spec_ok _).2 ⟨_, rfl, h1, hov⟩

theorem of_vectors_spec (W : Words64) (g : key.Group) (G : Group) (hg : IsGroup g G) (hG : G.Formed) (me : Usize) (b : Slice U8) :
    key.Share.of_vectors g me b ⦃ r => Matches IsShare r (Share.ofVectors G me.val (bytes b.val)) ⦄ := by
  obtain ⟨sound, rfl⟩ := hg
  have valid : (Profile.of g.profile).Valid := hG.1
  have hs : g.profile.slots.val ≤ 11 := valid.slots.2.2
  have hk := key_val
  have hq : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q]
  have hp := short_mod
  unfold key.Share.of_vectors
  split
  · refine (spec_ok _).2 ?_
    rw [Share.ofVectors, if_neg fun c => by have : me.val < g.profile.n.val := c.1; scalar_tac]; rfl
  rename_i c1
  have c1 : me.val < g.profile.n.val := by scalar_tac
  step as ⟨n, hn⟩
  split
  · rename_i c2
    refine (spec_ok _).2 ?_
    rw [Share.ofVectors, if_neg fun c => by
      have : (bytes b.val).length = 352 * (23 + 10 * g.profile.slots.val) := c.2.1
      rw [bytes_length] at this; scalar_tac]; rfl
  rename_i c2
  have c2 : b.val.length = 352 * (23 + 10 * g.profile.slots.val) := by scalar_tac
  step with secret_spec W b 23#usize mldsa.ring.Q 0#u32 (by simp) (by rw [hq]; decide) (by rw [hq]; decide) (by simp; omega) as ⟨long, ov, hlong, hov⟩
  have loop : key.Share.of_vectors_loop ⟨0#usize, g.profile.slots⟩ b ov (alloc.vec.Vec.with_capacity (alloc.vec.Vec U32) g.profile.slots)
      ⦃ o v => v.val.map (nats ·.val) = (List.range g.profile.slots.val).map
          (fun i => split 10 2816 (number ((bytes b.val).drop (352 * (23 + 10 * i))))) ∧
        (o.val = 0 ↔ ov.val = 0 ∧ ∀ l ∈ v.val.map (nats ·.val), ∀ x ∈ l, x < 1021) ⦄ := by
    unfold key.Share.of_vectors_loop
    refine index_loop _ (fun i (s : U32 × alloc.vec.Vec (alloc.vec.Vec U32)) => s.2.val.map (nats ·.val) = (List.range i).map
        (fun i => split 10 2816 (number ((bytes b.val).drop (352 * (23 + 10 * i))))) ∧
      (s.1.val = 0 ↔ ov.val = 0 ∧ ∀ l ∈ s.2.val.map (nats ·.val), ∀ x ∈ l, x < 1021)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro i it it' ⟨o, v⟩ hi e ⟨h1, h2⟩
      dsimp only at h1 h2 hi
      simp only [key.Share.of_vectors_loop.body, e, bind_tc_ok]
      have hv : v.val.length = i.val := by simpa using congrArg List.length h1
      step as ⟨i0, e0⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have e3' : i3.val = 352 * (23 + 10 * i.val) := by rw [hk] at e2; omega
      step as ⟨s1, es, ls⟩
      have ls' : s1.val.length = b.val.length - 352 * (23 + 10 * i.val) := by rw [es, List.length_drop, e3']
      step with secret_spec W s1 10#usize seed_engine.fp.MOD o (by simp) (by omega) (by omega) (by show 2816 * 10 ≤ _; omega) as ⟨v1, o1, hv1, ho1⟩
      step as ⟨v2, hv2⟩
      have ev : nats v1.val = split 10 2816 (number ((bytes b.val).drop (352 * (23 + 10 * i.val)))) := by
        rw [hv1, es, bytes_drop, e3']
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [hv2, List.map_append, h1, List.range_succ, List.map_cons, List.map_nil, ev]
      · simp only [ho1, h2, hv2, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, hp]
        exact ⟨fun a => ⟨a.1.1, fun l hl => hl.elim (a.1.2 l) fun e => e ▸ a.2⟩,
          fun a => ⟨⟨a.1, fun l hl => a.2 l (.inl hl)⟩, a.2 _ (.inr rfl)⟩⟩
    · rintro it it' ⟨o, v⟩ e h
      simp only [key.Share.of_vectors_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨o, v, hv, ho⟩
  have hlong : nats long.val = split 23 2816 (number (bytes b.val)) := hlong
  rw [hq] at hov
  simp only [ct.open, bind_tc_ok]
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [Share.ofVectors, if_neg fun a => ?_]
    · rfl
    have : o.val = 0 := ho.2 ⟨hov.2 ⟨trivial, hlong ▸ a.2.2.1⟩, hv ▸ a.2.2.2⟩
    have z : o = 0#u32 := UScalar.eq_of_val_eq (by simpa using this)
    simp [z] at c
  · rename_i c
    have z : o.val = 0 := by simpa using c
    have a := ho.1 z
    have e : Share.ofVectors (Group.of g) me.val (bytes b.val) =
        .ok ⟨Group.of g, me.val, nats long.val, v.val.map (nats ·.val), .Run, tagOf []⟩ := by
      rw [Share.ofVectors, if_pos ⟨c1, by rw [bytes_length]; exact c2, hlong ▸ (hov.1 a.1).2, by have := a.2; rw [hv] at this; exact this⟩,
        hlong, hv]; rfl
    refine (spec_ok _).2 ?_
    rw [e]
    exact ⟨sound, by rw [tagOf_nil]; rfl, (Share.ofVectors_formed hG e).1⟩

end Refine.Yedoma
