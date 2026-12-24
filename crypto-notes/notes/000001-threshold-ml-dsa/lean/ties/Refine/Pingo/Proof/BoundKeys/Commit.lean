import Refine.Pingo.Proof.BoundKeys.Carry
/-! # Round 3 -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace BoundKeys
open Kg
open Rs
variable [Keys] {ρ : Row} {k : keygen.KeyGen} {s : Run ρ}
abbrev Octets := zeroize.Zeroizing (alloc.vec.Vec U8)
theorem carried_loop (hw : Words64) (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (ht : bytes k.salt.val = s.k.salt) (v : Longs) (lv : v.val.val.length = 2816)
    (hv : ∀ c < 2816, (v.val.val[c]!).val = 0) (z : Octets) (hz : z.val.val = []) :
    keygen.bound.carried_loop ⟨0#usize, k.held.len⟩ k.s k.i k.held k.dealers k.seeds k.sid k.salt v (.new _) z ⦃ r => ∃ y, r = .Ok y ∧
      y.val.val.length = 2816 ∧ ∀ c < 2816, (y.val.val[c]!).val = carriedTo s.k s.k.held.length c ⦄ := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lens
  obtain ⟨m1, -, -, d, -, ed, hd⟩ := h.setup.1.row
  obtain ⟨n0, n1⟩ := held_count s.k hd.2
  have big := hw.max
  let I (n : ℕ) (v : Longs) (H : alloc.vec.Vec U64) (z : Octets) := (∀ x ∈ H.val, x.val ∈ s.k.held) ∧ bytes z.val.val = (nats H.val).flatMap s.k.seed ∧
    v.val.val.length = 2816 ∧ ∀ c < 2816, (v.val.val[c]!).val + ((nats H.val).map fun w => pc s.k w (c / 256) (c % 256)).sum = carriedTo s.k n c
  have flush (n) (hn : n ≤ s.k.held.length) (v H z) (q : I n v H z) (lH : H.val.length ≤ 16) :
      ramp.carry.Ramp.carry k.s.ramp k.sid k.salt H.deref z.val.deref v.val.slice ⦃ r y => r = .Ok () ∧ I n ⟨⟨y⟩⟩ (.new _) ⟨.new _⟩ ⦄ := by
    obtain ⟨q1, q2, q3, q4⟩ := q
    refine spec_mono (carry_spec s.k hd (ed ▸ h.setup.1.ramp) hw k.sid k.salt hs ht H.deref z.val.deref (by rwa [deref_val]) (by rwa [deref_val, deref_val]) h.seeds.2
      (by rwa [deref_val]) v.val.slice (fun c => (v.val.val[c]!).val) ⟨q3, fun c _ => (add_zero _).symm⟩ fun c hc => ?_) fun ⟨_, y⟩ ⟨e, y1, y2⟩ =>
      ⟨e, by simp, by simp [nats], y1, fun c hc => by rw [← q4 c hc, ← deref_val H, ← y2 c hc]; exact add_zero _⟩
    have a1 := abs_le.1 (carried_le s.k hd.2 n c)
    have a2 := abs_le.1 (sum_le s.k hd.2 (nats H.val) (c / 256) (c % 256))
    have a3 := q4 c hc
    have : (nats H.val).length ≤ 16 := by simpa [nats] using lH
    rw [abs_le]; constructor <;> omega
  unfold keygen.bound.carried_loop
  refine index_loop _ (fun n (x : Longs × alloc.vec.Vec U64 × Octets) => I n x.1 x.2.1 x.2.2 ∧ x.2.1.val.length < 16 ∧ (n = s.k.held.length → x.2.1.val = []))
    _ _ _ _ (by simp) ⟨⟨by simp, by simp [hz, nats], lv, fun c hc => by simp [hv c hc, carriedTo, nats, -List.getElem!_eq_getElem?_getD]⟩, by simp, fun _ => rfl⟩ ?_ ?_
  · rintro m it it' ⟨v, H, z⟩ hm e ⟨q, lH, -⟩
    dsimp only at q lH
    have hm : m.val < s.k.held.length := by simpa [l1] using hm
    simp only [keygen.bound.carried_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, alloc.vec.Vec.clear]
    refine spec_bind (Sto.vget k.dealers m (by omega)) fun dl edl => ?_
    have dv : dl.val = dealer ρ s.k.held[m.val]! := by
      rw [edl, getElem!_pos k.dealers.val m.val (by omega), Kg.nats_get h.held.2 _ (by omega), getElem!_pos _ m.val (by simpa using hm), getElem!_pos s.k.held m.val hm,
        List.getElem_map]
    refine spec_bind (Pₘ := fun y => I (m.val + 1) v y.1 y.2 ∧ y.1.val.length ≤ 16) ?_ ?_
    · obtain ⟨q1, q2, q3, q4⟩ := q
      split
      · rename_i cd
        refine spec_bind (Sto.vget k.held m (by omega)) fun w ew => ?_
        have wv : w.val = s.k.held[m.val]! := by rw [ew, getElem!_pos k.held.val m.val (by omega), Kg.nats_get h.held.1 _ (by omega)]
        step as ⟨H', eH⟩
        step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c', ec⟩
        simp only [alloc.vec.Vec.index]
        refine spec_bind (Rp.seed_slice s.k.held s.k.seed h.seeds.2 k.seeds.val.slice h.seeds.1 m a c' hm (by omega) (by omega)) fun t et => ?_
        have lt : t.val.length = 32 := by rw [← bytes_length, et]; exact h.seeds.2 _ (List.getElem_mem _)
        have lz : z.val.val.length = 32 * H.val.length := by
          rw [← bytes_length, q2, flat_length _ _ fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.seeds.2 _ (q1 y hy)]; simp [nats]
        refine spec_bind (extend_spec _ _ (by show z.val.val.length + t.val.length ≤ _; omega)) fun z' ez => (spec_ok _).2 ⟨⟨fun x hx => ?_, ?_, q3, fun c hc => ?_⟩, by simp [eH]; omega⟩
        · rw [eH] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact q1 x hx
          · rw [List.mem_singleton.1 hx, wv]; exact Sto.bang_mem hm
        · show bytes z'.val = _
          rw [ez, bytes_append, q2, et, eH, ← getElem!_pos s.k.held m.val hm, ← wv]; simp [nats]
        · rw [carriedTo, Finset.sum_range_succ, if_pos (by rw [← dv, ← h.i, cd]), ← carriedTo, ← q4 c hc, eH, ← wv, add_assoc]; simp [nats]
      · rename_i c
        refine (spec_ok _).2 ⟨⟨q1, q2, q3, fun t ht => ?_⟩, lH.le⟩
        rw [q4 t ht, carriedTo, carriedTo, Finset.sum_range_succ, if_neg fun x => c (by have := h.i; scalar_tac), add_zero]
    rintro ⟨H', z'⟩ ⟨q', lH'⟩
    simp only [uncurry_apply_pair]
    split
    · refine spec_bind (flush _ hm v H' z' q' lH') ?_
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy, by simp, fun _ => rfl⟩
    · rename_i c
      step as ⟨n, en⟩
      split
      · refine spec_bind (flush _ hm v H' z' q' lH') ?_
        rintro ⟨_, y⟩ ⟨rfl, hy⟩
        simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hy, by simp, fun _ => rfl⟩
      · rename_i c2
        refine (spec_ok _).2 ⟨_, rfl, q', lt_of_le_of_ne lH' fun x => c ?_, fun x => absurd ?_ c2⟩
        · rw [UScalar.eq_equiv]; simpa [keygen.BLOCK] using x
        · rw [UScalar.eq_equiv, en]; simpa [l1] using x
  · rintro it it' ⟨v, H, z⟩ e ⟨⟨-, -, q3, q4⟩, -, q⟩
    simp only [keygen.bound.carried_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, _, rfl, q3, fun c hc => ?_⟩
    have := q4 c hc
    dsimp only at this q
    rw [q (by simp [l1])] at this
    simpa [nats, l1, -List.getElem!_eq_getElem?_getD] using this
set_option maxRecDepth 20000 in
theorem commit_runs (hw : Words64) (h : Kg.Stands ρ k s) (h2 : s.round = 2) (gates) (x : Slice U8) :
    Runs (keygen.bound.KeyGen.commit ⟨k, gates⟩ x) (commit s (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧
      ∃ a b z d w, r.2 = ⟨{ k with salt := a, rho := b, part := z, sd := d, own := w }, gates⟩ ∧ y.1.1 = { s with
        rho := bytes b.val, k := { s.k with salt := bytes a.val }, part := bytes z.val.val, sd := bytes d.val.val, own := bytes w.val }) r.1 y := by
  have := h.toFixed.n; have := hw.max
  obtain ⟨l1, l2, l3⟩ := h.listed h2.ge
  rw [if_neg (by omega)] at l2
  have ho := h.tossed
  rw [if_pos h2.le] at ho
  unfold keygen.bound.KeyGen.commit keygen.KeyGen.toss commit
  simp only [bind_assoc]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step (spec_mono h.toFixed.others fun others ⟨o1, o2, o3, o4⟩ => ?_)
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hr n _ (by omega)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step as ⟨n2, hn2⟩
  rw [run_bind]
  refine (take_at h1 n2 _ (by simp at hn2; omega)).bind (fun b r2 b' s2 _ hb h2' _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lb⟩ := hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step with done_spec h2' as ⟨d, hd⟩
  rw [hd, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with opened_spec h.toFixed ⟨l1, l2⟩ a (by simpa using la) as ⟨c1, e1⟩
  by_cases q1 : c1 = true
  swap
  · rw [if_neg q1, if_neg fun c => q1 (e1.2 c.1)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos q1]
  simp only [bind_assoc]
  refine Runs.step (spec_mono (agreed_spec h.toFixed l3 h.sent others.deref (by rwa [deref_val]) o3 (by rwa [deref_val]) b (by simpa using lb)) fun c2 e2 => ?_)
  by_cases q2 : c2 = true
  swap
  · rw [if_neg q2, if_neg fun c => q2 (e2.2 c.2)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos q2, if_pos (And.intro (e1.1 q1) (e2.1 q2))]
  simp only [bind_assoc, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (hash_spec "pingo/key-toss" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with finish_spec hy as ⟨t0, g0⟩
  refine Runs.step (spec_mono (Mldsa.squeeze_spec t0 k.rho.to_slice g0) ?_)
  rintro ⟨t1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair, bind_assoc]
  refine Runs.step (spec_mono (Mldsa.squeeze_spec t1 k.salt.to_slice g1) ?_)
  rintro ⟨t2, v⟩ ⟨v1, v2, -⟩
  simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok]
  have er : (hashed "pingo/key-toss" (s.k.sid ++ bytes a.val) 96).take 32 = bytes (k.rho.from_slice u).val := by
    rw [back_val _ _ (by simpa using u1), u2]; simp [hashed, l3, read_split _ 32 64]
  have es : (hashed "pingo/key-toss" (s.k.sid ++ bytes a.val) 96).drop 32 = bytes (k.salt.from_slice v).val := by
    rw [back_val _ _ (by simpa using v1), v2]; simp [hashed, l3, read_split _ 32 64]
  rw [er, es]
  generalize k.rho.from_slice u = rho, k.salt.from_slice v = salt
  simp only [branch_ok, bind_tc_ok]
  let s' : Run ρ := { s with rho := bytes rho.val, k := { s.k with salt := bytes salt.val } }
  have f : Fixed { k with salt := salt, rho := rho } s' := ⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩
  obtain ⟨m1, -, -, d, -, ed, hd⟩ := h.setup.1.row
  simp only [keygen.bound.carried, Kg.size_eq, bind_tc_ok, bind_assoc, zeroize.Zeroizing.new]
  refine Runs.step ?_; step with alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 2816#usize rfl as ⟨v0, ev, lv⟩
  refine Runs.step ?_; step with Usize.mul_spec (x := 32#usize) (y := keygen.BLOCK) (by simp [keygen.BLOCK]; omega) as ⟨i1, _⟩
  refine Runs.step (spec_mono (carried_loop hw f l3 rfl ⟨v0⟩ lv (fun c hc => by
    simp only [ev]; rw [getElem!_pos _ c (by rw [List.length_replicate]; exact hc), List.getElem_replicate]; rfl) ⟨.with_capacity _ i1⟩ rfl) ?_)
  rintro _ ⟨c, rfl, c0, c3⟩
  have c1 : ints c.val.val = Run.coeffs (∑ V with dealer ρ (word V.1ᶜ) = s'.k.i, (s'.k.piece V).getD 0) := coeffs_eq _ c0 _ fun t ht => by
    rw [c3 t ht, carried_eq _ hd.2]; simp only [Keyed.draw]
  have c2 : ∀ y ∈ c.val.val, |y.val| < 2 ^ 45 := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
    have := carried_le s'.k hd.2 s'.k.held.length t
    have := (held_count s'.k hd.2).2
    rw [← c3 t (by omega), getElem!_pos c.val.val t ht] at *; omega
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, keygen.bound.bind, bind_assoc, lift, ct.open, ct.open_slice,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Array.to_slice_mut, Nm.full_index]
  rw [run_bind]
  refine Runs.bind (contribute_runs hw f l3 rfl rfl ho c.val.deref _ (by rw [deref_val]; exact c1) (by rw [deref_val]; exact c2) _) ?_
  rintro _ _ - ⟨ms, z, rfl, rfl, hz, lz⟩
  refine Runs.some ?_
  have := h.i; have := s.k.i.2
  step with Sto.one_shl k.i (by omega) as ⟨g, eg⟩
  refine spec_bind (key_root_spec s'.k k.sid g _ _ l3 (by rw [deref_val]; exact h.held.1) (by rw [deref_val]; exact h.seeds.1) h.seeds.2
    (by rw [eg, h.i]; exact Nat.testBit_two_pow_self)) fun root hr => ?_
  refine spec_bind (hash_spec "pingo/key-state" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  refine spec_bind (secret_spec hy 64#usize) fun st hst => ?_
  generalize ho : partOf s' (∑ V with dealer ρ (word V.1ᶜ) = s'.k.i, (s'.k.piece V).getD 0) ms = op at hz
  have hst : bytes st.val.val = hashed "pingo/key-state" (s'.k.root (2 ^ s'.k.i.val) ++ op) 64 := by rw [hst, ← hz, ← show k.i.val = s'.k.i.val from h.i, ← eg, ← hr]; simp
  refine spec_bind (draw_on_spec 64#usize _ 3#u8 st.val) fun sd hs => ?_
  have hs : bytes sd.val.val = s'.drawOn 3 (hashed "pingo/key-state" (s'.k.root (2 ^ s'.k.i.val) ++ op) 64) 64 := by rw [hs, hst, h.lasting.2]; rfl
  refine spec_bind (sealing_spec k.sid k.i sd.val.to_slice) fun p hp => ?_
  rw [l3, to_slice_val, h.i] at hp
  refine spec_bind (Mldsa.squeeze_spec p k.own.to_slice hp) ?_
  rintro ⟨p1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair]
  step with Kg.cover_spec p1 _ _ g1 z.val.slice as ⟨pw, hw'⟩
  obtain ⟨_, w⟩ := pw
  simp only [uncurry_apply_pair] at hw' ⊢
  have eu : bytes (k.own.from_slice u).val = read (s'.sealing s'.k.i (bytes sd.val.val)) 0 64 := by
    rw [back_val _ _ (by simpa using u1), u2, show k.own.to_slice.val.length = 64 by simp]; rfl
  have ew : bytes w.val = xor op (read (s'.sealing s'.k.i (bytes sd.val.val)) 64 7936) := by
    rw [hw', show z.val.slice.val = z.val.val from rfl, hz, lz, show k.own.to_slice.val.length = 64 by simp]; rfl
  have lw : w.val.length ≤ 7936 := by
    rw [← bytes_length, ew, Pingo.xor, List.length_zipWith, Mldsa.read, List.length_ofFn]; exact min_le_right ..
  step as ⟨out, eout⟩
  refine spec_bind (extend_spec _ _ (by simp [eout]; omega)) fun o eo => (spec_ok _).2 ?_
  rw [hs] at eu ew
  subst ho
  exact ⟨by rw [eo, bytes_append, eout, to_slice_val, eu, deref_val]; exact congrArg _ ew, salt, rho, _, sd, _, rfl, by rw [eu, hs]; exact ew ▸ rfl⟩

end BoundKeys
end Refine.Pingo
