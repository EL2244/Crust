import Refine.PingoHelped.Proof.Dealt.Steps.LinkSend
import Refine.PingoHelped.Proof.Dealt.Steps.LinkReady
/-! # Ready -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)

namespace Lk
/-- The tail of a vector is borrowed, and takes the default at each place. -/
theorem wipe_tail {T : Type} (i : zeroize.DefaultIsZeroes T) (d : T) (hd : ∀ x, zeroize.Zeroize.Blanket.zeroize i x = ok d) (v : alloc.vec.Vec T)
    (a : Usize) (h : a.val ≤ v.val.length) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩
      ⦃ r back => Slice.Insts.ZeroizeZeroize.zeroize i r ⦃ z => (back z).val = v.val.take a.val ++ .replicate (v.val.length - a.val) d ⦄ ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice h) ?_
  rintro ⟨r, back⟩ ⟨-, e, eb⟩
  refine (spec_ok _).2 (spec_mono (zero_slice i d hd r) fun z hz => ?_)
  have e : r.length = v.val.length - a.val := e
  have : (⟨back z⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val z.val := eb z
  refine this.trans ?_
  simp only [List.setSlice!, hz, e, List.length_replicate, min_self, List.take_replicate]
  rw [List.drop_of_length_le (by omega), List.append_nil]
theorem nats_tail (v : List U8) (a n : ℕ) (h : v.length = a + n) : nats (v.take a ++ .replicate (v.length - a) 0#u8) = wiped a n (nats v) := by
  rw [wiped_tail _ _ _ (by simpa using h), h]; simp [nats, List.map_take]
theorem are_tail {v w} (hv : AreFp v w) (a n : ℕ) (h : w.length = a + n) :
    AreFp (v.take a ++ .replicate (v.length - a) (show fp.Fp from 0#u128)) (wiped a n w) := by
  rw [wiped_tail _ _ _ h, are_length hv, h, Nat.add_sub_cancel_left]
  refine List.rel_append (are_take hv a) (List.forall₂_of_length_eq_of_get (by simp) fun i _ _ => ?_)
  simp only [List.get_eq_getElem, List.getElem_replicate]
  exact ⟨by simp [p], by simp [fpOf]⟩
/-- A list whose first places have taken f. -/
def Upto {α : Type} (f : α → α → Prop) (k : ℕ) (v l : List α) : Prop := v.length = l.length ∧ ∀ i (h : i < v.length) (h' : i < l.length),
  if i < k then f l[i] v[i] else v[i] = l[i]
theorem Upto.set {α : Type} {f : α → α → Prop} {k v l} (h : Upto f k v l) (hk : k < v.length) {x} (hx : f v[k] x) : Upto f (k + 1) (v.set k x) l := by
  refine ⟨by simpa using h.1, fun i h1 h2 => ?_⟩
  have := h.2 i (by simpa using h1) h2
  by_cases e : k = i
  · subst e
    rw [if_neg (lt_irrefl _)] at this
    rw [if_pos (Nat.lt_succ_self _), List.getElem_set_self, ← this]; exact hx
  · rw [List.getElem_set_ne e]
    split_ifs at this ⊢ <;> first | exact this | omega

theorem wipes (hw : Words64) (ℓ : pingo.engine.Layout) (hb : ℓ.blocks.val < 2 ^ 16) (a b : alloc.vec.Vec (alloc.vec.Vec U8))
    (c : alloc.vec.Vec (alloc.vec.Vec fp.Fp)) (f t : Usize) (hf : f.val < 2 ^ 30) (ht : t.val < 2 ^ 30) (la : a.val.length = 25) (lb : b.val.length = 25)
    (lc : c.val.length = 25) (ha : ∀ v ∈ a.val, f.val + t.val ≤ v.val.length) (hc : ∀ v ∈ c.val, 128 + t.val ≤ v.val.length) :
    dealt.session.Pool.ready_loop1 ⟨0#usize, b.len⟩ ℓ a b c f t ⦃ r => r.1 = ℓ ∧
      Upto (fun v w => w.val = v.val.take (f.val + t.val) ++ .replicate (v.val.length - (f.val + t.val)) 0#u8) 25 r.2.1.val a.val ∧
      Upto (fun v w => w.val = v.val.take (64 * ℓ.blocks.val)) 25 r.2.2.1.val b.val ∧
      Upto (fun v w => w.val = v.val.take (128 + t.val) ++ .replicate (v.val.length - (128 + t.val)) (show fp.Fp from 0#u128)) 25 r.2.2.2.val c.val ⦄ := by
  have big := hw.max
  have kap := KAPPA_val
  unfold dealt.session.Pool.ready_loop1
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec fp.Fp)) =>
      Upto (fun v w => w.val = v.val.take (f.val + t.val) ++ .replicate (v.val.length - (f.val + t.val)) 0#u8) k z.1.val a.val ∧
      Upto (fun v w => w.val = v.val.take (64 * ℓ.blocks.val)) k z.2.1.val b.val ∧
      Upto (fun v w => w.val = v.val.take (128 + t.val) ++ .replicate (v.val.length - (128 + t.val)) (show fp.Fp from 0#u128)) k z.2.2.val c.val)
    _ _ _ _ (by simp) ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩ ?_ ?_
  · rintro i it it' ⟨x, y, z⟩ hi e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have hi : i.val < 25 := by simpa [lb] using hi
    have l1 : x.val.length = 25 := g1.1.trans la
    have l2 : y.val.length = 25 := g2.1.trans lb
    have l3 : z.val.length = 25 := g3.1.trans lc
    have e1 := g1.2 i.val (by omega) (by omega)
    have e3 := g3.2 i.val (by omega) (by omega)
    rw [if_neg (lt_irrefl _)] at e1 e3
    have := ha _ (List.getElem_mem (n := i.val) (by omega))
    have := hc _ (List.getElem_mem (n := i.val) (by omega))
    simp only [dealt.session.Pool.ready_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v3, k0, h3, hk0⟩
    step as ⟨n, hn⟩
    step with wipe_tail U8.Insts.ZeroizeDefaultIsZeroes 0#u8 (fun _ => rfl) v3 n (by rw [h3, e1]; omega) as ⟨s, k1, h1⟩
    step with h1 as ⟨s1, hs1⟩
    step as ⟨v4, k2, h4, hk2⟩
    step as ⟨n1, hn1⟩
    step with wipe_tail fp.Fp.Insts.ZeroizeDefaultIsZeroes (show fp.Fp from 0#u128) (fun _ => rfl) v4 n1 (by rw [h4, e3]; omega) as ⟨s2, k3, h2⟩
    step with h2 as ⟨s3, hs3⟩
    step as ⟨v5, k4, h5, hk4⟩
    step as ⟨n2, hn2⟩
    step as ⟨v6, h6⟩
    subst hk0 hk2 hk4
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> simp only [alloc.vec.Vec.set_val_eq]
    · exact g1.set (by omega) (by rw [hs1, hn, h3])
    · exact g2.set (by omega) (by rw [h6, hn2, h5])
    · exact g3.set (by omega) (by rw [hs3, hn1, kap, h4])
  · rintro it it' ⟨x, y, z⟩ e g
    simp only [dealt.session.Pool.ready_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by simpa [lb] using g⟩
end Lk

theorem readies : Readies := by
  intro _ hw key S O live p s x hk hm ⟨h1, h2, h3⟩
  have c : Ctx key S O live p.layout := ⟨hw, hk, hm, h2⟩
  have big := hw.max
  unfold dealt.session.Pool.ready
  simp only [core.mem.replace, uncurry_apply_pair]
  have ended : Stands S O live key { p with stage := .Ended } .ended := ⟨h1, h2, trivial⟩
  obtain ⟨k, ℓ, st⟩ := p
  cases st <;> cases s <;> first | exact h3.elim | exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩ | skip
  rename_i r kept y tr message own
  obtain rfl : k.val = key := h1
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Signer.pooling, Signer.ready, Option.map_eq_bind]
  rw [run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.step (spec_mono (reader_new_spec x) fun z ⟨_, l⟩ => ?_)
  refine (Lk.read_links_reads c h3 l).bind (fun ⟨links, parts⟩ z1 m s1 _ ⟨hl, lm⟩ l1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind, run_done]
  refine Runs.step (spec_mono (done_spec l1) ?_)
  rintro _ rfl
  split_ifs with e
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩
  subst e
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  have k1 : bytes kept.tr.val = tr := h3.2.1
  have hl1 : owned links.val = m.map (·.1) := hl.1
  refine Runs.step (spec_mono (hashes' hw kept.tr kept.tr (alloc.vec.Vec.new U8).deref (alloc.vec.Vec.new U8).deref 0#usize links.deref (by simp [Short]) (by simp [Short])
    fun v hv => by
      have : bytes v.val ∈ m.map (·.1) := hl1 ▸ List.mem_map_of_mem (by simpa using hv)
      obtain ⟨u, hu, e⟩ := List.mem_map.1 this
      have := (hl.2.2 u hu).2
      rw [e, bytes_length] at this
      exact this.trans (by norm_num)).2.2.2.2.1 ?_)
  rintro ⟨linked, w⟩ ⟨hk1, hk2⟩
  rw [deref_val, hl1, k1] at hk1 hk2
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  rw [run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (Lk.weigh_runs c h3 ⟨k, ℓ, .Ended⟩ rfl rfl hl lm hk2 _ []) ?_
  rintro ⟨r4 | r4, w1, e1, bs⟩ (y1 | ⟨⟨y1, y2, y3⟩, _⟩) - g <;> first | exact g.elim | skip
  swap
  · obtain rfl : r4 = y1 := g
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩
  obtain ⟨rfl, g1, g2, g3, g4⟩ := g
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc,
    Function.comp_def, Option.bind_some, run_pure]
  refine Runs.step (spec_mono (first_twin_spec c) fun f hf => ?_)
  refine Runs.bind (Lk.small_runs c h3 g1 bs g3 g4 f hf ⟨(e1, gf.Big.ZERO)⟩ Lk.zero_l) ?_
  rintro ⟨r', v2⟩ ⟨z, _⟩ - ⟨er, v21, v22⟩
  obtain rfl : r = r' := er.symm
  refine Runs.some ?_
  simp only [uncurry_apply_pair]
  obtain ⟨⟨p1, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩, -⟩ := h3
  have ⟨lb, _, b16, _, _, most⟩ := h2
  replace lb : ℓ.blocks.val = S.blocks := lb
  have tot : 13 * (S.blocks * S.size + S.blocks) + 160 = S.first + S.twins + 160 := by unfold Signer.first Group.twins; ring
  have f30 : S.first < 2 ^ 30 := by unfold Signer.first; omega
  have t20 := Lk.twins_lt c
  dsimp only at q5 q6 q9
  rw [tot] at q6 q9
  step with Lk.twins_spec c as ⟨t, ht⟩
  step as ⟨n, hn⟩
  have lo : r.passed.own.val.length = S.first + S.twins + 160 := by rw [← q6, ← q3, nats_length]
  step with Lk.wipe_tail U8.Insts.ZeroizeDefaultIsZeroes 0#u8 (fun _ => rfl) r.passed.own n (by omega) as ⟨s5, back, h5⟩
  step with h5 as ⟨s6, h6⟩
  have la : r.passed.points.val.length = 25 := by simpa [q8] using congrArg List.length q4
  have lc : r.common.val.length = 25 := by rw [← p4, ← p3]; simp
  have lp : r.pooled.val.length = 25 := p6.length_eq.trans p7
  have pa : ∀ v ∈ r.passed.points.val, v.val.length = S.first + S.twins + 160 := fun v hv => by
    rw [← nats_length]; exact q9 _ (q4 ▸ List.mem_map_of_mem (f := fun v : alloc.vec.Vec U8 => nats v.val) hv)
  have pp (i : ℕ) (hi : i < 25) : y.pooled[i].length = 128 + S.twins + 160 := by
    rw [p8 _ (List.getElem_mem _)]; unfold Group.pooled; omega
  step with Lk.wipes hw ℓ (by omega) r.passed.points r.common r.pooled f t (by omega) (by omega) la lc lp (fun v hv => by rw [pa v hv]; omega)
    (fun v hv => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have := Lk.are_length (p6.get hi (by omega))
      have := pp i (by omega)
      simp only [List.get_eq_getElem] at *; omega) as ⟨l', v1, v2', v3, e0, u1, u2, u3⟩
  subst e0
  refine ⟨rfl, rfl, h2, ⟨p1, ⟨q1, q2, ?_, ?_, q5, ?_, wiped_bits q7, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    p9, p10, p11, p12, p13⟩, k1, hk1, v21 ▸ g2, v22⟩
  · show nats (back s6).val = _
    rw [h6, hn, hf, ht, Lk.nats_tail _ _ 160 lo, q3]
  · refine List.ext_getElem (by simp [u1.1, la, q8]) fun i h1 h2 => ?_
    have hi : i < 25 := by simpa [q8] using h2
    have := u1.2 i (by simpa using h1) (by omega)
    rw [if_pos hi, hf, ht] at this
    simp only [List.getElem_map, this, ← q4]
    exact Lk.nats_tail _ _ 160 (pa _ (List.getElem_mem _))
  · simpa [tot] using q6
  · simpa using q8
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    simpa [tot] using q9 u hu
  · refine List.ext_getElem (by simp [u2.1, lc, p4]) fun i h1 h2 => ?_
    have hi : i < 25 := by simpa [p4] using h2
    have := u2.2 i (by simpa using h1) (by omega)
    rw [if_pos hi, lb] at this
    simp only [owned, List.getElem_map, this, ← p3, bytes_take]
  · simpa using p4
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    rw [List.length_take, p5 u hu]; unfold Group.rootedLength; omega
  · refine List.forall₂_of_length_eq_of_get (by simp [u3.1, lp, p7]) fun i h1 h2 => ?_
    have hi : i < 25 := by simpa [p7] using h2
    have := u3.2 i h1 (by omega)
    rw [if_pos hi, ht] at this
    simp only [List.get_eq_getElem, List.getElem_map, this]
    exact Lk.are_tail (p6.get (by omega) (by omega)) _ 160 (pp i hi)
  · simpa using p7
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    simpa using p8 u hu

end Refine.PingoHelped.Dealt
