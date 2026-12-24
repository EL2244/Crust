import Refine.Pingo.Proof.Steps.Toss
import Refine.PingoHelped.Proof.Steps.Toss.Kappa
import Refine.PingoHelped.Proof.Steps.Toss.Ahead
/-! # Toss and Ready -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
open ControlFlow
open Refine.Pingo.Signer (sizes kappaWidths)
variable {Γ : Family} [glaze_helped.Ext] [Loose] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem read_value_reads {r : wire.Reader} {s : Bytes} (h : Left r s) :
    Reading (fun v a => Is v (∑ k : Fin (Γ.row.f + 1), a[k.val]! * Γ.places.x K.j ^ k.val)) (glaze_helped.session.read_value key r) r
      (many (Γ.row.f + 1) element') s := by
  have f := c.facts
  have pj : key.place.val = K.j := c.isKey.set.2.2.2
  have := K.j.2
  have := c.row.1.f
  unfold glaze_helped.session.read_value glaze_helped.session.read_value_loop
  simp only [lift, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have ec : (UScalar.cast .U64 key.place).val = K.j := by rw [UScalar.cast_val_eq, pj]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  refine Runs.step ?_
  step as ⟨i, hi⟩
  refine Runs.step ?_
  step as ⟨x, hx⟩
  have ex : fe x = Γ.places.x K.j := by rw [hx.2, hi, ec, c.isKey.group.row.2.2 K.j]
  refine Runs.step ?_
  step as ⟨n, hn⟩
  refine map_reads (List.range (Γ.row.f + 1)) _ _ (fun (y : field.Fe × field.Fe) a => Is y.1 (fe x ^ a.length) ∧
    Is y.2 (∑ k ∈ Finset.range a.length, a[k]! * fe x ^ k)) (fun v a => Is v (∑ k : Fin (Γ.row.f + 1), a[k.val]! * Γ.places.x K.j ^ k.val))
    n (by simp; omega) h (field.Fe.ONE, field.Fe.ZERO) ⟨by simpa using one_is, by simpa using zero_is⟩ ?_ ?_
  · rintro k it it' r' s' ⟨pw, v⟩ acc hk e hl hb hl' ⟨h1, h2⟩
    simp only [glaze_helped.session.read_value_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (element' s').run)]
    refine (field_reads hl').map (fun u r2 w s2 b1 b2 b3 _ => ?_) fun e r2 b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨a, ha⟩
      step with add_spec v a h2.1 ha.1 as ⟨v1, hv⟩
      step as ⟨p1, hp⟩
      refine ⟨_, _, rfl, b1.trans hb, b3, ?_, ?_⟩
      · rw [h1.2, ← pow_succ] at hp; simpa using hp
      · rw [h2.2, ha.2, b2.2, h1.2] at hv
        convert hv using 1
        rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
        congr 1
        · exact Finset.sum_congr rfl fun j hj => by
            rw [Finset.mem_range] at hj
            rw [getElem!_pos (acc ++ [w]) j (by simp; omega), List.getElem_append_left hj, getElem!_pos acc j hj]
        · rw [getElem!_pos (acc ++ [w]) _ (by simp), List.getElem_concat_length rfl]
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans hb⟩
  · rintro it it' r' ⟨pw, v⟩ acc e hk ⟨h1, h2⟩
    simp only [glaze_helped.session.read_value_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.length_range] at hk
    refine ⟨_, rfl, ?_⟩
    rwa [hk, ex, Finset.sum_range] at h2

variable {p s} (h : Stands K O live key p s)
include h

theorem toss_step (x : Slice U8) : Runs (glaze_helped.session.Pool.toss p x) (Signer.pooling K.toss (bytes x.val) s) (Gave (Stands K O live key)) := by
  obtain ⟨hk, hl, hs⟩ := id h
  unfold glaze_helped.session.Pool.toss
  simp only [core.mem.replace]
  cases e : p.stage <;> rw [e] at hs <;> cases s <;> first | exact hs.elim | skip
  case Rooted.rooted pool own y own' =>
    obtain ⟨hr, rfl, ho, hj⟩ := hs
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, hk]
    refine Runs.step (spec_mono (reader_new_spec x) fun r ⟨_, h0⟩ => ?_)
    rw [Signer.pooling, Signer.toss, run_bind, map_bind']
    have rd := read_all_reads c h0 hl (alloc.vec.Vec.deref own) (by simpa using ho)
    rw [show bytes (alloc.vec.Vec.deref own).val = bytes own.val by simp] at rd
    refine rd.bind (fun u r2 m s2 _ b2 b3 _ => ?_) fun e r2 _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨rfl, hk, hl, trivial⟩
    obtain ⟨msgs, roots⟩ := u
    obtain ⟨m1, m2, m3, m4, m5⟩ := b2
    dsimp only at m1 m2 m4 m5
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [run_bind, run_done]
    refine Runs.step (spec_mono (done_spec b3) ?_)
    rintro _ rfl
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨rfl, hk, hl, trivial⟩
    simp only [branch_ok, bind_tc_ok]
    refine Runs.some (y := (Except.ok _, _)) ?_
    have r0 := hr []
    step with list_spec pool.pid (alloc.vec.Vec.deref msgs) (by simpa using m4) as ⟨lst, hlst⟩
    have el : bytes lst.val = digest cshake "pingo/list" (y.pid :: m.map (·.1)) := by rw [hlst, r0.1, ← m1]; simp [owned]
    have ql (q : Place Γ) : q.val < m.length := by rw [m3]; exact q.2
    have g (q : Place Γ) : (m.map (·.2))[q.val]! = (m[q.val]'(ql q)).2 := by
      rw [getElem!_pos _ _ (by simpa [m3] using q.2), List.getElem_map]
    have rel (q : Place Γ) (u) (hu : roots.val[q.val]? = some u) := m5 q u _ hu (List.getElem?_eq_getElem (ql q))
    have jl : K.j.val < roots.val.length := by rw [show roots.val.length = _ from m2]; exact K.j.2
    obtain ⟨s3, s4, hw⟩ := (rel K.j _ (List.getElem?_eq_getElem jl)).2 rfl
    have kj := hj _ _ _ hw
    step with toss_loop0_spec c pool.pid (m.map (·.2)) roots m2 (fun q u hu => g q ▸ (rel q u hu).1) pool.kappa
      ⟨r0.2.2.2.2.2.2.2.2.1, r0.2.2.2.2.2.2.2.2.2.1, fun n a hn w hw u hu => by
        have e : K.seat n a = K.j := by rcases hn with h | h | h <;> first | omega | exact h
        have l : n < min K.blocks K.turns := r0.2.2.2.2.2.2.2.2.1 ▸ (List.getElem?_eq_some_iff.1 hw).1
        rw [e, g, r0.1]
        exact kj n l a e w hw u hu⟩ as ⟨v, hv⟩
    obtain ⟨v1, v2, v3⟩ := hv
    have tp : glaze_helped.session.toss_point key lst ⦃ f => Is f (Γ.places.point (fun U => drawF (K.ofSet "pingo/toss" (bytes lst.val) U) 0) K.j) ⦄ := by
      unfold glaze_helped.session.toss_point
      simp only [lift, bind_tc_ok]
      have := (masked c.laws c.words _ _ _ _ _ _ _ c.isKey.group.row.2.2 c.isKey.seeds glaze_helped.session.TOSS "pingo/toss" lst.to_slice (Std.Array.empty U8).to_slice
        0#usize (by unfold glaze_helped.session.TOSS; exact named' _ (by simp)) (by simp) (by simp [List.eq_nil_of_length_eq_zero (show (Std.Array.empty U8).val.length = 0 by simp)])
        (by simp) (by simp)).2.2
      simpa [element, place, Signer.ofSet] using this
    step with tp as ⟨f, hf⟩
    simp only [ct.open, bind_tc_ok]
    step with toss_loop1_spec _ roots (m2.trans c.row.1.T.symm) as ⟨kept, hkept⟩
    step with encode_spec f hf.1 as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    step as ⟨o, ho'⟩
    rw [el] at hf
    refine ⟨by show bytes _ = _; rw [← hf.2, ← ha, ← to_slice_val a, ho'], hk, hl, fun tr => ?_, el, hf, by simpa using m3, ?_, fun q => ⟨?_, ?_⟩⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -, a11⟩ := hr tr
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, v1, v2, a11⟩
    · rw [hkept, List.map_map, List.map_map]
      refine List.ext_getElem (by simp [m3]; exact m2) fun i h1 h2 => ?_
      have il : i < Γ.row.T := by simpa [m3] using h2
      simpa using (rel ⟨i, il⟩ _ (List.getElem?_eq_getElem (by simpa using h1))).1.2.1
    · rintro n hn a rfl w hw u hu
      exact r0.1 ▸ v3 n a (.inl hn) w hw u hu
    · rw [g]
      exact (rel q _ (List.getElem?_eq_getElem (by rw [show roots.val.length = _ from m2]; exact q.2))).1.2.2.2.1
  all_goals exact Runs.ok ⟨rfl, hk, hl, trivial⟩

theorem ready_step (x : Slice U8) : Runs (glaze_helped.session.Pool.ready p x) (Signer.pooling K.ready (bytes x.val) s)
    fun r y => Res (fun _ b => b = []) r.1 y.1 ∧ Stands K O live key r.2 y.2 := by
  obtain ⟨hk, hl, hs⟩ := id h
  unfold glaze_helped.session.Pool.ready
  simp only [core.mem.replace]
  cases e : p.stage <;> rw [e] at hs <;> cases s <;> first | exact hs.elim | skip
  case Tossed.tossed pool lst pt roots y lst' y' m =>
    obtain ⟨hr, rfl, hp, hm⟩ := hs
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, hk]
    refine Runs.step (spec_mono (reader_new_spec x) fun r ⟨_, h0⟩ => ?_)
    rw [Signer.pooling, Signer.ready, run_bind, run_get]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, map_bind']
    refine (read_value_reads c h0).bind (fun u r2 a s2 _ b2 b3 b4 => ?_) fun e r2 _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨rfl, hk, hl, trivial⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [run_bind, run_done]
    refine Runs.step (spec_mono (done_spec b3) ?_)
    rintro _ rfl
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨rfl, hk, hl, trivial⟩
    rename_i e2
    subst e2
    have xl := map_len _ _ 32 (fun _ => element_len) _ _ _ b4
    simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_need]
    have ne : core.cmp.PartialEq.ne.trait_default field.Fe.Insts.CoreCmpPartialEqFe u pt ⦃ b => (b = true ↔ fe u ≠ fe pt) ⦄ := by
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
      step with eq_spec u pt b2.1 hp.1 as ⟨b, hb⟩
      rw [Ne, ← hb]; simp
    refine Runs.step (spec_mono ne fun b hb => ?_)
    rw [b2.2, hp.2] at hb
    have r0 := hr []
    split
    · rw [if_neg (show ¬ Seeds.Passes _ _ _ _ from hb.1 ‹_›)]
      exact Runs.ok ⟨rfl, hk, hl, trivial⟩
    · rw [if_pos (show Seeds.Passes _ _ _ _ from not_not.1 fun a => ‹¬ _› (hb.2 a))]
      refine Runs.some (y := (Except.ok _, _)) ?_
      have f := c.facts
      have := c.most
      have cl : pool.coins.masked.length = K.blocks * K.size := by rw [← r0.2.2.2.1, ← r0.2.2.1]; simp
      step with turn_name_spec c.laws c.words lst pool.coins x (by omega) (by simp at xl; show x.val.length < _; omega) as ⟨tr, ht⟩
      exact ⟨rfl, hk, hl, hr _, by rw [ht, r0.2.1, r0.2.2.1], hm⟩
  all_goals exact Runs.ok ⟨rfl, hk, hl, trivial⟩

theorem ahead_step (b) (he : Loose.leaf = Signer.sizes.take 258 := by rfl) : glaze_helped.session.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s).1 ∧ Stands K O live key p' (ahead b.val s).2 ⦄ :=
  ahead_step' c h b he
theorem close_step (b) : glaze_helped.session.Pool.close p b ⦃ p' => Stands K O live key p' (close b.val s) ⦄ := close_step' c h b

end Refine.PingoHelped
