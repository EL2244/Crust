import Refine.Pingo.Proof.BoundKeys.Load
import Refine.Pingo.Proof.BoundKeys.Commit
import Refine.Pingo.Proof.BoundKeys.Veiled
/-! # Key generation in the bound forms -/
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
variable {ρ : Row} {k : keygen.KeyGen} {s : Run ρ}
/-- The run is that of the plain form, and the gates are summed in round 4. -/
def Stands (ρ : Row) (k : keygen.bound.KeyGen) (s : Run ρ) : Prop := Kg.Stands ρ k.run s ∧
  bytes k.gates.val.val = if s.round = 4 then xorAll (s.others.map fun j => gate s j s.k.i j) else .replicate 32 0
section
variable [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64)
include hC hw
set_option maxRecDepth 40000 in
theorem certify_runs (h : Fixed k s) (ll : bytes k.listed.val = s.listed ∧ s.listed.length = 8000 * ρ.N ∧ bytes k.sid.val = s.k.sid)
    (ht : bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho) (gates) (hg : bytes gates.val.val = xorAll (s.others.map fun j => gate s j s.k.i j)) (x : Slice U8) :
    Runs (keygen.bound.KeyGen.certify ⟨k, gates⟩ x) (certify C s (bytes x.val)).run (Res fun
      | .Certify record stored sig, y => (bytes record.val, bytes stored.val.val, bytes sig.val) = y.1
      | _, _ => False) := by
  have := h.n; have := hw.max
  have sp {β : Type} (a : β) (m : Bytes) : (StateT.pure a m : ExceptT Abort Option _).run = some (.ok (a, m)) := rfl
  unfold keygen.bound.KeyGen.certify certify
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hr n _ (by omega)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, -⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind]
  refine (take_at h1 32#usize 32 (by simp)).bind (fun b r2 b' s2 _ hb h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lb⟩ := hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with done_spec h2 as ⟨d, hd⟩
  rw [hd, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with same_spec gates.val.to_slice b (by simpa using lb.symm) as ⟨e, he⟩
  rw [to_slice_val, hg, eq_comm (b := bytes b.val)] at he
  by_cases c : e = true
  swap
  · rw [if_neg c, if_neg (mt he.2 c)]; exact Runs.ok rfl
  rw [if_pos c, if_pos (he.1 c)]
  dsimp only
  rw [run_bind, Pingo.run_within, Run.certify, run_bind, Option.bind_eq_bind, Option.bind_eq_bind, Option.map_bind, Option.bind_assoc]
  refine Runs.bind (summed_runs hw h ll ht a) ?_
  rintro r (e | ⟨ys, m⟩) - q
  · cases (show r = _ from q); simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  dsimp only [Function.comp] at q ⊢
  rw [run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split_ifs at q ⊢ with m0
  swap
  · rw [q]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨o, rfl, ho⟩ := q
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨m1, -, -, d, -, ed, hd⟩ := h.setup.1.row
  refine Runs.step (spec_mono (key_check_spec hw hd k s.k ed.symm (ed ▸ m1) (ed ▸ h.setup.1.ramp) ll.2.2 ht.1 h.i h.held.1 h.held.2 h.seeds.1 h.seeds.2) fun c hc => ?_)
  rw [run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  generalize es : C.sign _ _ _ _ = sg'
  split_ifs at hc with g
  swap
  · rw [hc]; simp only [branch_err, bind_tc_ok, residual_err]
    cases sg'
    · exact Runs.ok rfl
    · simp only [Option.elim, run_pure, Option.map_some, if_pos m0, Option.bind_some, run_bind, run_need, if_neg g, Option.bind_eq_bind]; exact Runs.ok rfl
  obtain ⟨c, rfl, -⟩ := hc
  simp only [branch_ok, bind_tc_ok, keygen.KeyGen.signed, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, bind_assoc]
  refine Runs.step ?_; step with kid_spec o.deref as ⟨kid, ek⟩
  rw [deref_val, ho] at ek
  refine Runs.step (spec_mono (hash_spec "pingo/enrol-identity" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with secret_spec hy 32#usize as ⟨id, hi⟩
  refine Runs.step ?_; step with certifies_spec kid k.i as ⟨v, hv⟩
  refine Runs.step ?_; step with h.draw_on 32#usize 4#u8 kid as ⟨z, hz⟩
  refine Runs.step (spec_mono (hC.sign id.val keygen.CONTEXT v.deref z.val) fun sg hs => ?_)
  rw [hi, deref_val, hv, hz, ek, h.i, show bytes keygen.CONTEXT.val = context by unfold keygen.CONTEXT; decide +kernel,
    show (List.map (bytes ·.val) (Array.make 1#usize [k.lasting.val.to_slice]).to_slice.val).flatten = s.lasting by simp [h.lasting.1]] at hs
  obtain rfl : sg' = sg.map (bytes ·.val) := es.symm.trans hs.symm
  rcases sg with _ | sg
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.elim, run_pure, Option.map_some, if_pos m0, Option.bind_some, run_bind, run_need, if_pos g,
    Option.bind_eq_bind, record_eq, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
  simp only [sp, Option.map_some, if_pos m0, Option.bind_some]
  have q3 : o.val.length = 8224 := by
    rw [← bytes_length, ho, Record.bytes]
    simp only [List.length_append, putBits_length, List.sum_replicate, smul_eq_mul, recordOf, didOf, hashed_length, ← ll.2.2, ← ht.1, ← ht.2, bytes_length]
    simp
  obtain ⟨-, -, l3, l4⟩ := h.lens
  refine Runs.some ?_
  step as ⟨a, _⟩
  step as ⟨b, _⟩
  step as ⟨c, _⟩
  simp only [Mem.space_eq, branch_ok, bind_tc_ok, uncurry_apply_pair]
  step with Kg.number_spec k.i as ⟨w, ew⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h1, q3]; omega)) fun o2 h2 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h2, h1, q3, l3]; omega)) fun o3 h3 => ?_
  step with tag_spec kid k.i k.seeds.val.deref as ⟨tg, et⟩
  refine spec_bind (extend_spec _ _ (by simp [h3, h2, h1, q3, l3]; omega)) fun o4 h4 => (spec_ok _).2 ?_
  refine Prod.ext ho (Prod.ext ?_ rfl)
  rw [deref_val, h.seeds.1, h.i, ek] at et
  show bytes o4.val = two s.k.i ++ (recordOf s ys).bytes ++ s.k.held.flatMap s.k.seed ++ tagOf _ _ _
  erw [← et]
  rw [← ho, ← h.seeds.1, ← h.i, ← ew]
  simp [h4, h3, h2, h1]
theorem start_runs (seed served : Digest) (i : Usize) (desc : Slice U8) (bd) (fresh : Digest) : Runs (keygen.bound.KeyGen.start seed served i desc bd fresh)
    (begin C (bytes seed.val) (bytes served.val) i.val (bytes desc.val) (bytes bd.val) (bytes fresh.val) []).run (Res fun r y => Stands y.1.1 r.1 y.1.2.1 ∧ bytes r.2.val = y.1.2.2) := by
  unfold keygen.bound.KeyGen.start begin
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new]
  refine Runs.step (spec_mono (hash_spec "pingo/key-build" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with secret_spec hy 64#usize as ⟨z, hz⟩
  have hz : bytes z.val.val = hashed "pingo/key-build" (bytes seed.val ++ bytes bd.val ++ bytes fresh.val) 64 := by rw [hz]; simp
  rw [run_bind]
  refine An.doing_bind (read_does hC desc) [] (fun ⟨s0, f⟩ ρ h0 => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, serves_eq (s := s0) h0.1]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases c : didOf (bytes desc.val) = bytes served.val
  swap
  · rw [if_neg c, if_neg c]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos c, if_pos c]
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (deal_spec h0.1) ?_)
  rintro _ ⟨st, rfl, h, hd⟩
  simp only [branch_ok, bind_tc_ok]
  have := begin_runs hC hw seed i desc z.val h hd
  rw [hz] at this
  rw [← Option.map_id' (x := ExceptT.run _)]
  refine Runs.map this ?_
  rintro (⟨r, o⟩ | e) (e' | y) - q
  · exact q.elim
  · simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨⟨q.1, by rw [if_neg (by rw [q.2.2]; decide)]; rfl⟩, q.2.1⟩
  · cases (show e = e' from q); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
  · exact q.elim
theorem reply_runs {b} (hb : Stands ρ b s) (x : Slice U8) : Runs (keygen.bound.KeyGen.reply b x) (reply C s (bytes x.val)).run (Res fun
    | .Send k' out, (.inl y, _) => Stands ρ k' y.1 ∧ bytes out.val = y.2
    | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
    | _, _ => False) := by
  obtain ⟨k, gates⟩ := b
  obtain ⟨h, hg⟩ := hb
  dsimp only at h hg
  obtain ⟨r1, r2, r3⟩ := h.round
  have send (p : P (Run ρ × Bytes)) (c : Result (core.result.Result (alloc.vec.Vec U8) Abort × keygen.bound.KeyGen)) (hr : s.round < 4)
      (hp : Runs c (p (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧ r.2.run.round = k.round ∧
        ∀ i : U8, i.val = s.round + 1 → Stands ρ { r.2 with run := { r.2.run with round := i } } { y.1.1 with round := s.round + 1 }) r.1 y) :
      Runs (do
        let (r, self1) ← c
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => do
          let i ← self1.run.round + 1#u8
          ok (core.result.Result.Ok (keygen.bound.Next.Send { self1 with run := { self1.run with round := i } } val))
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual keygen.bound.Next (core.convert.FromSame Abort) residual)
      (((fun y => Sum.inl ({ y.1 with round := s.round + 1 }, y.2)) <$> p : P (Run ρ × Bytes ⊕ Bytes × Bytes × Bytes)) (bytes x.val)).run (Res fun
        | .Send k' out, (.inl y, _) => Stands ρ k' y.1 ∧ bytes out.val = y.2
        | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
        | _, _ => False) := by
    rw [run_map]
    refine Runs.map hp ?_
    rintro ⟨o | e, k'⟩ (e' | y) - q
    · exact q.elim
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      obtain ⟨q1, q2, q3⟩ := q
      dsimp only at q2
      step as ⟨i, hi⟩
      exact ⟨q3 i (by rw [hi, q2, r1]), q1⟩
    · cases (show e = e' from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    · exact q.elim
  unfold keygen.bound.KeyGen.reply reply
  split
  · rename_i c
    have c : s.round = 1 := by rw [← r1, show k.round = _ from c]; rfl
    rw [if_pos (by omega), if_pos c]
    refine send _ _ (by omega) ((compare_runs hC hw h.toFixed h.own h.sent gates x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, f, v, z, a, g, rfl, lv, e⟩ := q
    have t := h.tossed
    rw [if_pos (by omega)] at t
    rw [e] at f
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨⟨f.setup, f.i, f.lasting, f.held, f.seeds⟩, h.sent, h.own, ⟨hi, by simp, by simp [c]⟩,
      fun _ => ⟨rfl, by simpa [c] using lv, rfl⟩, by rw [if_pos (by simp [c])]; exact t⟩, by rw [if_neg (by omega)] at hg; rw [if_neg (by simp [c])]; exact hg⟩⟩
  · rename_i c
    have c : s.round = 2 := by rw [← r1, show k.round = _ from c]; rfl
    rw [if_pos (by omega), if_neg (by omega), if_pos c]
    refine send _ _ (by omega) ((commit_runs hw h c gates x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, a, b, z, d, w, rfl, e⟩ := q
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, rfl, ⟨hi, by simp, by simp [c]⟩,
      fun _ => by simpa [c] using h.listed c.ge, by rw [if_neg (by simp [c])]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩,
      by rw [if_neg (by omega)] at hg; rw [if_neg (by simp [c])]; exact hg⟩⟩
  · rename_i c
    have c : s.round = 3 := by rw [← r1, show k.round = _ from c]; rfl
    have t := h.tossed
    rw [if_neg (by omega)] at t hg
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    refine send _ _ (by omega) ((open_runs hw h.toFixed (h.listed (by omega)).2.2 h.own t.1 gates hg x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, v, g, rfl, e, lv, eg⟩ := q
    rw [e] at eg
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, h.own, ⟨hi, by simp, by simp [c]⟩,
      fun _ => ⟨rfl, by simpa [c] using lv, (h.listed (by omega)).2.2⟩, by rw [if_neg (by simp [c])]; exact t⟩, by rw [if_pos (by simp [c])]; exact eg⟩⟩
  · rename_i c1 c2 c3
    have c : s.round = 4 := by
      have u (n : U8) (e : k.round.val = n.val) : k.round = n := UScalar.eq_equiv .. |>.2 e
      by_contra g
      rcases (by omega : s.round = 1 ∨ s.round = 2 ∨ s.round = 3) with e | e | e
      exacts [c1 (u _ (r1.trans e)), c2 (u _ (r1.trans e)), c3 (u _ (r1.trans e))]
    have t := h.tossed
    rw [if_neg (by omega)] at t
    rw [if_pos c] at hg
    rw [if_neg (by omega), run_map, ← bind_pure (keygen.bound.KeyGen.certify ..)]
    refine Runs.map (certify_runs hC hw h.toFixed (by simpa [c] using h.listed (by omega)) t.2 gates hg x) ?_
    rintro ((_ | _) | e) (e' | y) - q <;> first | exact q.elim | exact (spec_ok _).2 q
end
theorem loads : Loads := fun _ hC hw ht => ⟨fun d x c =>
  ⟨fun kid => (verify_does hC hw ht d x c kid []).mono fun
      | .Ok _, .ok _, _, q => q.1 | .Err _, .error _, _, q => q | .Ok _, .error _, _, q => q | .Err _, .ok _, _, q => q,
    load_runs hC hw ht d x c⟩, fun s set r e => by
  unfold key.bound.Store.key
  rw [e]
  cases r <;> simp [branch_ok, branch_err, residual_err, alloc.sync.Arc.new]⟩
theorem generates : Generates := fun _ hC hw _ => ⟨Stands, start_runs hC hw, fun _ _ _ x h => reply_runs hC hw h x⟩

end BoundKeys
end Refine.Pingo
