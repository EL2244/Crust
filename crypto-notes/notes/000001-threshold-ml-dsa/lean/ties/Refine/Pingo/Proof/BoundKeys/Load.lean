import Refine.Pingo.Statement.BoundKeys
import Refine.Pingo.Proof.Keys
/-! # The description, verify and load -/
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
variable [Keys] {C : Crypto} (hC : Obeys C)
include hC
theorem read_does (desc : Slice U8) : Doing (fun s ρ => IsSetup s.1 ρ (bytes desc.val) ∧ s.1.seeds.val = [] ∧ (bytes desc.val).head? = some (byte s.2))
    (keygen.bound.read desc) (setup C (bytes desc.val)) := by
  intro m
  unfold keygen.bound.read setup
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨l, hl⟩ : ∃ l, desc.val = l := ⟨_, rfl⟩
  have first : core.slice.Slice.first desc = ok l.head? := by simp [core.slice.Slice.first, hl, List.head?_eq_getElem?]
  rw [first]
  rcases l with _ | ⟨a, l⟩
  · rw [if_neg (by simp [hl])]; simp only [List.head?_nil, core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  have hd : (bytes desc.val).head? = some (Rust.byte a) := by simp [hl, bytes]
  simp only [List.head?_cons, core.option.Option.ok_or, branch_ok, bind_tc_ok]
  obtain ⟨o, eo, ho⟩ : ∃ o, key.bound.Form.of a = ok o ∧ match o with
      | some f => Rust.byte a = byte f
      | none => Rust.byte a ≠ 2 ∧ Rust.byte a ≠ 3 := by
    unfold key.bound.Form.of
    split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · rename_i h2 h3
      exact ⟨_, rfl, fun e => h2 (UScalar.eq_equiv .. |>.2 (congrArg Fin.val e)), fun e => h3 (UScalar.eq_equiv .. |>.2 (congrArg Fin.val e))⟩
  rw [eo]
  rcases o with _ | f
  · rw [if_neg (by simpa [hd] using ho)]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos (by rw [hd, ho]; cases f <;> simp [byte])]
  simp only [Mem.copy_eq, bind_assoc, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step (spec_mono (Sto.umut v 0#usize (by simp [hv, hl])) ?_)
  rintro ⟨_, back⟩ ⟨-, hb⟩
  have e : bytes (back keygen.VERSION).deref.val = 1 :: (bytes desc.val).drop 1 := by rw [deref_val, hb, hv, hl]; simp [bytes, keygen.VERSION]; rfl
  simp only [uncurry_apply_pair]
  rw [← e, ← bind_pure (Pingo.setup C _ m).run]
  refine An.doing_bind (Kg.read_does hC _) m (fun s ρ ⟨h, h0⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok]
  have dg : keygen.digest desc ⦃ r => bytes r.val = didOf (bytes desc.val) ⦄ := by
    unfold keygen.digest
    simp only [lift, bind_tc_ok]
    refine spec_bind (hash_spec "pingo/key-description" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
    simpa [didOf] using digest64_spec hy
  refine Runs.step (spec_mono dg fun a ha => Runs.ok ?_)
  exact And.intro ⟨h.row, h.ramp, ha, by rw [h.keys.1, e]; simp [hl, bytes], h.keys.2⟩ (And.intro h0 (And.intro (hd.trans (congrArg _ ho)) rfl))
variable (hw : Words64) (ht : Tabulates)
include hw ht
theorem verify_does (desc x cert : Slice U8) (kid : Digest) : Doing (fun g y => IsRecord g.inner.val y.1 y.2 ∧ (bytes desc.val).head? = some (byte g.form) ∧ g.inner.val.kid = kid)
    (keygen.bound.verify desc kid x cert) (underKid (bytes kid.val) (bytes x.val) (verified C (bytes desc.val) (bytes x.val) (bytes cert.val))) := by
  intro m
  unfold keygen.bound.verify underKid verified
  refine Runs.step ?_; step with kid_spec x as ⟨a, ha⟩
  have same (b : Digest) : b = kid ↔ bytes b.val = bytes kid.val := by rw [bytes_inj, Array.eq_iff]
  rw [array_ne, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases ck : a = kid
  swap
  · rw [if_pos (by simpa using ck), if_neg fun q => ck ((same a).2 (ha.trans q))]; exact Runs.ok rfl
  subst ck
  rw [if_neg (by simp), if_pos ha.symm]
  dsimp only
  rw [run_bind]
  refine An.doing_bind (read_does hC desc) m (fun ⟨s, f⟩ ρ ⟨h, _, hf⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  dsimp only at h hf
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, record_eq, run_bind, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length]
  by_cases c : x.val.length = 8224
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg fun e => c e.1]; exact Runs.ok rfl
  rw [if_neg (by simp; scalar_tac)]
  refine Runs.step ?_; step with certified_spec hC h a cert as ⟨r, hr⟩
  rw [hr, ha]
  by_cases c1 : cert.val.length = 4627 * ρ.N
  swap
  · rw [if_neg c1, if_neg fun e => c1 e.2]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos c1, if_pos (And.intro c c1)]
  dsimp only
  split_ifs with c2
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Pingo.run_within]
  obtain ⟨m1, -, -, d, -, e, hd⟩ := h.row
  have := records hw ht d ρ hd (e ▸ m1) s.did x
  rw [e, h.did] at this
  rcases record_run (bytes x.val) with q | ⟨y, q, eb⟩ <;> rw [q] at this ⊢
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists this; rw [e]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [Option.map_some, if_true, Option.bind_some] at this ⊢
  split_ifs at this ⊢
  · obtain ⟨_, e, g, rfl, hg⟩ := spec_imp_exists this
    rw [e]; simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.new]
    exact Runs.ok (by exact And.intro hg (And.intro hf (And.intro ((same _).2 (by rw [hg.names.2.2, eb, ha])) rfl)))
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists this; rw [e]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
set_option maxRecDepth 40000 in
theorem load_runs (desc x cert : Slice U8) (kid : Digest) (j : Usize) (bd) : Runs (keygen.bound.load desc (kid, j) x cert bd)
    (loaded C (bytes desc.val) (bytes kid.val) j.val (bytes cert.val) (bytes x.val)).run
    (Res fun s y => IsStore s.inner y.1.1 y.1.2.1 y.1.2.2 ∧ (bytes desc.val).head? = some (byte s.form) ∧ s.build = bd) := by
  have err {T δ : Type} {Q : T → δ → Prop} (e : Abort) : Runs (ok (.Err e : core.result.Result T Abort)) (some (.error e)) (Res Q) := Runs.ok rfl
  unfold keygen.bound.load loaded
  simp only [uncurry_apply_pair]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  simp only [run_bind, run_get, Option.bind_eq_bind, Option.bind_some, record_eq, bind_tc_ok, lift]
  refine (number_reads hr).bind (fun i r1 i' s1 _ ⟨hi, li⟩ h1 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hi
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (take_at h1 8224#usize 8224 (by simp)).bind (fun a r2 a' s2 _ ha h2 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  obtain rfl := ha.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨u, hu⟩
  refine Runs.step ?_; step as ⟨v, hv⟩
  have : (core.num.Usize.saturating_sub x.len v).val = (bytes x.val).length - 8258 := by
    simp [core.num.Usize.saturating_sub, UScalar.saturating_sub, hv, hu]
    exact Nat.mod_eq_of_lt (by have := x.property; have := hw.max; rw [show System.Platform.numBits = 64 from hw]; omega)
  rw [← this]
  refine (take_reads h2 _).bind (fun b r3 b' s3 _ ⟨hb, _⟩ h3 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases cj : i.val = j.val
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using cj), if_neg cj]; exact err _
  rw [if_neg (by simpa [UScalar.eq_equiv] using cj), if_pos cj]
  dsimp only
  refine An.doing_bind (verify_does hC hw ht desc a cert kid) s3 (fun g ⟨ρ, y⟩ ⟨hg, hf, hk⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, run_bind, key.bound.Group.kid, arc_deref]
  refine Runs.step ?_; step with tag_spec g.inner.val.kid i b as ⟨z, hz⟩
  refine (take_at h3 32#usize 32 (by simp)).bind (fun t r4 t' s4 _ ⟨et, lt⟩ _ _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst et
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with same_spec z.val.to_slice t (by simpa using lt.symm) as ⟨e, he⟩
  rw [to_slice_val, hz, hk, eq_comm (b := bytes t.val)] at he
  by_cases c : e = true
  swap
  · rw [if_neg c, if_neg (mt he.2 c)]; exact err _
  rw [if_pos c, if_pos (he.1 c)]
  simp only [Mem.copy_eq, bind_assoc, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨w, ew⟩
  unfold key.Store.new
  simp only [arc_deref, bind_tc_ok, bind_assoc]
  have n := hg.row.1.1.N
  dsimp only at n hg
  by_cases c2 : i.val < ρ.N
  swap
  · rw [if_pos (by scalar_tac), dif_neg c2]; simp only [branch_err, bind_tc_ok, residual_err]; exact err _
  rw [if_neg (by scalar_tac), dif_pos c2]
  simp only [bind_assoc]
  let k : Keyed ρ := ⟨y.sid, y.salt, bytes kid.val, ⟨i.val, c2⟩, fun _ => []⟩
  refine Runs.step (spec_mono (held_spec hg.row.1 hg.row.2 k i rfl) ?_)
  rintro _ ⟨hl, rfl, eh⟩
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  have lh : hl.val.length = k.held.length := by simpa [nats] using congrArg List.length eh
  have := held_length (row_facts hg.row.1).2.2.2.2 k
  refine Runs.step ?_; step as ⟨n2, e2⟩
  simp only [run_bind, run_need, run_pure, Option.bind_eq_bind, Option.bind_some, bytes_length]
  by_cases c3 : b.val.length = 32 * k.held.length
  · rw [if_pos (by rw [UScalar.eq_equiv, e2]; simp [ew, c3, lh]), if_pos c3]
    obtain ⟨f1, f2⟩ := flat_slices k.held (held_nodup k) (bytes b.val) (by simpa using c3)
    simp only [zeroize.Zeroizing.new, branch_ok, bind_tc_ok]
    exact Runs.ok ⟨⟨hg, rfl, rfl, by rw [hk], rfl, eh, by rw [ew]; exact f1.symm, f2⟩, hf, rfl⟩
  · rw [if_neg (by rw [UScalar.eq_equiv, e2]; simpa [ew, lh] using c3), if_neg c3]; simp only [branch_err, bind_tc_ok, residual_err]; exact err _

end BoundKeys
end Refine.Pingo
