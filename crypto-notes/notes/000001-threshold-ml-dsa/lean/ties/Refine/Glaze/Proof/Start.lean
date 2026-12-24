import Refine.Glaze.Proof.Start.Make
import Refine.Glaze.Proof.Start.Apart
import Refine.Glaze.Proof.Wide
/-! # Pool1 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Start
theorem start_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (s : session.Signer) (hg : s.group = ⟨g⟩) (hK : s.key = K) (hw : Words s)
    (msg : Slice U8) (hm : msg.length < 2 ^ 32) (seed : Seed) :
    Runs (s.pool_start_on msg seed) ((signerOf s).start O (setting g) (keyOf K) (bytes msg.val) (bytes seed.val))
      fun r y => outcome text r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Words r.2 ∧ r.2.group = s.group ∧ r.2.key = s.key := by
  have hW := S.words
  have hmax := hW.max
  have hpb : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have no (e : session.Abort) : Runs (ok (core.result.Result.Err e, s)) (some (Except.error (abort e), signerOf s))
      fun (r : core.result.Result (Vec U8) session.Abort × session.Signer) (y : Except Abort Bytes × Signer) =>
        outcome text r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Words r.2 ∧ r.2.group = s.group ∧ r.2.key = s.key :=
    Runs.ok ⟨rfl, rfl, hw, rfl, rfl⟩
  unfold session.Signer.pool_start_on session.Signer.start Signer.start admit
  generalize hq : Parse.all _ (bytes msg.val) = q
  simp only [hg, hK, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok] at no ⊢
  refine Runs.step (spec_mono (reader_new_spec msg hm) ?_)
  rintro r ⟨-, -, l0⟩
  refine read_then (array_spec l0 32#usize) (fun e _ => ?_) fun id s1 a r1 e1 ha l1 _ => ?_
  · simp at e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e]
    simp only [uncurry_apply_pair, branch_err, Start.residual, bind_tc_ok]
    exact no _
  simp at e1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (u16_spec l1) (fun e _ => ?_) fun t s2 t' r2 e2 ht l2 _ => ?_
  · obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e]
    simp only [uncurry_apply_pair, branch_err, Start.residual, bind_tc_ok]
    exact no _
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  have ht' : (UScalar.cast .Usize t').val = t ∧ t < 2 ^ 16 := by rw [← ht]; constructor <;> scalar_tac
  generalize UScalar.cast .Usize t' = tt at ht' ⊢
  obtain ⟨rfl, ht2⟩ := ht'
  split
  · rename_i c
    have c : tt.val ≠ (setting g).signers := by simpa [setting, UScalar.eq_equiv] using c
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e2, guard, c]
    exact no _
  rename_i c
  have c : tt.val = (setting g).signers := by simpa [setting, UScalar.eq_equiv] using c
  refine read_then (parties_spec hW l2 tt (by omega)) (fun e _ => ?_) fun set s3 set' r3 e3 hs l3 _ => ?_
  · simp at e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e2, guard, ← c, e]
    simp only [uncurry_apply_pair, branch_err, Start.residual, bind_tc_ok]
    exact no _
  obtain ⟨raw, e3, er⟩ : ∃ raw, (Parse.many 2 tt.val).run s2 = some (raw, s3) ∧ raw.map number = set := by
    rw [StateT.run_map] at e3
    rcases e : (Parse.many 2 tt.val).run s2 with _ | ⟨x, y⟩ <;> rw [e] at e3 <;> cases e3
    exact ⟨x, rfl, rfl⟩
  have hsl : set.length = tt.val := by rw [← er, List.length_map, (many_length e3).1]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (u16_spec l3) (fun e _ => ?_) fun b s4 b' r4 e4 hb l4 _ => ?_
  · obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e2, guard, ← c, e3, e]
    simp only [uncurry_apply_pair, branch_err, Start.residual, bind_tc_ok]
    exact no _
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hb' : (UScalar.cast .Usize b').val = b ∧ b < 2 ^ 16 := by rw [← hb]; constructor <;> scalar_tac
  generalize UScalar.cast .Usize b' = bb at hb' ⊢
  obtain ⟨rfl, hb2⟩ := hb'
  refine done_then l4 (fun e => ?_) fun e => ?_
  · obtain ⟨x, y, rfl⟩ := List.exists_cons_of_ne_nil e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e2, guard, ← c, e3, e4]
    simp only [branch_err, Start.residual, bind_tc_ok]
    exact no _
  subst e
  obtain rfl : q = .ok (id, set, bb.val) := by rw [← hq]; simp [Parse.all, e1, e2, guard, ← c, e3, e4, er]
  simp only [branch_ok, bind_tc_ok, ok_bind, vec_ne]
  subst ha
  clear hq e1 e2 e3 e4 er
  refine Runs.step (spec_mono (rising_below_spec _ _) fun b1 h1 => ?_)
  rw [deref_val, hs, show g.row.n.val = (setting g).n from rfl] at h1
  split
  swap
  · rw [need_neg fun x => ‹¬ _› (h1.2 x)]; exact no _
  rw [need_pos (h1.1 ‹_›), ok_bind, hs]
  split
  · rw [need_neg (of_decide_eq_true ‹_›)]; exact no _
  rename_i c2
  have c2 : set = (keyOf K).set := by simpa [keyOf] using c2
  rw [need_pos c2, ok_bind]
  refine Runs.step (spec_mono (key_fits_spec S s hg hK) fun b2 h2 => ?_)
  split
  swap
  · rw [need_neg fun x => ‹¬ _› (h2.2 x)]; exact no _
  rw [need_pos (h2.1 ‹_›), ok_bind]
  refine Runs.step (spec_mono (Wide.scale_spec g.row S.group.spare.1 S.group.spare.2) fun sc hsc => ?_)
  have hsc : K.scale = sc ↔ (keyOf K).scale = (setting g).scale := by
    rw [IScalar.eq_equiv, hsc.1]; exact Iff.rfl
  split
  · rename_i c; rw [need_neg fun x => (bne_iff_ne.1 c) (hsc.2 x.1)]; exact no _
  rename_i c
  have hsc := hsc.1 (IScalar.eq_of_val_eq (by simpa using c))
  refine Runs.step (spec_mono (pairs_apart_spec _ _ _) fun b3 h5 => ?_)
  have h5 : b3 = true ↔ (keyOf K).apart = true := by
    rw [h5, deref_val, deref_val]; simp only [keyOf, decide_eq_true_iff]
  split
  swap
  · rw [need_neg fun x => ‹¬ _› (h5.2 x.2)]; exact no _
  rw [need_pos (show (keyOf K).Sound (setting g) from ⟨hsc, h5.1 ‹_›⟩), ok_bind]
  refine Runs.step (spec_mono (place_of_spec _ _) fun pl h3 => ?_)
  rw [deref_val, hs] at h3
  split
  · rename_i c3
    rw [need_neg fun x => by have := List.idxOf_lt_length_of_mem x; rw [c3] at h3; simp only [keyOf] at this; omega]
    exact no _
  rename_i c3
  have hin : (keyOf K).id ∈ set := by
    by_contra x
    exact c3 (UScalar.eq_of_val_eq (by rw [h3, ← hsl]; exact List.idxOf_eq_length x))
  rw [need_pos hin, ok_bind]
  have : bb.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul hb2.le hpb
  refine Runs.step ?_
  step as ⟨n, en⟩
  refine Runs.step (spec_mono (coins_fit_spec g S.group K s hg hK a n) fun r h4 => ?_)
  rw [en, ← c2, show g.per_block.val = (setting g).perBlock from rfl] at h4
  have stop {e} (h : outcome (fun _ => ()) r = .error e) {k : Unit → _} : Runs (core.result.Result.Insts.CoreOpsTry.branch r >>= fun c =>
      match c with
      | .Continue a => k a
      | .Break x => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (Vec U8)
          (core.convert.FromSame session.Abort) x >>= fun y => ok (y, s)) (some (Except.error e, signerOf s))
      fun r y => outcome text r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Words r.2 ∧ r.2.group = ⟨g⟩ ∧ r.2.key = K := by
    obtain ⟨e, rfl, rfl⟩ := outcome_error h
    simp only [branch_err, Start.residual, bind_tc_ok]
    exact no e
  rcases eh : (signerOf s).coins with _ | H <;> rw [eh] at h4
  · exact stop h4
  simp only [orElse, Option.elim_some, ok_bind] at h4 ⊢
  by_cases c4 : H.party = (keyOf K).id ∧ H.group = (keyOf K).group ∧ H.chain = (setting g).chain ∧ H.far = (setting g).far ∧ H.tag = (setting g).tag
  swap
  · rw [need_neg c4] at h4 ⊢; exact stop h4
  rw [need_pos c4, ok_bind] at h4 ⊢
  by_cases c5 : H.pool = bytes a.val ∧ H.set = set ∧ H.shares.length = bb.val * (setting g).perBlock ∧
    bb.val * (setting g).perBlock ≠ 0 ∧ (signerOf s).last ≠ some (bytes a.val)
  swap
  · rw [need_neg c5] at h4 ⊢; exact stop h4
  rw [need_pos c5] at h4 ⊢
  obtain ⟨_, rfl⟩ := outcome_ok h4
  obtain ⟨held, ec, rfl⟩ := Option.map_eq_some_iff.1 eh
  simp only [branch_ok, bind_tc_ok, ec, ok_bind]
  change Runs _ (Run.keep _ _) _
  rw [keep_bind, ← hs, show List.idxOf (keyOf K).id (nats set'.val) = pl.val by rw [h3, hs]; rfl]
  refine Runs.bind (pool_new_runs S a set' pl bb held.shares seed hb2 (by simpa [coinsOf, setting] using c5.2.2.1)
    (hw.1 held ec)) ?_
  rintro (p | e) (e' | P) - h <;> simp only [Res] at h
  · obtain ⟨rfl, hp, d, hd⟩ := h
    simp only [branch_ok, bind_tc_ok, to_vec_eq]
    refine Runs.some ?_
    step with root_spec p.tree hd as ⟨rt, er⟩
    step with extend_spec ⟨rt.to_slice⟩ p.toss_commit.to_slice (by simp; omega) as ⟨o1, eo1⟩
    refine spec_bind (extend_spec o1 p.check_commit.to_slice (by simp [eo1]; omega)) fun o2 eo2 => (spec_ok _).2 ?_
    refine ⟨?_, rfl, ⟨nofun, fun x hx => ?_⟩, rfl, rfl⟩
    · simp only [outcome, text, eo2, eo1, vec_mk_val, to_slice_val, bytes_append, er]; rfl
    · cases hx; exact hp
  · subst h
    simp only [branch_err, Start.residual, bind_tc_ok]
    exact Runs.ok ⟨rfl, rfl, ⟨nofun, hw.2⟩, rfl, rfl⟩

end Refine.Glaze
