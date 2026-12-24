import Refine.FrazilRobust.Proof.Coordinator.Summon
import Refine.FrazilRobust.Proof.Coordinator.Named
import Refine.FrazilRobust.Proof.Certificate
import Refine.SeedEngineFirm.Proof.Certificate
/-! # Calls for certificates, and their answers -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open Refine.SeedEngineFirm (eachOf Signs accountRings)
open Refine.SeedEngine.Batch (eachBytes CheckRing)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem account_ring {r} (h : r ∈ accountRings) : CheckRing r := by
  simp only [accountRings, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CheckRing]
omit X in
theorem eachBytes_le {l : List Batch.Ring} (h : ∀ r ∈ l, CheckRing r) : eachBytes l ≤ 2 ^ 11 * l.length := by
  induction l with
  | nil => simp [eachBytes]
  | cons r l ih =>
    have := ih fun x m => h x (List.mem_cons_of_mem _ m)
    have := SeedEngineFirm.Proof.Entries.check_bytes (h r List.mem_cons_self)
    simp only [eachBytes, List.map_cons, List.sum_cons, List.length_cons] at *; omega
omit X in
theorem formed_spec (W : Words64) (l : Slice Batch.Ring) (h : ∀ r ∈ l.val, CheckRing r) (x : Slice U8) (hx : eachBytes l.val ≤ x.val.length) :
    coordinator.trial.formed l x ⦃ b => (b = true ↔ (eachOf l.val (bytes x.val)).isSome) ⦄ := by
  unfold coordinator.trial.formed coordinator.trial.formed_loop
  have := x.property
  refine over_loop l.val _ (fun k (y : Usize × Bool) => y.1.val = eachBytes k ∧ (y.2 = true ↔ (eachOf k (bytes x.val)).isSome)) _ _ _ (by simp)
    ⟨rfl, by simp [eachOf]⟩ ?_ ?_
  · rintro i it it' ⟨u, b⟩ hi e ⟨k1, k2⟩
    simp only [coordinator.trial.formed_loop.body, e, bind_tc_ok]
    dsimp only at k1 k2
    obtain ⟨r, er, hr⟩ := spec_imp_exists (Slice.index_usize_spec l i hi)
    have hok := SeedEngineFirm.Proof.Entries.check_ok (h r (hr ▸ List.getElem_mem _))
    obtain ⟨n, en, hn⟩ := spec_imp_exists (Batch.Proof.ringBytes_spec W r 1#usize hok (by simp))
    have s : eachBytes (l.val.take i.val ++ [r]) = u.val + n.val := by simp [eachBytes, k1, hn]
    have : u.val + n.val ≤ eachBytes l.val := by
      rw [← s, hr, ← take_step _ hi]
      exact ((List.take_sublist ..).map _).sum_le_sum (by simp)
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (show (u + n : Result Usize) ⦃ v => v.val = u.val + n.val ⦄ by step*)
    simp only [uncurry_apply_pair, er, en, ev, bind_tc_ok]
    step as ⟨z, hz, _⟩
    refine spec_bind (Batch.Proof.decode_spec W 2 r 1#usize z hok (by simp)) fun d hd => ?_
    rw [SeedEngineFirm.Proof.slice_bytes hz, hv, Nat.add_sub_cancel_left, k1, hn, show (1#usize : Usize).val = 1 from rfl] at hd
    rw [← hr, show core.result.Result.is_ok d = ok (Batch.decode r 1 (((bytes x.val).drop (eachBytes (l.val.take i.val))).take (Batch.ringBytes r 1))).isSome by
      revert hd; cases d <;> cases Batch.decode .. <;> simp [Matches, orElse, core.result.Result.is_ok], bind_tc_ok, spec_ok]
    refine ⟨_, rfl, by rw [s, hv], ?_⟩
    rw [Bool.and_eq_true, k2, SeedEngineFirm.Proof.Entries.eachOf_append]
    simp only [eachOf]
    cases eachOf (l.val.take i.val) (bytes x.val) <;> cases Batch.decode .. <;> simp
  · rintro it it' ⟨u, b⟩ e k
    simp only [coordinator.trial.formed_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k.2⟩
omit X in
/-- The answer a of holder l is well formed and signed. -/
def Seals (B : Board) (x : Exhibit) (l : ℕ) (a : Bytes) : Prop := let n := eachBytes x.rings.val
  a.length = n + 4627 ∧ (eachOf x.rings.val a).isSome ∧
    Signs B x.tag l (bytes x.on.val) ((if x.tag = .Value then [(bytes x.head.val).getLast!] else []) ++ a.take n) (a.drop n)
omit X in
theorem exhibit_signed_spec (W : Words64) (x : Exhibit) (hx : FitExhibit x) (v : Slice U8) (hv : v.val.length < 2 ^ 20) :
    Exhibit.signed x v ⦃ r => bytes r.val = (if x.tag = .Value then [(bytes x.head.val).getLast!] else []) ++ bytes v.val ∧ r.val.length < 2 ^ 21 ⦄ := by
  unfold Exhibit.signed
  rw [show seed_engine.firm.claims.Tag.Insts.CoreCmpPartialEqTag.eq x.tag .Value = ok (decide (x.tag = .Value)) by
    cases x.tag <;> simp [seed_engine.firm.claims.Tag.Insts.CoreCmpPartialEqTag.eq, read_discriminant, seed_engine.firm.claims.Tag.read_discriminant], bind_tc_ok]
  have := List.length_pos_iff.2 hx.1
  split
  · step as ⟨i, hi, _⟩
    step as ⟨y, hy⟩
    step with led_spec W y v (by omega) as ⟨r, h1, h2⟩
    refine ⟨?_, by omega⟩
    rw [if_pos (by simp_all), h1, le_one, hy, List.getLast!_eq_getElem!, ← map_at! (f := byte) (b := bytes x.head.val) rfl _ (by simp; omega)]
    simp [hi]
  · step as ⟨r, hr⟩
    exact ⟨by rw [if_neg (by simp_all), hr]; rfl, by rw [hr]; omega⟩
omit X in
theorem entry_put_spec (W : Words64) (x : Exhibit) (hx : FitExhibit x) {R} (hR : SeedEngineFirm.IsRoster R B) (l : Usize) (answer) (v : alloc.vec.Vec U8)
    (hv : v.val.length < 2 ^ 40) : Exhibit.put x R l answer v ⦃ b w => let y := answer.map (bytes ·.val)
      (b = true ↔ ∀ a ∈ y, Seals B x l.val a) ∧ w.val.length ≤ v.val.length + 2 ^ 16 ∧
      bytes w.val = bytes v.val ++ if ∃ a ∈ y, Seals B x l.val a then le 1 l.val ++ y.getD [] else [] ⦄ := by
  unfold Exhibit.put Exhibit.entry
  rcases answer with _ | a
  · simp
  have M := usize_max W
  have ck := fun r m => account_ring (hx.2.2.2 r m)
  have := eachBytes_le ck; have := hx.2.2.1
  have sb : seed_engine.firm.claims.SIGNATURE_BYTES.val = 4627 := by simp [seed_engine.firm.claims.SIGNATURE_BYTES]
  have no : ¬ Seals B x l.val (bytes a.val) → (ok (false, v) : Result _) ⦃ b w => let y := (some a).map (bytes ·.val)
      (b = true ↔ ∀ a ∈ y, Seals B x l.val a) ∧ w.val.length ≤ v.val.length + 2 ^ 16 ∧
      bytes w.val = bytes v.val ++ if ∃ a ∈ y, Seals B x l.val a then le 1 l.val ++ y.getD [] else [] ⦄ := fun c => by simp [c]
  simp only [bind_assoc]
  step with Batch.Proof.elements_spec W x.rings.deref (by simpa using ck) (by simp; omega) as ⟨n, hn⟩
  rw [deref_val] at hn
  step as ⟨m, hm⟩
  have ld : a.deref.len.val = a.val.length := by simp
  split
  · rw [bind_tc_ok]; exact no fun c => by have := c.1; rw [bytes_length] at this; scalar_tac
  have la : a.val.length = n.val + 4627 := by scalar_tac
  simp only [bind_assoc]
  step with formed_spec W x.rings.deref (by simpa using ck) a.deref (by simp; omega) as ⟨b, hb⟩
  rw [deref_val, deref_val] at hb
  split
  swap; · rw [bind_tc_ok]; exact no fun c => ‹¬ _› (hb.2 c.2.1)
  obtain ⟨s, es, hs, _⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ a.deref (by simp; omega))
  obtain ⟨z, ez, hz, _⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ a.deref (by simp; omega))
  simp only [core.slice.index.Slice.index, es, ez, bind_tc_ok, bind_assoc, to_vec_eq]
  have e1 : bytes s.val = (bytes a.val).take (eachBytes x.rings.val) := by rw [SeedEngineFirm.Proof.slice_bytes hs, ← hn]; simp
  have e2 : bytes z.val = (bytes a.val).drop (eachBytes x.rings.val) := by rw [hz, bytes_drop, ← hn]; simp
  have l1 : s.val.length = n.val := by simpa using ‹s.length = _›
  have l2 : z.val.length = 4627 := by rw [hz]; simp; omega
  step with exhibit_signed_spec W x hx s (by omega) as ⟨u, hu, _⟩
  step with ((SeedEngineFirm.Proof.rosters_holds W).2.2 R B hR).2.2 x.tag l x.on u.deref z (by simp; omega) as ⟨c, hc⟩
  rw [deref_val, hu, e1, e2] at hc
  split
  swap; · rw [bind_tc_ok]; exact no fun k => ‹¬ _› (hc.2 k.2.2)
  have yes : Seals B x l.val (bytes a.val) := ⟨by simp; omega, hb.1 ‹_›, hc.1 ‹_›⟩
  simp only [bind_tc_ok]
  step with SeedEngineFirm.Proof.Spots.put_spec W ⟨l, ⟨s⟩, ⟨z⟩⟩ v (show _ + (1 + s.val.length + z.val.length) < _ by omega) as ⟨w, hw⟩
  have e3 : bytes w.val = bytes v.val ++ (le 1 l.val ++ bytes a.val) := by
    rw [hw, ← List.take_append_drop (eachBytes x.rings.val) (bytes a.val), ← e1, ← e2, ← List.append_assoc (le _ _)]; rfl
  have := congrArg List.length e3
  simp only [bytes_length, List.length_append, le_length] at this
  exact ⟨by simpa using yes, by omega, by simp [yes, e3]⟩
omit X in
abbrev SealedBy (B : Board) (x : Exhibit) (got : Got) (l : ℕ) : Prop := ∃ a ∈ got[l]?.join, Seals B x l a
theorem seals_spec (h : St g t B R a none C O []) (x : Exhibit) (hx : FitExhibit x) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (lg : got.val.length ≤ 32) :
    coordinator.trial.Coordinator.sealed_loop ⟨0#usize, got.len⟩ C x.body x.head x.tag x.on x.rings got x.head 0#u32 ⦃ y =>
      let all := List.range (gotIn got.val).length
      y.1 = C ∧ bytes y.2.1.val = bytes x.head.val ++ (all.filter (SealedBy B x (gotIn got.val) ·)).flatMap (fun l => le 1 l ++ (gotIn got.val).at l) ∧
      y.2.2.val = ((gotIn got.val).blame all (¬ SealedBy B x (gotIn got.val) ·)).named ⦄ := by
  unfold coordinator.trial.Coordinator.sealed_loop
  refine over_loop (List.range (gotIn got.val).length) _ (fun k (y : alloc.vec.Vec U8 × U32) => y.1.val.length ≤ 2 ^ 32 + 2 ^ 16 * k.length ∧
    bytes y.1.val = bytes x.head.val ++ (k.filter (SealedBy B x (gotIn got.val) ·)).flatMap (fun l => le 1 l ++ (gotIn got.val).at l) ∧
    y.2.val = ((gotIn got.val).blame k (¬ SealedBy B x (gotIn got.val) ·)).named) _ _ _ (by simp) ⟨by have := hx.2.1; simp; omega, by simp, rfl⟩ ?_ ?_
  · rintro i it it' ⟨v, U⟩ hi e ⟨k1, k2, k3⟩
    simp only [coordinator.trial.Coordinator.sealed_loop.body, e, bind_tc_ok, Std.lift]
    simp only [List.length_range, gotIn_length, List.length_take] at hi k1
    dsimp only at k2 k3
    step as ⟨o, ho⟩
    refine spec_bind (entry_put_spec h.ground.words x hx h.board i o v (by omega)) ?_
    rintro ⟨b, w⟩ ⟨q1, q2, q3⟩
    rw [ho, ← gotIn_at _ _ hi] at q1 q3
    simp only [uncurry_apply_pair]
    step with flag_spec _ i (by omega) as ⟨u, hu⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_take, List.length_range, gotIn_length, List.length_singleton] at q2 ⊢
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact q2.trans (Nat.add_le_add_right k1 _)
    · rw [q3, k2, List.getElem_range, List.filter_append, List.flatMap_append, List.append_assoc, List.filter_singleton]
      by_cases c : SealedBy B x (gotIn got.val) i.val
      · rw [if_pos c, decide_eq_true c]; simp [Got.at]
      · rw [if_neg c, decide_eq_false c]; simp
    · rw [UScalar.val_or, k3, hu, List.getElem_range, Got.blame, Got.blame, those_concat]
      have : ¬ b = true ↔ ¬ SealedBy B x (gotIn got.val) i.val ∧ (gotIn got.val)[i.val]?.join.isSome := by
        rw [q1, SealedBy]
        cases (gotIn got.val)[i.val]?.join <;> simp
      simp only [decide_eq_true_eq, this]
      congr
  · rintro it it' ⟨v, U⟩ e k
    simp only [coordinator.trial.Coordinator.sealed_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, k.2⟩
omit X in
theorem sealed_eq (O : Office) (x : Exhibit) (got : Got) : O.sealed g t B x got =
    let whole := bytes x.head.val ++ ((List.range got.length).filter (SealedBy B x got ·)).flatMap fun l => le 1 l ++ got.at l
    unless' (tried (namedIn g t B whole)) >>= fun found => pure (({ O with certificates := O.certificates ++ found.toList.map (·, whole) }.settle g
      ⟨(got.blame (List.range got.length) (¬ SealedBy B x got ·)).named ||| found.getD 0, 0⟩).next g) := by
  unfold Office.sealed
  dsimp only
  rw [List.filter_congr (q := fun l => decide (SealedBy B x got l))]
  · rfl
  · exact fun _ _ => decide_eq_decide.2 Iff.rfl
theorem sealed_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (x : Exhibit) (hx : FitExhibit x) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (coordinator.trial.Coordinator.sealed C x got) (O.sealed g t B x (gotIn got.val)) := by
  unfold coordinator.trial.Coordinator.sealed
  have W := h.ground.words; have sz := h.ground.sizes; have M := h.ground.max
  have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  rw [vec_clone, bind_tc_ok, sealed_eq]
  refine .step (seals_spec h x hx got (by omega)) ?_
  rintro ⟨C', v, U⟩ ⟨e, k1, k2⟩
  obtain rfl : C = C' := e.symm
  dsimp only at k1 k2 ⊢
  have lt : U.val < 2 ^ g.profile.n.val := k2 ▸ (any_lt.1 (blame_lt _ _ fun j m => by simpa [lg] using m)).1
  rw [← k1, ← k2]
  clear k1 k2
  refine .bind (fun found e => .pure ?_) fun _ e => by obtain ⟨_, -, ⟨⟩⟩ := thenMap_ok e
  obtain ⟨y, ey, ⟨⟩⟩ := thenMap_ok e
  have ey : namedIn g t B (bytes v.deref.val) = some y := by rw [deref_val]; exact tried_ok ey
  obtain ⟨aes, sound⟩ := h.sound
  have := (judges_holds aes sound g t v.deref h.ground.group h.ground.terms.1).1 _ B y h.ground.terms.2 h.board
    (by have := h.inv.fixed.2.2.2.1; omega) ey
  rw [← h.group, ← h.terms] at this
  refine spec_bind this fun z hz => ?_
  refine spec_bind (Pₘ := fun p => p.1.val.map (fun x => (x.1.val, bytes x.2.val)) = O.certificates ++ y.toOption.toList.map (·, bytes v.val) ∧
    p.2.val = U.val ||| y.toOption.getD 0 ∧ p.2.val < 2 ^ g.profile.n.val) ?_ ?_
  · rcases y with e | V
    · rw [matches_err' hz]
      exact (spec_ok _).2 ⟨by simpa [Except.toOption] using h.fields.certificates, by simp [Except.toOption], lt⟩
    obtain ⟨V, rfl, rfl⟩ := matches_ok' hz
    have := h.inv.numbers.2.2
    rw [← h.fields.certificates, List.length_map] at this
    step with alloc.vec.Vec.push_spec C.certificates (V, v) (by omega) as ⟨w, hw⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    exact ⟨by simp [hw, h.fields.certificates, Except.toOption], by simp [Except.toOption],
      Nat.or_lt_two_pow lt (namedIn_lt h.ground.terms.2 h.inv.fixed.2.2.2.1 ey)⟩
  rintro ⟨w, V⟩ ⟨q1, q2, q3⟩
  have k := h.move (a' := a + 1) (E' := []) (C' := { C with certificates := w })
    (O' := { O with certificates := O.certificates ++ y.toOption.toList.map (·, bytes v.val) }) { h.fields with certificates := q1 }
    { h.inv.mono (Nat.le_add_right a 1) with numbers := by have := h.inv.numbers; cases y <;> simp [Except.toOption] <;> omega }
  refine spec_bind (settle_spec k (by omega) ⟨V, 0#u32⟩ (y := ⟨U.val ||| y.toOption.getD 0, 0⟩) (by rw [← q2]; rfl)
    (by rw [← q2]; simpa [Blamed.any] using q3)) fun C2 k2' => ?_
  exact spec_mono (next_spec k2' (by omega)) fun r hr => ⟨_, rfl, hr⟩

/-! ## Calls on disputed claims -/
theorem file_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (b : Slice U8) (hb : 147 ≤ b.val.length ∧ b.val.length < 2 ^ 36) :
    coordinator.trial.Coordinator.file C b ⦃ C' => St g t B R (a + 2 ^ 36) β C' (O.file g t (bytes b.val)) E ⦄ := by
  unfold coordinator.trial.Coordinator.file Office.file coordinator.trial.Coordinator.file_loop
  have W := h.ground.words; have M := h.ground.max
  obtain ⟨n, back, dec, calls⟩ := SeedEngineFirm.Proof.spots_holds W
  step as ⟨s, hs, _⟩
  refine spec_bind (dec _ s (h.terms ▸ h.ground.terms.1)) fun y hy => ?_
  rw [SeedEngineFirm.Proof.slice_bytes hs, n, List.drop_zero, Nat.sub_zero, h.terms] at hy
  rcases e : SeedEngineFirm.spotOf t ((bytes b.val).take 147) with _ | p <;> rw [e] at hy
  · rw [matches_err' hy]; exact (spec_ok _).2 (h.mono (by omega))
  obtain ⟨p, rfl, rfl⟩ := matches_ok' hy
  step as ⟨z, hz, _⟩
  step with SeedEngineFirm.Proof.Spots.bytes_spec' W p (SeedEngineFirm.Proof.Spots.bounded_of e) as ⟨len, hl, _⟩
  refine spec_bind ((SeedEngineFirm.Proof.signedLists_holds W).2.2 z len (by omega)) fun y hy => ?_
  rw [hz, bytes_drop, n, hl] at hy
  rw [Option.bind_some]
  rcases e' : SeedEngineFirm.entriesOf _ ((bytes b.val).drop 147) with _ | l <;> rw [e'] at hy
  · rw [matches_err' hy]; exact (spec_ok _).2 (h.mono (by omega))
  obtain ⟨l, rfl, rfl⟩ := matches_ok' hy
  have each := SeedEngineFirm.Proof.Signers.entries_length e'
  have ll : l.val.length < 2 ^ 36 := by
    simp only [SeedEngineFirm.entriesOf, Option.ite_none_right_eq_some, Option.some.injEq] at e'
    have := congrArg List.length e'.2
    simp only [List.length_map, List.length_range, List.length_drop, bytes_length] at this
    exact this ▸ (Nat.div_le_self ..).trans_lt (by omega)
  simp only [Option.map_some, Option.getD_some]
  set F := fun x : SeedEngineFirm.Entry => exhibitOf (le 1 1 ++ bytes b.val) ([1] ++ SeedEngineFirm.spotBytes (SeedEngineFirm.siteIn p) ++ x.bytes) .Point
    (SeedEngineFirm.spotDigest (bytes g.setup.val) (SeedEngineFirm.siteIn p)) [.K] with hF
  refine spec_bind (over_loop l.val _ (fun k (v : alloc.vec.Vec Exhibit) => v.val = O.docket ++ (k.map SeedEngineFirm.entryIn).map F ∧
    ∀ x ∈ (k.map SeedEngineFirm.entryIn).map F, Filed x) (fun y => y.1 = C.group ∧ y.2.val = O.docket ++ (l.val.map SeedEngineFirm.entryIn).map F ∧
    ∀ x ∈ (l.val.map SeedEngineFirm.entryIn).map F, Filed x) _ _ (by simp) ⟨by simpa using h.fields.docket, by simp⟩ ?_ ?_) ?_
  · intro i it it' v hi e1 ⟨k1, k2⟩
    simp only [coordinator.trial.Coordinator.file_loop.body, e1, bind_tc_ok, Std.lift]
    step with led_spec W 1#u8 b (by omega) as ⟨u, hu, lu⟩
    step as ⟨x, hx⟩
    have lx := each _ (List.mem_map_of_mem (hx ▸ List.getElem_mem hi))
    simp only [SeedEngineFirm.entryIn, bytes_length] at lx
    step with ((SeedEngineFirm.Proof.certifies_holds W).2 (Std.Array.empty _).to_slice).2 p x
      (by simp [SeedEngineFirm.Brief, Std.Array.empty]; omega) as ⟨head, hh⟩
    rw [show (Std.Array.empty seed_engine.firm.spot.Signed).to_slice.val = [] by simp [Std.Array.empty], List.flatMap_nil, List.append_nil] at hh
    step with (calls p C.group.setup).2.1 as ⟨d, hd⟩
    have := h.inv.docket.1
    step with alloc.vec.Vec.push_spec v _ (by simp [k1]; omega) as ⟨w, hw⟩
    have lh := congrArg List.length hh
    rw [back _ _ _ e] at lh
    simp only [bytes_length, List.length_append, le_length, List.length_take, SeedEngineFirm.Entry.bytes, SeedEngineFirm.entryIn] at lh
    have ex : F (SeedEngineFirm.entryIn x) = ⟨u, head, .Point, d, alloc.slice.Slice.into_vec (Array.make 1#usize [.K]).to_slice⟩ := by
      rw [hF]
      simp only [exhibitOf]
      rw [bytesOf_of hu, bytesOf_of (v := head) (b := [1] ++ _ ++ _) hh, digestOf_of (h.group ▸ hd), toVec_of (single_val _)]
    refine ⟨_, rfl, by simp [hw, k1, ← hx, ex], fun y m => ?_⟩
    rw [List.map_append, List.map_append, List.mem_append] at m
    refine m.elim (k2 y) fun m => ?_
    rw [List.mem_singleton.1 m, ← hx, ex]
    exact ⟨⟨List.ne_nil_of_length_pos (by dsimp only; omega), by dsimp only; omega, by simp [single_val], by simp [single_val, accountRings]⟩,
      by dsimp only; omega⟩
  · intro it it' v e1 k
    simp only [coordinator.trial.Coordinator.file_loop.body, e1, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, k⟩
  · rintro ⟨_, v⟩ ⟨rfl, k1, k2⟩
    exact (spec_ok _).2 ((h.file v k1 k2).mono (by simp; omega))

end Refine.FrazilRobust.Proof.Bureau
