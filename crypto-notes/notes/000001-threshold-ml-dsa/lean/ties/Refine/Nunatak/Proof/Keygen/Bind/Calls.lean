import Refine.Nunatak.Proof.Keygen.Bind.Digest
import Refine.Nunatak.Proof.Keygen.Calls
import Refine.Nunatak.Proof.Keygen.Imported
import Refine.Nunatak.Proof.Keygen.Reads
/-! # round, bind, checked and sid, from the claims on advance -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes}
/-- What bind needs of the model's round 1. -/
def First (st : State H) (o : Outbox field (kem H) × State H) : Prop :=
  o.2.stage = 2 ∧ o.2.me = st.me ∧ o.2.roles = st.roles ∧ (sealed H o.2 1 o.1).length ≤ 4000
theorem blocks_length (c : List (Fin 1568 → Fin 256)) : (c.flatMap List.ofFn).length = c.length * 1568 := by
  rw [flatMap_length c List.ofFn 1568 fun _ => List.length_ofFn, Nat.mul_comm]
theorem first_of {st : State H} (one : st.stage = 1) {box o} (e : run H own (st.step noExt expandA box) = some o) : First st o := by
  have n₁ : st.me + 1 ≠ st.me := by generalize st.me = p; revert p; decide
  rw [show st.step noExt expandA box = st.round₁ box by unfold PState.step; rw [one]; rfl] at e
  obtain ⟨c, lc, ec⟩ := ReadBack.round₁_post _ _ e
  have post : ReadBack.Post own (st.round₁ box) fun o => o.2.stage = 2 ∧ o.2.me = st.me ∧ o.2.roles = st.roles := by
    unfold PState.round₁
    exact .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩
  obtain ⟨a, b, d⟩ := post _ e
  refine ⟨a, b, d, ?_⟩
  rw [sealed, if_pos (by omega), b, ec]
  simp only [n₁, if_false, Option.elim, msgBytes, ctsBytes]
  have := st.me.isLt
  exact (blocks_length c).trans_le ((congrArg (· * 1568) lc).trans_le (by omega))
theorem hello_length {h : Hello (kem H)} {n : ℕ} (l : h.2.length = n) : (helloBytes H h).length = 32 + n * 1568 := by
  rw [helloBytes, List.length_append, str32_length, ← l]
  exact congrArg (32 + ·) (blocks_length h.2)
variable [nunatak.Ext] (R : Runs H)
include R
theorem bindCalls_of {At : nunatak.keygen.Keygen → State H → Prop}
    {step : nunatak.keygen.Keygen → State H → Bytes → Except Abort (Outbox field (kem H) × State H)} {last : ℕ} {b : State H → ℕ}
    (late : 3 ≤ last)
    (adv : ∀ x st incoming, At x st → nunatak.keygen.Keygen.advance x incoming ⦃ r =>
      Gives r (if st.stage = last then .error .Order else step x st (bytes incoming.val)) fun y z =>
        At y.1 z.2 ∧ bytes y.2.val = sealed H z.2 st.stage z.1 ⦄)
    (holds : ∀ x st, At x st → x.step.val = st.stage ∧ Early H own x st ∧ JobByte x.job (.ofNat 256 (b st)) ∧
      (∃ len l, Lengths x.job len l ∧ ∀ i j, i ≠ j → len 1 i j = i.val * 1568) ∧ (3 ≤ st.stage → bytes x.sid.val = str64 st.sid))
    (first : ∀ x st z o, st.stage = 1 → step x st z = .ok o → First st o ∧ b o.2 = b st) : BindCalls H At step last b where
  round x st incoming h := by
    obtain ⟨s, -⟩ := holds x st h
    unfold nunatak.keygen.Keygen.round
    split
    · rw [if_pos (.inl (by scalar_tac))]; exact (spec_ok _).2 rfl
    split
    · rw [if_pos (.inr (.inl (by scalar_tac)))]; exact (spec_ok _).2 rfl
    have a : st.stage ≠ 1 := by scalar_tac
    have c : st.stage ≠ 2 := by scalar_tac
    simpa only [a, c, false_or] using adv x st incoming h
  bind x st keys incoming h short := by
    have big := usize_big
    obtain ⟨s, -⟩ := holds x st h
    unfold nunatak.keygen.Keygen.bind
    split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
    have one : st.stage = 1 := by scalar_tac
    rw [if_neg (not_not.2 one)]
    step with distinct_spec as ⟨d, hd⟩
    split
    swap
    · rw [if_pos (mt hd.2 ‹_›)]; exact (spec_ok _).2 rfl
    rw [if_neg (not_not.2 (hd.1 ‹_›))]
    obtain ⟨r, e, g⟩ := spec_imp_exists (adv x st incoming h)
    rw [if_neg (by omega)] at g
    rw [e, bind_tc_ok]
    cases r <;> cases eo : step x st (bytes incoming.val) <;> rw [eo] at g <;> try exact g.elim
    swap
    · obtain rfl : _ = _ := g
      simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 rfl
    rename_i y o
    obtain ⟨y, cts⟩ := y
    obtain ⟨h', ec⟩ := g
    obtain ⟨⟨two, me, -, lc⟩, eb⟩ := first _ _ _ _ one eo
    obtain ⟨-, E, jb, -⟩ := holds _ _ h'
    dsimp only at ec E jb h'
    rw [one] at ec
    simp only [branch_ok, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [bang _ rfl] at ha
    have heard (p : Party) : bytes (a.val[p.val]!).val = helloBytes H ((o.2.heard₀ p).getD default) ∧ (a.val[p.val]!).val.length ≤ 4000 := by
      obtain ⟨u, eu, lu, bu⟩ := E.hello p (.inr two)
      have eu : o.2.heard₀ p = some u := eu
      rw [ha, eu]
      refine ⟨bu, ?_⟩
      change (List.length (α := U8) ((y.heard.val[0]!).val[p.val]!).val) ≤ _
      rw [← bytes_length, bu, hello_length lu]
      omega
    step with run_digest_spec R jb keys a short fun j hj => (heard ⟨j, hj⟩).2 as ⟨dg, hdg⟩
    step with head_spec y.party (p := st.me) (E.party.trans (congrArg _ me)) as ⟨v, hv, lv⟩
    have : v.val.length + cts.deref.val.length ≤ Usize.max := by rw [deref_val, ← bytes_length cts.val, ec]; omega
    step as ⟨w, hw⟩
    refine ⟨h', two, ?_, by rw [hw, bytes_append, hv, deref_val, ec]⟩
    rw [hdg, digestOf, ← eb]
    exact congrArg (fun f => H.sha (runInput _ _ f)) (funext fun p => (heard p).1)
  checked y st x₁ x₂ h two := by
    have big := usize_big
    obtain ⟨-, E, -, ⟨len, l, L, n⟩, -⟩ := holds _ st h
    have ne : lower st.me ≠ st.me ∧ higher st.me ≠ st.me := by generalize st.me = p; revert p; decide
    have b₁ := (lower st.me).isLt
    have b₂ := (higher st.me).isLt
    unfold nunatak.keygen.Bound.checked unbound
    step with others_spec _ E.party as ⟨lo, hi, el, eh⟩
    obtain ⟨r, e, g⟩ := spec_imp_exists (names_spec y L E.party lo el (n _ _ ne.1) x₁)
    rw [e, bind_tc_ok]
    cases r <;> cases eo : named (lower st.me) ((lower st.me).val * 1568) (bytes y.digest.val) (bytes x₁.val) <;>
      rw [eo] at g <;> try exact g.elim
    swap
    · obtain rfl : _ = _ := g
      simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 rfl
    obtain ⟨r, e', g'⟩ := spec_imp_exists (names_spec y L E.party hi eh (n _ _ ne.2) x₂)
    simp only [branch_ok, bind_tc_ok, e']
    cases r <;> cases eo' : named (higher st.me) ((higher st.me).val * 1568) (bytes y.digest.val) (bytes x₂.val) <;>
      rw [eo'] at g' <;> try exact g'.elim
    swap
    · obtain rfl : _ = _ := g'
      simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 rfl
    replace g : x₁.val.length = 85 + (lower st.me).val * 1568 := g
    replace g' : x₂.val.length = 85 + (higher st.me).val * 1568 := g'
    simp only [branch_ok, bind_tc_ok, head_len]
    step as ⟨v, hv⟩
    step as ⟨s, hs, ls⟩
    have es : s.val = x₁.val.drop 85 := by simpa using hs
    have lv : v.val.length = 1 := by simp [hv]
    have : v.val.length + s.val.length ≤ Usize.max := by rw [es, List.length_drop]; omega
    step as ⟨v1, hv1⟩
    step as ⟨s1, hs1, ls1⟩
    have es1 : s1.val = x₂.val.drop 85 := by simpa using hs1
    have : v1.val.length + s1.val.length ≤ Usize.max := by
      rw [hv1, List.length_append, es, es1, List.length_drop, List.length_drop]; omega
    step as ⟨v2, hv2⟩
    have ev : bytes v2.deref.val = 2 :: ((bytes x₁.val).drop 85 ++ (bytes x₂.val).drop 85) := by
      rw [deref_val, hv2, hv1, hv, es, es1, bytes_append, bytes_append, bytes_drop, bytes_drop]; rfl
    have := adv y.state st v2.deref h
    rw [if_neg (by omega), ev, two] at this
    exact this
  sid x st h three := by
    obtain ⟨-, -, -, -, e⟩ := holds x st h
    unfold nunatak.keygen.Keygen.impl.sid
    dsimp only
    rw [array_eq, bind_tc_ok, ← e three]
    have zero : x.sid = Array.repeat 64#usize 0#u8 ↔ bytes x.sid.val = List.replicate 64 0 :=
      ⟨fun a => by rw [a]; decide, fun a => Std.Array.ext _ _ (bytes_injective (a.trans (by decide)))⟩
    split
    · rw [if_pos (zero.1 (of_decide_eq_true ‹_›))]; exact (spec_ok _).2 rfl
    · rw [if_neg fun a => ‹¬ _› (decide_eq_true (zero.2 a))]; exact (spec_ok _).2 rfl
theorem bindCalls (own : Bytes) :
    BindCalls H (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles := by
  refine bindCalls_of (own := own) R (by omega) ((calls R).advance own) (fun x st h => ?_) fun x st z o one e => ?_
  · obtain ⟨roles, job, hρ⟩ := h.job
    exact ⟨h.place.2.1, h.early, .inr ⟨roles, st.roles, job, hρ, rfl⟩, ⟨_, 9, job ▸ lengths_generate R.sizes hρ,
      fun i j ne => by simp [messageLength, bodyLength, ne]⟩, fun three => (h.keys three).1⟩
  · have f : First st o := by
      unfold next at e
      cases eo : opened H own st z <;> rw [eo] at e
      · cases e
      rename_i P
      change (match run H own (st.step noExt expandA (inbox H own st P)) with
        | some o => pure o | none => throw (refusal H own st (early H x st) P)) = Except.ok o at e
      split at e
      · cases e; exact first_of one ‹_›
      · cases e
    exact ⟨f, congrArg roleByte f.2.2.1⟩
theorem importBindCalls (own : Bytes) (K : Dealing) :
    BindCalls H (HoldsImport H own K) (fun _ st => importNext H own K st) 4 fun _ => 0 := by
  refine bindCalls_of (own := own) R (by omega) ((imports R).advance own K) (fun x st h => ?_) fun x st z o one e => ⟨?_, rfl⟩
  · exact ⟨h.place.2.2.1, h.early, .inl ⟨h.place.1, rfl⟩, ⟨_, 4, h.place.1 ▸ lengths_import R.sizes,
      fun i j ne => by simp [importLength, ne]⟩, fun three => (h.keys three).1⟩
  · unfold importNext at e
    cases eo : openWith H (fun _ _ _ => []) importLength st z <;> rw [eo] at e
    · cases e
    rename_i P
    change importStep H own K st P = _ at e
    unfold importStep at e
    rw [one] at e
    change (run H own (st.step noExt expandA (inbox H own st P))).elim (Except.error Abort.Malformed) Except.ok = _ at e
    cases er : run H own (st.step noExt expandA (inbox H own st P)) <;> rw [er] at e <;> cases e
    exact first_of one er

end Refine.Nunatak.Keygen
