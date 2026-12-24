import Refine.Nunatak.Proof.Keygen.Finish
import Refine.Nunatak.Proof.Keygen.Start
/-! # round and finish of an import -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)


variable {H : Hashes} {own : Bytes} {K : Dealing} {x : nunatak.keygen.Keygen} {st : State H}
theorem HoldsImport.early (h : HoldsImport H own K x st) : Early H own x st :=
  ⟨h.place.2.1, h.seeds.1, h.seeds.2, h.hello, h.cts, h.secrets, h.unused⟩
theorem HoldsImport.keyed (h : HoldsImport H own K x st) (three : 3 ≤ st.stage) : Keyed H x st :=
  ⟨h.place.2.1, (h.keys three).1, (h.keys three).2⟩
/-- The public key and t₀ name t. -/
theorem key_inj {ρ : Rho} {t t' : Vec 6 Fq} (a : (PK.of (ρ, expandA ρ) t).encode = (PK.of (ρ, expandA ρ) t').encode)
    (b : modq (low t) = modq (low t')) : t = t' := by
  have k := (whole_dealing ⟨ρ, t, 0⟩).2
  have k' := (whole_dealing ⟨ρ, t', 0⟩).2
  exact k.symm.trans ((congrArg₂ wholeOf a b).trans k')
theorem last_import : nunatak.keygen.last_step .Import = ok 4#usize := rfl
variable [nunatak.Ext] (R : Runs H)
include R
theorem import_receive (h : HoldsImport H own K x st) (incoming : Slice U8) : nunatak.keygen.Keygen.receive x incoming ⦃ r x' =>
    Gives r (openWith H (fun _ _ _ => []) importLength st (bytes incoming.val)) fun parts P => x' = x ∧
      ∀ i ≠ st.me, bytes (parts.val[i.val]!).val = P i ∧ (1 ≤ st.stage → (P i).length = importBody (st.stage - 1) i st.me) ⦄ := by
  obtain ⟨job, me, step, four⟩ := h.place
  have L : Lengths x.job importLength 4 := job ▸ lengths_import R.sizes
  have fit : Fitted x (fun _ _ _ => []) importLength st := fun three i => by
    rw [job]
    refine ⟨False.elim, fun pos => ⟨?_, ?_, nofun, fun _ => by simp [Signs, finalIdx]⟩⟩
    · rintro rfl; simp [importLength] at pos
    · rw [importLength_eq] at pos ⊢; split at pos <;> split <;> omega
  refine spec_mono (receive_gen (C := ⟨fun _ _ _ => [], importLength, st, bytes incoming.val⟩) R L rfl me step (by dsimp only; omega)
    h.keyed fit) ?_
  rintro ⟨r, x'⟩ g
  change Gives r (openWith H (fun _ _ _ => []) importLength st (bytes incoming.val)) _ at g
  change Gives r (openWith H (fun _ _ _ => []) importLength st (bytes incoming.val)) _
  cases r <;> cases e : openWith H (fun _ _ _ => []) importLength st (bytes incoming.val) <;> rw [e] at g <;> try exact g
  obtain ⟨a, b, c⟩ := g
  refine ⟨?_, fun i _ => ⟨(a i).1, fun one => (a i).2.trans ?_⟩⟩
  · have : x'.held = x.held := by
      refine Std.Array.ext _ _ (List.ext_getElem (by simp) fun n h₁ h₂ => Std.Array.ext _ _ (bytes_injective ?_))
      have hn : n < 3 := by simpa using h₁
      have := c ⟨n, hn⟩
      rw [job, if_neg (·.2)] at this
      rw [bang h₁ rfl, bang h₂ rfl]; exact this
    rw [← b, ← this]
  · simp only [Cut.n, importLength_eq]
    split_ifs <;> omega
theorem import_act (h : HoldsImport H own K x st) (three : st.stage ≤ 3) (parts : Std.Array (alloc.vec.Vec U8) 3#usize)
    (P : Party → Bytes) (hP : ∀ i ≠ st.me, bytes (parts.val[i.val]!).val = P i ∧
      (1 ≤ st.stage → (P i).length = importBody (st.stage - 1) i st.me)) :
    nunatak.keygen.Keygen.act x parts ⦃ r y => Gives r (importStep H own K st P) fun out o => y.step = x.step ∧
      o.2.stage = st.stage + 1 ∧ (∀ n : Usize, n.val = st.stage + 1 → HoldsImport H own K { y with step := n } o.2) ∧
      Outs H o.2 st.stage out o.1 ∧ (2 ≤ st.stage → ∀ j, ∀ m ∈ o.1 j, headBytes H m = []) ⦄ := by
  obtain ⟨job, me, step, -⟩ := h.place
  obtain ⟨n₁, n₂, -⟩ := succ_ne st.me
  have outs {st' : State H} (e : st'.me = st.me) {r} (two : 2 ≤ r) {out : Std.Array (alloc.vec.Vec U8) 3#usize} (f : Party → Body field)
      (ho : ∀ j : Party, bytes (out.val[j.val]!).val = if j = st.me then [] else bodyBytes (f j)) :
      Outs H st' r out (fun j => if j = st.me then none else some (.body (none, none) (f j))) ∧
      ∀ j, ∀ m ∈ (if j = st.me then none else some (.body (none, none) (f j)) : Option (Msg field (kem H))), headBytes H m = [] := by
    refine ⟨⟨if_pos e, fun j => ⟨?_, fun _ m a => ?_⟩⟩, fun j m a => ?_⟩
    · rw [ho, if_neg (by omega : ¬ r < 2)]; dsimp only; split <;> rfl
    · dsimp only at a; split at a <;> cases a; exact bodyBytes_small _
    · split at a <;> cases a; rfl
  rcases Nat.lt_or_ge st.stage 2 with one | two
  · have es : importStep H own K st P =
        (run H own (st.step noExt expandA (inbox H own st P))).elim (.error .Malformed) .ok := by
      unfold importStep
      obtain z | z : st.stage = 0 ∨ st.stage = 1 := by omega
      all_goals rw [z]; rfl
    rw [es]
    refine spec_mono (first_rounds R h.early step (by omega) parts P fun z i ne => ⟨(hP i ne).1, ?_⟩) fun ⟨r, y⟩ g => ?_
    · rw [(hP i ne).2 (by omega), z]; simp [importBody, ne]
    revert g
    cases run H own (st.step noExt expandA (inbox H own st P)) <;> intro g
    · obtain rfl : r = _ := g
      rfl
    obtain ⟨out, rfl, e, a, b, -, -, E, O⟩ := g
    refine ⟨by rw [e], a, fun n hn => ⟨⟨by rw [e]; exact job, E.party, hn.trans a.symm, by omega⟩, ⟨E.seed, E.nonce⟩, E.hello, E.cts,
      E.secrets, E.unused, fun _ => by omega, by rw [e, b]; exact h.pieces, by rw [e]; exact h.key, ?_⟩, O, fun _ => by omega⟩
    have := h.t
    rw [if_neg (by omega)] at this ⊢
    rw [e]; exact this
  obtain z | z : st.stage = 2 ∨ st.stage = 3 := by omega
  · let st₃ : State H := { st with stage := 3, sid := sidOf st P 0, keys := keysOf own st P (sidOf st P 0) }
    have es : importStep H own K st P = .ok (fun j => if j = st.me then none else
        some (.body (none, none) (.t (tOpen H st₃ (tOf (expandA K.rho) (K.piece j)) j))), st₃) := by
      have (j : Party) : run H own (st₃.tOpening K.ext (expandA K.rho) j) =
          some (tOpen H st₃ (tOf (expandA K.rho) (K.piece j)) j) := run_tOpening rfl
      unfold importStep
      rw [z]
      exact congrArg (fun f => Except.ok (f, st₃)) (funext fun j => if_congr Iff.rfl rfl
        (congrArg (fun o : Option _ => some (Msg.body (none, none) (.t (o.getD (.inr 0))))) (this j)))
    obtain ⟨⟨r, y⟩, e, rfl, ey, sid, keys⟩ := spec_imp_exists (decapsulate_spec R h.early z parts P (fun i ne => ⟨(hP i ne).1, by
      rw [(hP i ne).2 (by omega), z]; simp [importBody, ne]⟩) (.inl ⟨job, rfl⟩))
    have K₃ : Keyed H y st₃ := ⟨by rw [ey]; exact me, sid, keys⟩
    obtain ⟨⟨out, y'⟩, e', ⟨t, rfl, ht⟩, ho⟩ := spec_imp_exists (t_openings_spec R K₃ (ρ := K.rho) (by rw [ey]; exact h.key.1)
      (S := K.piece) (by rw [ey]; exact h.pieces))
    rw [es]
    unfold nunatak.keygen.Keygen.act
    rw [show x.step.val = 2 by omega, job]
    show (nunatak.keygen.Keygen.decapsulate x parts >>= _) ⦃ _ ⦄
    rw [e]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, e']
    obtain ⟨O, heads⟩ := outs (st' := st₃) rfl two (fun j => .t (tOpen H st₃ (tOf (expandA K.rho) (K.piece j)) j)) ho
    refine (spec_ok _).2 ⟨by rw [ey], by rw [z], fun n hn => ⟨⟨by rw [ey]; exact job, K₃.party, by rw [hn, z], show 3 ≤ 4 by omega⟩,
      by rw [ey]; exact h.seeds, fun _ a => by simp [st₃] at a, nofun, nofun, ?_, fun _ => ⟨sid, keys⟩, by rw [ey]; exact h.pieces,
      by rw [ey]; exact h.key, ht⟩, O, fun _ => heads⟩
    exact (keys st.me).trans (by rw [keysOf, if_pos rfl, str32_zero])
  · obtain ⟨i1, h1, e1⟩ := succ_eq (β := core.result.Result (Std.Array (alloc.vec.Vec U8) 3#usize) Abort × nunatak.keygen.Keygen)
      me 1#usize 1 rfl
    obtain ⟨i2, h2, e2⟩ := succ_eq (β := core.result.Result (Std.Array (alloc.vec.Vec U8) 3#usize) Abort × nunatak.keygen.Keygen)
      me 2#usize 2 rfl
    have K₃ := h.keyed (by omega)
    have own_t := h.t
    rw [if_pos z] at own_t
    obtain ⟨p1, l1⟩ := hP _ n₁
    obtain ⟨p2, -⟩ := hP _ n₂
    have low_ : x.t0.val.length = 1536 := h.key.2.2.length
    obtain ⟨⟨r, y⟩, e, g⟩ := spec_imp_exists (take_t_spec R K₃ h.key.1 own_t (parts.val[i1.val]!).deref (parts.val[i2.val]!).deref
      (by rw [deref_val, h1, ← bytes_length, p1, l1 (by omega), z]; simp [importBody, n₁, openedT]) fun _ => low_)
    unfold nunatak.keygen.Keygen.act
    rw [show x.step.val = 3 by omega, job]
    show (x.party + 1#usize >>= _) ⦃ _ ⦄
    rw [e1, read3 _ (party_lt h1), bind_tc_ok, e2, read3 _ (party_lt h2), bind_tc_ok]
    show (nunatak.keygen.Keygen.take_t x _ _ >>= _) ⦃ _ ⦄
    rw [e]
    simp only [deref_val, h1, h2, p1, p2, uncurry', uncurry_apply_pair] at g
    unfold importStep
    rw [z]
    simp only [bind_tc_ok, uncurry_apply_pair]
    unfold openKey at g
    split at g
    · rename_i c
      rw [g, if_pos c]
      simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 rfl
    rename_i c
    rw [if_neg c]
    revert g
    cases unpackQ (6 * 256) (P (st.me + 1)) 0 <;> intro g
    · obtain rfl : r = _ := g
      simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 rfl
    rename_i v
    have sum : v + tOf (expandA K.rho) (K.piece (st.me + 1)) + tOf (expandA K.rho) (K.piece (st.me + 2)) =
      tOf (expandA K.rho) (K.piece (st.me + 1)) + tOf (expandA K.rho) (K.piece (st.me + 2)) + v := by abel
    dsimp only at g ⊢
    rw [sum]
    generalize tOf (expandA K.rho) (K.piece (st.me + 1)) + tOf (expandA K.rho) (K.piece (st.me + 2)) + v = t at g ⊢
    by_cases same : t = K.t
    swap
    · rw [if_pos ⟨job, fun a => same (key_inj (a.1.symm.trans h.key.2.1) ((below_inj a.2 h.key.2.2).1 rfl))⟩] at g
      rw [g, if_pos same]
      simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 rfl
    subst same
    rw [if_neg fun a => a.2 h.key.2] at g
    obtain ⟨rfl, t, pk, t0, rfl, ht, hpk, ht0⟩ := g
    rw [if_neg (not_not.2 rfl)]
    have K' : Keyed H { x with t := t, pk := pk, t0 := t0 } st := ⟨K₃.party, K₃.sid, K₃.keys⟩
    obtain ⟨out, e', ho⟩ := spec_imp_exists (echo_spec R K' (ρ := K.rho) h.key.1 (S := K.piece) h.pieces ht)
    simp only [branch_ok, bind_tc_ok, e']
    obtain ⟨O, heads⟩ := outs (st' := { st with stage := 4 }) rfl (by omega : 2 ≤ 3)
      (fun j => .echo (echoOf K st st.me j) (sealOf K st j)) ho
    exact (spec_ok _).2 ⟨rfl, rfl, fun n hn => ⟨⟨job, me, hn, le_rfl⟩, h.seeds, fun _ a => by simp at a, nofun, nofun, h.unused,
      fun _ => h.keys (by omega), h.pieces, ⟨h.key.1, hpk, ht0⟩, ht⟩, O, fun _ => heads⟩
theorem imports_advance (own K x st) (incoming : Slice U8) (h : HoldsImport H own K x st) :
    nunatak.keygen.Keygen.advance x incoming ⦃ r =>
      Gives r (if st.stage = 4 then .error .Order else importNext H own K st (bytes incoming.val)) fun y z =>
        HoldsImport H own K y.1 z.2 ∧ bytes y.2.val = sealed H z.2 st.stage z.1 ⦄ := by
  have big := usize_big
  obtain ⟨job, -, step, four⟩ := h.place
  unfold nunatak.keygen.Keygen.advance
  rw [job, last_import, bind_tc_ok]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  have three : st.stage ≤ 3 := by scalar_tac
  rw [if_neg (by omega), importNext]
  obtain ⟨⟨r, x'⟩, e, g⟩ := spec_imp_exists (import_receive R h incoming)
  rw [e, bind_tc_ok]
  change Gives r _ _ at g
  cases r <;> cases eo : openWith H (fun _ _ _ => []) importLength st (bytes incoming.val) <;> rw [eo] at g <;> try exact g.elim
  swap
  · obtain rfl : _ = _ := g
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rename_i parts P
  obtain ⟨rfl, hP⟩ := g
  obtain ⟨⟨out, y⟩, ea, ga⟩ := spec_imp_exists (import_act R h three parts P hP)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ea]
  refine spec_bind (wipe_spec _) fun _ _ => ?_
  change _ ⦃ r => Gives r (importStep H own K st P) _ ⦄
  change Gives out _ _ at ga
  cases out <;> cases es : importStep H own K st P <;> rw [es] at ga <;> try exact ga.elim
  swap
  · obtain rfl : _ = _ := ga
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rename_i out o
  obtain ⟨ys, a, A, O, heads⟩ := ga
  have ys : y.step.val = st.stage := by rw [ys, step]
  have h' := A ⟨BitVec.ofNat _ (st.stage + 1)⟩ (usize_mk_val _ (by omega))
  have job' : y.job = .Import := h'.place.1
  simp only [branch_ok, bind_tc_ok]
  have sd := send_gen (x := y) R h'.place.2.1 (fun two => by have K := h'.keyed (by omega); exact ⟨K.party, K.sid, K.keys⟩) (by omega)
    (ys ▸ O) fun two j m e => by rw [heads (by omega) j m e, rawPre, job']; exact ⟨by simp [Signs, finalIdx], nofun⟩
  step with sd as ⟨reply, _, hr⟩
  step as ⟨n, hn⟩
  exact ⟨A n (by omega), ys ▸ hr⟩
theorem imports_finish (own K x st) (incoming : Slice U8) (h : HoldsImport H own K x st) :
    nunatak.keygen.Keygen.finish x incoming ⦃ r =>
      Gives r (if st.stage = 4 then importNext H own K st (bytes incoming.val) else .error .Order) fun y z =>
        ∃ sh ∈ z.2.kept, IsShare H y z.2 sh ⦄ := by
  obtain ⟨job, -, step, -⟩ := h.place
  unfold nunatak.keygen.Keygen.finish
  rw [job, last_import, bind_tc_ok]
  split
  · rename_i ne
    have : st.stage ≠ 4 := fun e => by simp [usize_ext, step, e] at ne
    rw [if_neg this]; exact (spec_ok _).2 rfl
  rename_i last
  have four : st.stage = 4 := by simpa [usize_ext, step] using last
  rw [if_pos four, importNext]
  obtain ⟨⟨r, x'⟩, e, g⟩ := spec_imp_exists (import_receive R h incoming)
  rw [e, bind_tc_ok]
  change Gives r _ _ at g
  cases r <;> cases eo : openWith H (fun _ _ _ => []) importLength st (bytes incoming.val) <;> rw [eo] at g <;> try exact g.elim
  swap
  · obtain rfl : _ = _ := g
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rename_i parts P
  obtain ⟨rfl, hP⟩ := g
  have len (i) (ne : i ≠ st.me) : (P i).length = 128 := by rw [(hP i ne).2 (by omega), four]; simp [importBody, ne]
  have ht := h.t
  rw [if_neg (by omega)] at ht
  have K₄ := h.keyed (by omega)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (keep_spec R K₄ h.key.1 ht h.pieces parts P fun i ne => ⟨(hP i ne).1, len i ne⟩) fun r g => ?_
  refine spec_bind (wipe_spec _) fun _ _ => (spec_ok _).2 ?_
  change Gives r (importStep H own K st P) _
  unfold importStep
  rw [four]
  change Gives r (if ∃ j ≠ st.me, read64 (P j) ≠ echoFrom H st K.rho K.t K.piece j then _ else
    if (P (st.me + 1)).drop 64 ≠ (P (st.me + 2)).drop 64 then _ else _) _
  split at g
  · rw [g, if_pos ‹_›]; rfl
  rw [if_neg ‹_›]
  split at g
  · rw [g, if_pos ‹_›]; rfl
  rw [if_neg ‹_›]
  obtain ⟨y, rfl, a1, a2, a3, a4, a5, a6⟩ := g
  refine ⟨_, rfl, by rw [a1]; exact K₄.party, fun p => by rw [a2]; exact K₄.keys p, fun p ne => ?_, (if_pos rfl).mp (a6 st.me),
    ⟨rfl, by rw [a3]; exact h.key.2.1, by rw [a4]; exact h.key.2.2⟩, _, _, rfl, ?_⟩
  · have := (if_neg ne).mp (a6 p)
    exact ⟨by simpa only [Function.update_of_ne (show p ≠ st.me from ne)] using this.1, this.2⟩
  · rw [a5, str64_read64' (by simp [len _ (succ_ne st.me).1])]

end Refine.Nunatak.Keygen
