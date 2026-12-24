import Refine.FrazilRobust.Proof.Party.Values
/-! # Seals, the batch in work and the parts of a letter -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parties
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.party (Party Approval)
open Refine.FrazilRobust.Proof.Lists

variable {P : Party} {A : Option Approval} {M : Memory}
theorem same_after (h : IsParty P A M) (f : FitMemory M) {r x} (e : Matches (bytes ·.val = ·) r x) : After P A (r, P) (x, M) := ⟨e, h, f, up_of rfl⟩
theorem signer_after (h : IsParty P A M) (f : FitMemory M) (s) {r x} (e : Matches (bytes ·.val = ·) r x) :
    After P A (r, { P with holder := { P.holder with signer := s } }) (x, { M with holder.signer := s }) := by
  have := update h { P.holder with signer := s } P.salt P.ahead P.stock h.lists (fields h).2.2.2.1.symm
  refine ⟨e, ?_, ?_, up_of rfl⟩
  · rwa [← (fields h).1, ← (fields h).2.1, ← (fields h).2.2.1] at this ⊢
  · exact ⟨⟨⟨f.holder.1.holds, f.holder.1.layer, f.holder.1.table⟩, f.holder.2⟩, fun a ea => let b := f.work a ea
      ⟨b.shelf, b.source, b.nonces, b.kits, b.audited, b.stage⟩, f.lists, f.apart⟩
theorem matches_map (r : Res (alloc.vec.Vec U8)) : Matches (bytes ·.val = ·) r ((toExcept r).map (bytes ·.val)) := by cases r <;> rfl

variable [X : Ext]
theorem signing_spec (W : Words64) (h : IsParty P A M) (f : FitMemory M) (v : alloc.vec.Vec U8) (hv : v.val.length < 2 ^ 51)
    (sign : seed_engine.firm.claims.Signer → Result (alloc.vec.Vec U8 × seed_engine.firm.claims.Signer)) : Follows (do
      let (signature, s) ← sign P.holder.signer
      let out ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v signature.deref
      ok (core.result.Result.Ok out, { P with holder := { P.holder with signer := s } })) (After P A) (signing (bytes v.val) sign) M := by
  have := umax W
  unfold signing
  refine .get (.ask fun ⟨x, s⟩ e => .demand fun c => .becomes (.pure ?_))
  exact ok_step ((fields h).1 ▸ e) (spec_bind (extend_spec _ _ (by simp at c ⊢; omega)) fun o eo => (spec_ok _).2 (signer_after h f s (by simp [Matches, eo])))
theorem seal_spec' {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (b : Slice U8) :
    Follows (Party.seal P b) (After P A) (sealing aes (bytes b.val)) M := by
  have W := hX.words
  have f1 := (fields h).1
  have stop (e : Abort) : (ok (.Err e, P) : Result (Res (alloc.vec.Vec U8) × Party)) ⦃ y => After P A y (.error e, M) ⦄ := (spec_ok _).2 (same_after h f rfl)
  unfold Party.seal sealing
  refine .get fun x e => num_step W b _ _ rfl (by simp) (by simp) (fun c _ => ?_) fun c k _ ek _ => ok_step rfl ?_
  · rw [List.eq_nil_of_length_eq_zero (show b.val.length = 0 by simpa using c)] at e
    cases ok_inj e; exact ok_step rfl (ok_step (residual_eq _ _) (stop _))
  have c : 0 < b.val.length := by simp at c; omega
  obtain ⟨s, es, ev⟩ := spec_imp_exists (slice_tail b 1#usize c)
  have et : (bytes b.val).tail = bytes s.val := by rw [ev, bytes_drop]; simp
  have eh : (bytes b.val).head?.map Fin.val = some k.val := by
    erw [ek, number_one b c, byteIn_at b c, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using c)]; simp [bytes]
  simp only [eh, et, f1] at e
  simp only [es, bind_tc_ok]
  refine ite_spec (fun k0 => ?_) fun k0 => ite_spec (fun k1 => ?_) fun k1 => ite_spec (fun k2 => ?_) fun k2 => ?_
  · subst k0
    unfold Party.seal_values
    refine Follows.step (((letters_holds W).2.1 s).2 3#usize (by simp)) (fun r hr => .clear (fun l el => ?_) fun a ea => ?_) x e
    swap; · cases matches_err' (ea ▸ hr); exact ok_step rfl (ok_step (residual_eq _ _) (stop _))
    obtain ⟨v, rfl, rfl⟩ := matches_ok' (el ▸ hr)
    have lv : v.val.length = 3 := by simpa [owned] using splitUp_length (orElse_ok el)
    have run := values_on_spec hX h f v.deref (by simp [lv]) (by simp [lv])
    rw [deref_val] at run
    simp only [branch_ok, bind_tc_ok, Party.group, group_eq, owned_at v.val (show 0 < _ by omega), owned_at v.val (show 2 < _ by omega), slice_of,
      show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v 2#usize = ok v.val[2] from index_eq v 2#usize (by simp [lv]),
      show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v 0#usize = ok v.val[0] from index_eq v 0#usize (by simp [lv])]
    refine .inside (fun y u => .step (run _ u) fun r q => ?_) fun a u => spec_bind (run _ u) fun r q => by
      cases matches_err' q.1; exact ok_step rfl (ok_step (residual_eq _ _) (stop _))
    obtain ⟨w, rfl, rfl⟩ := matches_ok' q.1
    simp only [branch_ok, bind_tc_ok, slice_of]
    refine .call (fun rings u => .call (fun ⟨p, sm⟩ u' => ?_) fun a u' => ok_step u (ok_step rfl (ok_step u' (ok_step rfl (ok_step (residual_eq _ _) (stop _))))))
      fun a u => ok_step u (ok_step rfl (ok_step (residual_eq _ _) (stop _)))
    simp only [u, u', bind_tc_ok, branch_ok, uncurry_apply_pair]
    exact signing_spec W h f w (by simpa using q.2 _ rfl) _
  · subst k1
    obtain ⟨⟨r, sg⟩, u, rfl⟩ := thenMap_ok e
    rw [sliceOf_bytes] at u
    exact ok_step u ((spec_ok _).2 (f1 ▸ signer_after h f sg (matches_map r)))
  · subst k2
    unfold Party.seal_pair
    have run := pair_on_spec hX P (f1 ▸ f.holder.1) s
    refine ok_step rfl (Follows.inside (fun y u => .step (run _ u) fun r q => ?_) (fun a u => spec_bind (run _ u) fun r q => by
      cases matches_err' q; exact ok_step rfl (ok_step (residual_eq _ _) (stop _))) x e)
    obtain ⟨⟨on, out⟩, rfl, q1, q2, q3⟩ := matches_ok' q
    rw [← q2] at q3
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, ← show bytes on.val = y.1 from q1, ← show bytes out.val = y.2 from q2, digestOf_bytes, slice_of]
    exact signing_spec W h f out (by simpa using q3) _
  · have : k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 2 := by scalar_tac
    split at e <;> first | (rename_i q; exact absurd (Option.some.inj q) (by omega)) | skip
    cases ok_inj e; exact stop _

/-- A step on the batch in work. -/
theorem on_work {α : Type} {aes} (h : IsParty P A M) (f : FitMemory M) {a} (ea : P.ahead = some a) (x : Acts Bench α) {r} (e : (onWork x).run M = .ok r) :
    ∃ y b, x.run ⟨a, P.holder, P.stock.val⟩ = .ok (y, b) ∧ r.1 = y ∧ FitBench ⟨a, P.holder, P.stock.val⟩ ∧ ∀ (st : stock.Stock), st.val = b.shelf → FitBench b →
      b.holder = { P.holder with signer := b.holder.signer, crew := b.holder.crew } →
      (b.shelf = P.stock.val ∨ (∃ v r, (stepped aes v).run ⟨a, P.holder, P.stock.val⟩ = .ok (r, b)) ∨ ∃ v r, (takes v).run ⟨a, P.holder, P.stock.val⟩ = .ok (r, b)) →
      IsParty { P with holder := b.holder, ahead := some b.work, stock := st } A r.2 ∧ FitMemory r.2 := by
  obtain ⟨f1, f2, f3, f4, -⟩ := fields h
  rw [ea] at f3
  change (match M.work with | none => _ | some A => _) = _ at e
  rw [f3, f1, f4] at e
  obtain ⟨⟨y, b⟩, u, rfl⟩ := thenMap_ok e
  refine ⟨y, b, u, rfl, f1 ▸ f4 ▸ f.work a f3, fun st es fb hb hs => ⟨?_, Fits.work_fit f f3 fb (f1 ▸ hb) (f1 ▸ f4 ▸ hs)⟩⟩
  have := update h b.holder P.salt (some b.work) st h.lists es
  rwa [← f2] at this ⊢
theorem no_work {α : Type} (h : IsParty P A M) (ea : P.ahead = none) (x : Acts Bench α) {r} (e : (onWork x).run M = .ok r) : r = (.error .Order, M) := by
  change (match M.work with | none => _ | some A => _) = _ at e
  rw [(fields h).2.2.1, ea] at e
  exact (ok_inj e).symm
theorem prepare_spec {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (b : Slice U8) :
    Follows (Party.prepare P 2#u8 b) (After P A) (onWork (stepped aes b)) M ∧ Follows (Party.prepare P 3#u8 b) (After P A) (onWork (summing aes (bytes b.val))) M ∧
    Follows (Party.prepare P 4#u8 b) (After P A) (onWork (keying aes (bytes b.val))) M ∧ Follows (Party.prepare P 20#u8 b) (After P A) (onWork (asking b)) M ∧
    Follows (Party.prepare P letter.ACCOUNT b) (After P A) (onWork (accounting aes (bytes b.val))) M := by
  have hh : FitHolder P.holder := (fields h).1 ▸ f.holder.1
  unfold Party.prepare
  rcases ea : P.ahead with _ | a
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact fun r e => no_work h ea _ e ▸ (spec_ok _).2 (same_after h f rfl)
  have audit := audits_holds aes hX P.holder a P.stock b hh
  refine ⟨fun r e => ?_, fun r e => ?_, fun r e => ?_, fun r e => ?_, fun r e => ?_⟩ <;> obtain ⟨y, t, u, ey, fb, fin⟩ := on_work (aes := aes) h f ea _ e
  · refine spec_bind ((((prepares_holds aes hX).2 _ hh).2 a P.stock fb).2 b _ u) fun ⟨z, a', h', s'⟩ ⟨q, q1, q2, q3, q4, q5⟩ => (spec_ok _).2 ?_
    cases (q1 : a' = _); cases (q2 : h' = _)
    have := fin s' q3 q4 q5 (.inr (.inl ⟨_, _, u⟩))
    exact ⟨ey ▸ q, this.1, this.2, up_of rfl⟩
  · refine spec_bind ((audit fb).1 _ u) fun ⟨z, a'⟩ ⟨q, q1, q2, _⟩ => (spec_ok _).2 ?_
    cases (q1 : _ = t)
    have := fin P.stock rfl q2 rfl (.inl rfl)
    exact ⟨ey ▸ q, this.1, this.2, up_of rfl⟩
  · refine spec_bind ((audit fb).2.1 _ u) fun ⟨z, a'⟩ ⟨q, q1, q2, _⟩ => (spec_ok _).2 ?_
    cases (q1 : _ = t)
    have := fin P.stock rfl q2 rfl (.inl rfl)
    exact ⟨ey ▸ q, this.1, this.2, up_of rfl⟩
  · refine spec_bind ((audit fb).2.2.2.2 _ u) fun ⟨z, a', h'⟩ ⟨q, q1, q2, q3⟩ => (spec_ok _).2 ?_
    cases (q1 : _ = t)
    have := fin P.stock rfl q2 (by dsimp only at q3 ⊢; rw [q3]) (.inl rfl)
    exact ⟨ey ▸ q, this.1, this.2, up_of rfl⟩
  · simp only [letter.ACCOUNT]
    refine spec_bind ((audit fb).2.2.2.1 _ u) fun ⟨z, a', h'⟩ ⟨q, q1, q2, q3⟩ => (spec_ok _).2 ?_
    cases (q1 : _ = t)
    have := fin P.stock rfl q2 (by dsimp only at q3 ⊢; rw [q3]) (.inl rfl)
    exact ⟨ey ▸ q, this.1, this.2, up_of rfl⟩
theorem abandon_all (h : IsParty P A M) : Party.abandon P core.num.U64.MAX ⦃ P' => IsParty P' A M.abandon ∧ P'.used = P.used ⦄ :=
  spec_mono (abandon_spec h _) fun _ u => by
    rwa [if_neg (by rw [← (List.cons.inj h.used).1]; have := P.used.batches.hBounds; simp [core.num.U64.MAX, U64.rMax] at this ⊢; omega)] at u
theorem commitments_spec {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (b : Slice U8) : Follows (Party.commitments P b) (After P A) (do
    inside (test M.work.isSome .Order)
    let x ← caught (onWork (takes (bytes b.val)))
    modify Memory.abandon
    (fun _ => []) <$> inside (plainly x)) M := by
  unfold Party.commitments
  rw [(fields h).2.2.1]
  rcases ea : P.ahead with _ | a
  · exact .test nofun fun _ => (spec_ok _).2 (same_after h f rfl)
  refine .test (fun _ => .bind (fun x t e => ?_) fun _ _ e => by obtain ⟨_, -, ⟨⟩⟩ := thenMap_ok e) fun c => absurd rfl c
  obtain ⟨r, e', ⟨⟩⟩ := thenMap_ok e
  obtain ⟨y, t, u, ey, fb, fin⟩ := on_work (aes := aes) h f ea _ e'
  refine .step ((audits_holds aes hX P.holder a P.stock b ((fields h).1 ▸ f.holder.1) fb).2.2.1 _ u) fun ⟨z, a', s'⟩ ⟨q, q1, q2, _⟩ => .modify ?_
  cases (q1 : _ = t)
  have := fin s' rfl q2 rfl (.inr (.inr ⟨_, _, u⟩))
  refine .step (abandon_all this.1) fun Q w => .map (.clear (fun _ c => .pure ?_) fun _ c => ?_) <;> rw [ey] at c <;> rw [c] at q
  · obtain ⟨_, rfl, -⟩ := matches_ok' q
    exact ok_step rfl ((spec_ok _).2 ⟨rfl, w.1, Fits.abandon_fit this.2, up_of w.2⟩)
  · cases matches_err' q
    exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, w.1, Fits.abandon_fit this.2, up_of w.2⟩))

end Refine.FrazilRobust.Proof.Parties
