import Refine.Rime87.Proof.Forms
/-! # The first calls of other forms, and the two guards of stuck.rs -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Sess
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

/-- What the tests of these forms read of a row of another form. -/
structure Apart (row : params.Row) : Prop where
  (clear : ∃ f, params.Row.form row = ok f ∧ f ≠ .Clear) (shaped : params.Suite.shaped row.suite = ok false)
  (level : Is87 row.level) (bases : row.bases.val = []) (n : row.n.val ≤ 16)
omit X in
theorem after_of {α β : Type} {x : Result (Res β)} {Q : β → Prop} (h : x ⦃ r => ∀ v, r = .Ok v → Q v ⦄)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α)}
    (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) (k : ∀ v, Q v → f (.Continue v) ⦃ r => r = .Err .Refused ⦄) :
    x ⦃ r => (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ After r ⦄ ⦄ := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists h
  rw [e, spec_ok, bind_tc_ok]
  cases r with
  | Ok v => exact try_ok _ _ (spec_mono (k v (hr v rfl)) fun _ u => ⟨_, u, rfl⟩)
  | Err w => exact try_err _ _ (by rw [hf]; exact (spec_ok _).2 rfl)
omit X in
theorem form_differs {f y : params.Form} (h : f ≠ y) : core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm f y = ok true :=
  ne_of_eq (c := false) _ ((form_eq _ _).trans (congrArg ok (decide_eq_false h)))
theorem clear_of {y : group.Group} (h : Apart y.row) (d) : halves.ClearGroup.of y d = ok (.Err .Refused) := by
  obtain ⟨f, e, n⟩ := h.clear
  unfold halves.ClearGroup.of
  simp only [e, form_differs n, bind_tc_ok, if_true]
theorem others_of (s d b) (hg : group.group d b ⦃ r => ∀ y, r = .Ok y → Apart y.row ⦄)
    (hs : session.Signer.recover s d b ⦃ r => ∀ x, r = .Ok x → Apart x.g.row ⦄) :
    group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧ session.Signer.recover s d b ⦃ r =>
      clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
  have := big
  refine ⟨by unfold halves.ClearGroup.new; exact after_of hg residual fun y h => by simp only [clear_of h]; exact (spec_ok _).2 rfl, ?_⟩
  have a : session.Signer.recover s d b ⦃ r => clear.ClearSigner.recover s d b ⦃ After r ⦄ ⦄ := by
    unfold clear.ClearSigner.recover
    refine after_of hs residual fun x h => ?_
    step as ⟨a, ha⟩
    have ha : a.val = 2 ^ 32 := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have hc : c.val = 2 ^ 28 := by scalar_tac
    have := Refine.Gauss.new_spec (b, 1#u64) (c, 1#u64) x.g.row.level.l x.g.row.level.k
    rw [h.level.l', h.level.k, show b.val = 2 ^ 32 - 16 by omega, hc] at this
    refine spec_bind (this (by decide +kernel : Refine.Gauss.Fits (2 ^ 32 - 16, 1) (2 ^ 28, 1) 7 8)) fun _ _ => ?_
    rw [clear_of h, bind_tc_ok]
    exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 rfl)
  have a' : session.Signer.recover s d b ⦃ r => shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
    unfold shaped.ShapedSigner.recover
    exact after_of hs residual fun x h => by simp only [h.shaped, bind_tc_ok, Bool.false_eq_true, if_false]; exact (spec_ok _).2 rfl
  obtain ⟨r, e, h1⟩ := spec_imp_exists a
  rw [e, spec_ok] at a' ⊢
  exact ⟨h1, a'⟩
theorem batch_refuses {y : group.Group} (h : Apart y.row) (s v salts) : batch.Batch.begin y s v salts ⦃ r => Refuses r .refused ⦄ := by
  have := h.n
  unfold batch.Batch.begin
  refine spec_bind (members_spec s) fun _ _ => spec_bind (size_spec s) fun _ _ => spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => ?_
  · simp only [lift, bind_tc_ok]; split <;> step*
  step as ⟨e, he⟩
  rw [if_pos (by simpa [h.bases] using he)]
  exact (spec_ok _).2 ⟨_, rfl, rfl⟩
omit X in
theorem zeroed (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  have each (l : List U8) : zeroize.each (zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes) l ⦃ _ => True ⦄ := by
    induction l with
    | nil => simp [zeroize.each]
    | cons a l ih =>
      obtain ⟨r, e, -⟩ := spec_imp_exists ih
      simp [zeroize.each, e, zeroize.Zeroize.Blanket.zeroize, U8.Insts.ZeroizeDefaultIsZeroes]
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (each _) fun _ _ => (spec_ok _).2 trivial
theorem stuck_spec : Stuck := fun b made => by
  unfold stuck.unless_stuck
  cases made with
  | Err e => exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (by rw [if_neg fun ⟨_, u, _⟩ => by cases u]))
  | Ok z =>
    obtain ⟨s, t, v⟩ := z
    refine try_ok _ _ ?_
    refine spec_ite (fun c1 => spec_ite (fun c2 => ?_) fun c2 => (spec_ok _).2 ?_) fun c1 => (spec_ok _).2 ?_
    rotate_left
    · rw [if_neg fun ⟨_, u, _, w, _⟩ => by cases u; exact c2 (by scalar_tac)]
    · rw [if_neg fun ⟨_, u, w, _⟩ => c1 (by scalar_tac)]
    step as ⟨h, h1, _⟩
    step as ⟨i, hi⟩
    step as ⟨w, h2, _⟩
    refine spec_bind (same_spec _ _) fun e he => spec_bind (ct.open_spec _ _) fun e' he' => ?_
    have iff : e' = true ↔ b.val.take 64 = v.val.drop (v.length - 64) := by
      rw [he', he, decide_eq_true_iff, h1, h2, hi]; simp [List.slice]
    refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ?_
    · refine spec_bind (zeroed v) fun _ _ => (spec_ok _).2 ?_
      rw [if_pos ⟨_, rfl, by scalar_tac, by scalar_tac, iff.1 d⟩]; exact ⟨_, rfl, rfl⟩
    · rw [if_neg fun ⟨_, u, _, _, w⟩ => by cases u; exact d (iff.2 w)]
theorem hedged_spec (hX : Computes φ O) {x : session.Signer} {f} (e : params.Row.form x.g.row = ok f) (n : f ≠ .Open ∧ f ≠ .Clear)
    {F : Prop} (o : session.Offer) (ho : session.Signer.owns x o.owner ⦃ r => r = true ↔ ¬ F ⦄) (b fresh) :
    stuck.Signer.hedged x o b fresh ⦃ r => if b.length < 96 then Refuses r .malformed else
      if F ∨ b.val.take 64 ≠ o.hd.val then Refuses r .refused else Gives r fun m =>
      bytes m.val = (bytes b.val).take 64 ++ first (O.shake256 (frame "rime/keygen/hedge"
        [(key x.seed).bytes, ((bytes b.val).drop 64).take 32, (key fresh).bytes])) 32 ++ (bytes b.val).drop 96 ⦄ := by
  have := big
  unfold stuck.Signer.hedged
  simp only [e, form_eq, n.1, n.2, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, lift]
  refine spec_ite (fun c => (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; exact ⟨_, rfl, rfl⟩)) fun c => ?_
  have l : ¬ b.length < 96 := by scalar_tac
  simp only [if_neg l]
  refine spec_bind ho fun w hw => spec_ite (fun own => ?_) fun d => (spec_ok _).2 (by
    rw [if_pos (.inl (not_not.1 (mt hw.2 d)))]; exact ⟨_, rfl, rfl⟩)
  step as ⟨s0, hs0, _⟩
  refine spec_bind (same_spec _ _) fun q hq => ?_
  rw [hs0, to_slice_val] at hq
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by
    rw [if_pos (.inr fun c => d (hq.trans (decide_eq_true c)))]; exact ⟨_, rfl, rfl⟩)
  have fit : ¬ (F ∨ b.val.take 64 ≠ o.hd.val) := not_or.2 ⟨hw.1 own, not_not.2 (of_decide_eq_true (hq.symm.trans d))⟩
  refine spec_bind (hk_frame "hedge" _ (by decide) (by decide)) fun f ⟨a, l'⟩ => ?_
  refine spec_bind ((spec_ok (Array.to_slice x.seed)).2 rfl) ?_
  rintro _ rfl
  refine spec_bind (part_frame a _ (by simp; scalar_tac)) fun f ⟨a0, l0⟩ => ?_
  simp only [Slice.length, to_slice_val, List.Vector.length_val] at l0
  step as ⟨s, hs, ls⟩
  refine spec_bind (part_frame a0 _ (by scalar_tac)) fun f ⟨a1, l1⟩ => spec_bind (part_frame a1 _ (by simp; scalar_tac)) fun f ⟨a2, _⟩ => ?_
  refine spec_bind (public_frame hX a2 _) fun salt es => spec_bind (to_vec_spec _) fun v hv => ?_
  step as ⟨u, back, h1, h2⟩
  step as ⟨w, hw⟩
  rw [if_neg fit]
  refine ⟨_, rfl, ?_⟩
  have lb : 96 ≤ b.val.length := by simpa using l
  rw [hs, List.slice, bytes_take, bytes_drop, to_slice_val, to_slice_val, ← key_bytes fresh, ← key_bytes x.seed] at es
  show bytes (back w).val = _
  rw [‹∀ s2, back s2 = _›, hw, to_slice_val, ← show bytes salt.val = first (O.shake256 (frame "rime/keygen/hedge"
    [(key x.seed).bytes, ((bytes b.val).drop 64).take 32, (key fresh).bytes])) 32 from es, ← bytes_take, ← bytes_drop, ← bytes_append, ← bytes_append]
  refine congrArg bytes ?_
  have hv' : v.slice.val = b.val := hv
  simp [alloc.vec.Vec.setSlice!, List.setSlice!, hv', Nat.min_eq_left (show 32 ≤ b.val.length - 64 by omega), List.take_of_length_le]
end Rime.Mldsa87.MaskedForm.Tie.Sess
