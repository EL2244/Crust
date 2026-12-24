import Refine.MoulinUnaided.Proof.ToolsCheck
/-! # The MAC check whose commitments come beside other fields -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {n : channel.Channel} {ch : Chan} {L : channel.Landed} {l : Landed}
include w
/-- The opening leaves, and the commitments are kept. -/
theorem open_beside {m : check.MacCheck} (e : m.open = .KeyOpen) {ps : Parties} (hp : ps.Fine) : check.MacCheck.impl.open m L (Std.Array.empty wire.Field).to_slice ⦃ r =>
    owned r.1.data.val = [bytes m.opening.val] ∧ r.2 = { m with commitments := some L } ⦄ := by
  have := usize_big
  simp only [check.MacCheck.impl.open, plumb, to_vec_eq]
  refine spec_bind (check_fields w hp (a := "key-open") (by rw [e]; rfl) (by rw [e]; nofun)).2 fun f _ => ?_
  refine spec_bind (extend_spec' _ field_clone _ _ (by simp [listed_val]; omega)) fun v hv => ?_
  have hv : v.val = [f] := by simpa [listed_val, show (Std.Array.empty wire.Field).val = [] from rfl] using hv
  exact spec_bind (with_first_spec w _ _) fun r hr => spec.ret ⟨by rw [hr.2, listed_val, hv]; simp [owned, vec_mk], rfl⟩
/-- check_settle, where the commitments came with further fields. -/
theorem settle_beside {m : check.MacCheck} {k : Checking} {l₀ L₀ s more₀ more} (hn : ChannelIs n ch) (old : ch.party → ch.place < ch.parties.signers.length)
    (h1 : titleOf m.open = ascii k.title) (h2 : ∀ n, m.open ≠ .Toss n) (h4 : k.rnd.isSome = ch.party) (e₀ : m.commitments = some L₀)
    (h₀ : Heard ch (echo s [.bytes 81] .signers .signers :: more₀) L₀ l₀) (hl : Heard ch (echo k.title [.bytes 64] .signers .signers :: more) L l) :
    check.MacCheck.settle m n L ⦃ r => Ends (fun _ _ => True) r.1 (k.settle calls ch.sid l₀ l) ⦄ := by
  have := usize_big
  obtain ⟨hL₀, ⟨p₀, formed₀⟩, f₀⟩ := h₀
  obtain ⟨hL, ⟨p₁, formed⟩, f₁⟩ := hl
  simp only [check.MacCheck.settle, e₀, asks, plumb, hn.party]
  cases hp : ch.party
  · rw [Checking.settle, if_pos (show k.rnd = none by simpa [hp] using h4), if_neg Bool.false_ne_true]
    exact spec.ret trivial
  rw [Checking.settle, if_neg (show ¬ k.rnd = none from fun z => by simp [z, hp] at h4), if_pos rfl]
  have read (a en) : ch.party → (echo a en .signers .signers).ReadBy ch.parties ch.place :=
    fun _ => .inl (by simpa [Parties.IsNew] using old hp)
  have g₀ : l₀.fields[0]? = some (echo s [.bytes 81] .signers .signers) := by rw [f₀]; rfl
  have g₁ : l.fields[0]? = some (echo k.title [.bytes 64] .signers .signers) := by rw [f₁]; rfl
  have c₀ := (formed₀ 0 _ g₀).1 (read _ _)
  have c₁ := (formed 0 _ g₁).1 (read _ _)
  have one : (0#usize).val < L.fields.val.length := by rw [hL.fields.size, f₁]; simp
  have side : sideOf (L.fields.val[(0#usize).val]!).from = .signers := by
    have := hL.fields.get one
    rw [getElem!_pos L.fields.val _ one]; exact (congrArg Field.src this).trans (by simp [f₁, echo])
  simp only [channel.Landed.senders, vec_at _ one, plumb]
  refine spec_bind (size_spec ⟨hL.parties.trans p₁, hn.fine⟩ _) fun N hN => ?_
  have hN : N.val = ch.parties.signers.length := by rw [hN, side]; simp [Parties.places]
  have few := hn.fine.1
  let σ := k.share calls ch.sid l₀ l
  let I (j : ℕ) (y : Bool × alloc.vec.Vec U64) := (y.1 = true ↔ ∀ p < j, (σ p).isSome) ∧ ∃ sh : List Fp, Holding y.2.val sh ∧
    sh.length = 3 * j ∧ (y.1 = true → ∀ p < j, ∀ a : Fin 3, sh.getD (3 * p + a) 0 = coords ((σ p).getD 0) a)
  refine spec_bind (Pₘ := I N.val) ?_ ?_
  · refine index_loop _ I _ _ N _ (by simp) ⟨by simp, [], rfl, rfl, by simp⟩ ?_ ?_
    · rintro j it it' ⟨b, v⟩ hj e ⟨i1, sh, i2, i3, i4⟩
      have mem : j.val ∈ ch.parties.places .signers := by simpa [Parties.places, ← hN] using hj
      simp only [check.MacCheck.settle_loop0.body, e, plumb, tests_val]
      refine spec_bind (entry_spec w hL₀ (i := 0#usize) g₀ trivial (p₀ ▸ c₀.1) (p₀ ▸ mem)) fun y hy => ?_
      refine spec_bind (entry_spec w hL (i := 0#usize) g₁ trivial (p₁ ▸ c₁.1) (p₁ ▸ mem)) fun o ho => ?_
      have ly : y.val.length = 81 := by
        have := entry_length g₀ trivial (p₀ ▸ c₀) (p₀ ▸ mem)
        rw [echo_common] at this
        exact (show _ = (l₀.entry 0 j).length by simpa using congrArg List.length hy).trans this
      refine spec_bind (open_spec (n := { n with is_party := true }) (fun i z => absurd z (h2 i)) hn.are
        (j := j) (by simp [Parties.places] at mem ⊢; omega) y o (k := 17#usize) (by simp) ly) ?_
      rintro ⟨x, holds⟩ ⟨lx, hx⟩
      have lx : x.val.length = 17 := lx
      have hσ : σ j = if holds = true ∧ Fits [.mod P 3] (bytes x.val) then
          some (coords.symm fun a => (readMod P (bytes x.val)).getD a 0) else none := by
        simp only [σ, Checking.share, p₁]
        rw [hy, ho, hn.sid, h1] at hx
        erw [hx]
        cases holds <;> simp
      simp only [plumb]
      refine spec_bind (Pₘ := fun d => d = true ↔ holds = true ∧ Fits [.mod P 3] (bytes x.val)) ?_ fun d hd => ?_
      · cases holds
        · exact spec.ret (by simp)
        · rw [if_pos rfl, show mac.KEYS = 3#usize by unfold mac.KEYS; rfl]
          refine spec_bind (vector_values _) fun u hu => spec_mono (fits_spec
            (by simpa [formsOf, hu] using (((sane_small (n := 3) (by norm_num)).2.len (n := 0) (by norm_num)).2.2 w).1)
            (by simp [formsOf, hu, len, Form.len, Form.mod, bitsOf_P]; omega) _) fun d hd => by simpa [formsOf, hu] using hd
      have lv : v.val.length = sh.length := i2.length
      have lr : (readMod P (bytes x.val)).length = 3 := by simp [readMod, unpack, lx, bitsOf_P]
      refine spec_bind (read_into_p x.deref i2 (by simp [lx]; omega) (by simp [lx]; omega)) fun v' hv' =>
        spec.ret ⟨_, rfl, ?_, _, vec_deref x ▸ hv', by simp [i3, lr]; omega, fun z p hp' a => ?_⟩
      · rw [Nat.forall_lt_succ_right, ← i1, hσ, Bool.and_eq_true, hd]; simp
      · obtain ⟨z1, z2⟩ : b = true ∧ d = true := by simpa using z
        by_cases q : p = j.val
        · rw [q, hσ, if_pos (hd.1 z2), ← i3, List.getD_append_right _ _ _ _ (by omega)]; simp
        · rw [List.getD_append _ _ _ _ (by omega)]; exact i4 z1 p (by omega) a
    · intro it it' y e hy
      simp only [check.MacCheck.settle_loop0.body, e, plumb]
      exact spec.ret ⟨_, rfl, hy⟩
  rintro ⟨b, v⟩ ⟨i1, sh, i2, i3, i4⟩
  have all : (∀ x ∈ (l.parties.places .signers).map σ, x.isSome) ↔ b = true := by simp [i1, p₁, Parties.places, hN]
  simp only [plumb]
  rw [check_iff all]
  cases b
  · simp [check_eq, branch_err, residual_err, Ends, err_bind]
  simp only [check_eq, if_true, branch_ok, plumb, ok_bind]
  have lv := i2.length
  refine spec_bind (Pₘ := fun t => ∀ a < 3, Word t.val[a]! (∑ i ∈ Finset.range (3 * N.val), if i % 3 = a then sh.getD i 0 else 0)) ?_
    fun t ht => ?_
  · refine index_loop _ (fun j (t : Array U64 3#usize) => ∀ a < 3,
      Word t.val[a]! (∑ i ∈ Finset.range j, if i % 3 = a then sh.getD i 0 else 0)) _ _ _ _ (by simp) (fun a ha => ?_) ?_ ?_
    · interval_cases a <;> exact fp_zero
    · intro j it it' t hj e ht
      have hj : j.val < v.val.length := by simpa using hj
      simp only [check.MacCheck.settle_loop1.body, e, plumb, show mac.KEYS = 3#usize by unfold mac.KEYS; rfl, vec_at v hj]
      step as ⟨r, er⟩
      refine spec_bind (Array.index_usize_spec t r (by simp; omega)) fun u eu => ?_
      rw [← getElem!_pos t.val] at eu
      refine spec_bind (fp_add (eu ▸ ht r (by omega)) (i2.word hj)) fun u' hu => ?_
      step as ⟨r', er'⟩
      refine spec_bind (Array.update_spec t r' u' (by simp; omega)) fun t' et => spec.ret ⟨_, rfl, fun a ha => ?_⟩
      rw [Finset.sum_range_succ, et]
      by_cases z : j.val % 3 = a
      · rw [if_pos z, ← z, ← er]; simpa [er', er, show j.val % 3 < 3 by omega] using hu
      · rw [if_neg z, add_zero]
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show r'.val ≠ a by omega)] using ht a ha
    · intro it it' t e ht
      simp only [check.MacCheck.settle_loop1.body, e, plumb]
      exact spec.ret ⟨_, rfl, by simpa [lv, i3] using ht⟩
  have zero : (((l.parties.places .signers).map σ).map (·.getD 0)).sum = 0 ↔ ∀ a < 3, t.val[a]! = moulin_core.field.Fp.ZERO := by
    have sum : (((l.parties.places .signers).map σ).map (·.getD 0)).sum = ∑ p ∈ Finset.range N.val, (σ p).getD 0 := by
      rw [p₁, Parties.places, ← hN, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; rfl
    have lane (a : Fin 3) : t.val[a.val]! = moulin_core.field.Fp.ZERO ↔ coords (∑ p ∈ Finset.range N.val, (σ p).getD 0) a = 0 := by
      have := ht a a.isLt
      rw [sum_lane _ _ a.isLt, Finset.sum_congr rfl fun p hp => i4 rfl p (Finset.mem_range.1 hp) a] at this
      rw [map_sum, Finset.sum_apply, UScalar.eq_equiv, this, show moulin_core.field.Fp.ZERO.val = (0 : Fp).val from fp_zero]
      exact (ZMod.val_injective _).eq_iff
    rw [sum, ← coords.map_eq_zero_iff, funext_iff]
    exact ⟨fun z a ha => (lane ⟨a, ha⟩).2 (z _), fun z a => (lane a).1 (z a a.isLt)⟩
  have at' (a : Usize) (ha : a.val < 3) : t.index_usize a = ok t.val[a.val]! := by
    obtain ⟨u, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec t a (by simpa using ha))
    rw [e, getElem!_pos]
  rw [check_iff (zero.trans decide_eq_true_iff.symm)]
  simp (disch := decide) only [at', plumb, moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq, Nat.forall_lt_succ_right]
  simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl]
  generalize t.val[0]! = t0, t.val[1]! = t1, t.val[2]! = t2
  by_cases a : t0 = moulin_core.field.Fp.ZERO <;> by_cases b : t1 = moulin_core.field.Fp.ZERO <;>
    by_cases c : t2 = moulin_core.field.Fp.ZERO <;> simp [a, b, c, Ends]
end Refine.MoulinUnaided.Wire
