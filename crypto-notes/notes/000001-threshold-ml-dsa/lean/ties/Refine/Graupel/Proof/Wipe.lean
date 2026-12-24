import Refine.Graupel.Proof.Signer
/-! # Wiping an attempt that the model no longer keeps -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)

theorem each_ok {Z : Type} (inst : zeroize.DefaultIsZeroes Z) (d : Z) (h : inst.coredefaultDefaultInst.default = .ok d) :
    ∀ l : List Z, ∃ m, zeroize.each (zeroize.Zeroize.Blanket.zeroize inst) l = .ok m
  | [] => ⟨_, rfl⟩
  | x :: l => by
    obtain ⟨m, hm⟩ := each_ok inst d h l
    exact ⟨⟨d :: m.val, by simp [m.property]⟩, by simp [zeroize.each, zeroize.Zeroize.Blanket.zeroize, h, hm]⟩

theorem vec_zeroize_u64 (v : alloc.vec.Vec U64) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v = .ok (alloc.vec.Vec.new U64) := by
  obtain ⟨m, hm⟩ := each_ok U64.Insts.ZeroizeDefaultIsZeroes 0#u64 rfl v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

theorem vec_zeroize_u8 (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v = .ok (alloc.vec.Vec.new U8) := by
  obtain ⟨m, hm⟩ := each_ok U8.Insts.ZeroizeDefaultIsZeroes 0#u8 rfl v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

theorem vec_zeroize_u32 (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v = .ok (alloc.vec.Vec.new U32) := by
  obtain ⟨m, hm⟩ := each_ok U32.Insts.ZeroizeDefaultIsZeroes 0#u32 rfl v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

theorem each_zero : ∀ l : List U8, zeroize.each (zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes) l =
    .ok ⟨List.replicate l.length 0#u8, by simp⟩
  | [] => rfl
  | x :: l => by
    have h : zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes x = .ok 0#u8 := rfl
    rw [zeroize.each, each_zero l, h]
    simp only [bind_tc_ok, List.length_cons, List.replicate_succ]

theorem array_zeroize_u8 {N : Usize} (a : Std.Array U8 N) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a = .ok (Std.Array.repeat N 0#u8) := by
  simp only [Array.Insts.ZeroizeZeroize.zeroize, each_zero, bind_tc_ok]
  exact congrArg _ (Aeneas.Std.Array.ext _ _ (by simp))

theorem weighted_erase (x : sharing.Weighted) :
    sharing.Weighted.erase x = .ok { x with slots := ⟨alloc.vec.Vec.new U32⟩ } := by
  simp only [sharing.Weighted.erase, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vec_zeroize_u32, bind_tc_ok,
    Std.uncurry_apply_pair]

theorem pads_erase (x : pads.Pads) : pads.Pads.erase x = .ok { x with keys := ⟨alloc.vec.Vec.new U8⟩ } := by
  simp only [pads.Pads.erase, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vec_zeroize_u8, bind_tc_ok,
    Std.uncurry_apply_pair]

/-- At the end of a session the batch is erased exactly when no attempt is left. -/
theorem rest_spec (b : party.Batch C.Eng C.Blk C.Att) {string : Seed} {t : Task} {view : Digest} {bodies : Bodies}
    {kept : ByAttempt (Kept C.E)} (h : C.HoldsBatch b string t view bodies kept)
    (hc : C.Cleared b.own.val t kept fun _ => False) :
    party.Batch.rest C.I b ⦃ b' => b'.id = b.id ∧ C.Ready b' (some (.ready t view bodies kept)) ⦄ := by
  unfold party.Batch.rest
  step with spent_holds C b h as ⟨y, hy⟩
  split
  · simp only [party.Signer.erase, weighted_erase, pads_erase, array_zeroize_u8,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, string, b, h, hc, by rw [if_pos (hy.1 ‹_›)]; rfl⟩
  · exact (spec_ok _).2 ⟨rfl, string, b, h, hc, by rw [if_neg (mt hy.2 ‹_›)]⟩

/-- Wiping attempt i changes its entry alone, and keeps the batch's relation while the model keeps nothing of it. -/
@[step] theorem wipe_spec (b : party.Batch C.Eng C.Blk C.Att) (i : Usize) (hi : i.val < b.own.length) :
    party.Batch.wipe C.I b i ⦃ b' => b'.signer = b.signer ∧ b'.offsets = b.offsets ∧ b'.id = b.id ∧ b'.view = b.view ∧
      b'.«public» = b.«public» ∧ b'.used = b.used ∧ b'.own.length = b.own.length ∧
      ∀ j, j ≠ i.val → b'.own.val[j]? = b.own.val[j]? ⦄ := by
  unfold party.Batch.wipe
  step*
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vec_zeroize_u64, vec_zeroize_u8] at *
  simp only [bind_tc_ok] at *
  step*
  all_goals subst_vars
  all_goals simp only [alloc.vec.Vec.set, alloc.vec.Vec.length] at *
  all_goals simp_all

/-- Wiping attempt i empties its nonce share and its opener. -/
theorem wipe_empties (b : party.Batch C.Eng C.Blk C.Att) (i : Usize) (hi : i.val < b.own.length) :
    party.Batch.wipe C.I b i ⦃ b' => ∃ o ∈ b'.own.val[i.val]?, o.y.val.val = [] ∧ o.opener.val.val = [] ⦄ := by
  unfold party.Batch.wipe
  step*
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vec_zeroize_u64, vec_zeroize_u8] at *
  simp only [bind_tc_ok] at *
  step*
  all_goals subst_vars
  all_goals simp only [alloc.vec.Vec.set, alloc.vec.Vec.length] at *
  all_goals simp_all

theorem Setting.Cleared.mono {C : Setting} {own : List (party.Own C.Eng C.Blk C.Att)} {t : Task} {kept : ByAttempt (Kept C.E)}
    {busy busy' : Attempt → Prop} (h : C.Cleared own t kept busy) (e : ∀ a, busy a → busy' a) : C.Cleared own t kept busy' :=
  fun a ht hk hb => h a ht hk (mt (e a) hb)
theorem Setting.Cleared.wipe {C : Setting} {own own' : List (party.Own C.Eng C.Blk C.Att)} {t : Task}
    {kept : ByAttempt (Kept C.E)} {busy busy' : Attempt → Prop} {a : Attempt} (h : C.Cleared own t kept busy)
    (frame : ∀ j, j ≠ a.val → own'[j]? = own[j]?) (empty : ∃ o ∈ own'[a.val]?, o.y.val.val = [] ∧ o.opener.val.val = [])
    (e : ∀ a', busy a' → busy' a' ∨ a' = a) : C.Cleared own' t kept busy' := fun a' ht hk hb => by
  by_cases ea : a' = a
  · exact ea ▸ empty
  · rw [frame _ fun f => ea (Fin.ext f)]
    exact h a' ht hk fun f => (e a' f).elim hb ea

theorem Setting.HoldsOwn.frame {C : Setting} {own own' : List (party.Own C.Eng C.Blk C.Att)} {string : Seed} {a : Attempt} {k : Kept C.E}
    (h : C.HoldsOwn own string a k) (e : own'[a.val]? = own[a.val]?) : C.HoldsOwn own' string a k := by
  unfold Setting.HoldsOwn at *; rwa [e]
theorem Setting.HoldsBatch.wipe {i : ℕ} {b b' : party.Batch C.Eng C.Blk C.Att} {string : Seed} {t : Task} {view : Digest}
    {bodies : Bodies} {kept : ByAttempt (Kept C.E)} (h : C.HoldsBatch b string t view bodies kept)
    (e : b'.signer = b.signer ∧ b'.offsets = b.offsets ∧ b'.id = b.id ∧ b'.view = b.view ∧
      b'.«public» = b.«public» ∧ b'.used = b.used ∧ b'.own.length = b.own.length ∧
      ∀ j, j ≠ i → b'.own.val[j]? = b.own.val[j]?) (hk : ∀ a : Attempt, a.val = i → kept a = none) :
    C.HoldsBatch b' string t view bodies kept := by
  obtain ⟨hs, ho, hv, hsh, hl, hu, hk', hp, hpub⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  refine ⟨e1 ▸ hs, e2 ▸ ho, e4 ▸ hv, hsh, by simpa [alloc.vec.Vec.length, e7] using hl, e6 ▸ hu,
    fun a v hv' => ⟨(hk' a v hv').1, (hk' a v hv').2.frame (e8 _ fun h => by simp [hk a h] at hv')⟩, e5 ▸ hp, e5 ▸ hpub⟩

end Refine.Graupel
