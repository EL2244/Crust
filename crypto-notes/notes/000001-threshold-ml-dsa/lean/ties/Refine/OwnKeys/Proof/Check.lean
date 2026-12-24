import Refine.OwnKeys.Statement
import Rust.Std.Spec
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]
variable {k : MlKem} {H : Oracles N}

@[step] theorem same_spec (a b : Slice U8) : table.same a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold table.same table.same_loop
  dsimp only
  split
  · rename_i h
    simp only [nums] at h
    exact (WP.spec_ok _).2 (decide_eq_false fun e => h (by rw [e])).symm
  rename_i h
  have hl : a.val.length = b.val.length := by simpa [nums] using h
  have hloop := index_loop (fun x : Span × U8 => table.same_loop.body a b x.1 x.2)
    (fun n d => d = 0#u8 ↔ ∀ j < n, a.val[j]! = b.val[j]!) (fun d => d = 0#u8 ↔ ∀ j < a.val.length, a.val[j]! = b.val[j]!)
    0#usize (Slice.len a) 0#u8 (by simp) (by simp) ?_ ?_
  · step with hloop as ⟨d, hd⟩
    step as ⟨y, hy⟩
    rw [hy, decide_eq_decide, hd]
    refine ⟨fun hj => List.ext_getElem hl fun j h3 h4 => ?_, fun e j _ => by rw [e]⟩
    have := hj j h3
    rwa [getElem!_pos a.val j h3, getElem!_pos b.val j h4] at this
  · intro i it it' d hi e hd
    have hi : i.val < a.val.length := by simpa [nums] using hi
    simp only [table.same_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hu' : u = a.val[i.val]! := by rw [hu]; simp_lists
    have hv' : v = b.val[i.val]! := by rw [hv]; simp_lists
    refine ⟨_, rfl, ?_⟩
    have z : (d ||| (u ^^^ v)) = 0#u8 ↔ d = 0#u8 ∧ u = v := by
      have q : ∀ x y : U8, x = y ↔ x.bv = y.bv := fun x y => ⟨fun h => by rw [h], U8.bv_eq_imp_eq _ _⟩
      rw [q, q d, q u]
      show d.bv ||| (u.bv ^^^ v.bv) = 0#8 ↔ d.bv = 0#8 ∧ u.bv = v.bv
      rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
    rw [z, hd, hu', hv']
    refine ⟨fun h j hj => ?_, fun h => ⟨fun j hj => h j (by omega), h _ (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    exacts [h.1 j c, h.2]
  · intro it it' d e hd
    simp only [table.same_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hd⟩
theorem clear_each {Z : Type} (f : Z → Result Z) (h : ∀ z, ∃ y, f z = ok y) (l : List Z) : ∃ m, zeroize.each f l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x
    obtain ⟨m, hm⟩ := ih
    exact ⟨_, by rw [zeroize.each, hy, hm, bind_tc_ok, bind_tc_ok]⟩
/-- A clearing returns. -/
theorem clear_array {Z : Type} {n : Usize} (i : zeroize.Zeroize Z) (h : ∀ z, ∃ y, i.zeroize z = ok y) (a : Array Z n) :
    ∃ y, Array.Insts.ZeroizeZeroize.zeroize i a = ok y := by
  obtain ⟨m, hm⟩ := clear_each _ h a.val
  exact ⟨_, by rw [Array.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]⟩
theorem clear_vec {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ z, ∃ y, i.zeroize z = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := clear_each _ h v.val
  rw [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]; simp
@[step] theorem clear8 {n : Usize} (a : Array U8 n) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨y, hy⟩ := clear_array (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
  rw [hy]; simp
@[step] theorem clear16 {n : Usize} (a : Array U16 n) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨y, hy⟩ := clear_array (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
  rw [hy]; simp
@[step] theorem clear_vec8 {n : Usize} (v : alloc.vec.Vec (Array U8 n)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (own_key_timelock.Array.Insts.ZeroizeZeroize n (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ :=
  clear_vec _ (clear_array _ fun _ => ⟨_, rfl⟩) v
@[step] theorem clear_vec16 {n : Usize} (v : alloc.vec.Vec (Array U16 n)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (own_key_timelock.Array.Insts.ZeroizeZeroize n (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ :=
  clear_vec _ (clear_array _ fun _ => ⟨_, rfl⟩) v
theorem array_val_inj {T : Type} {n : Usize} (a b : Array T n) : a.val = b.val ↔ a = b :=
  ⟨Aeneas.Std.Array.ext _ _, fun h => by rw [h]⟩
theorem run_spec {T : Type} {m : Result T} {x : T} (h : m = ok x) : m ⦃ y => y = x ⦄ := by rw [h]; simp
theorem passes_spec (tb : table.Table) (i : Usize) (j : Fin N) (r : Array U8 32#usize) (hg : Good N tb)
    (hr : Runs X tb.cx k H) (hi : i.val = j) : table.Table.passes tb i r ⦃ o =>
      o = if Passes k H (model N tb) j r then some (k.keygen (H.seed (tb.salt, j, r))).2 else none ⦄ := by
  unfold table.Table.passes
  have hl : i.val < tb.entry.val.length := by rw [hg.size, hi]; exact j.isLt
  step as ⟨o, ho⟩
  have ho' : o = tb.entry.val[j.val]! := by rw [ho, ← hi]; simp_lists
  have hc : (UScalar.cast .U64 i).val = j := by rw [usize_cast_u64, hi]
  cases o with
  | none =>
    have : ¬ Passes k H (model N tb) j r := by simp [Passes, model, entries, ← ho']
    simp [this]
  | some e =>
    have hp : Passes k H (model N tb) j r ↔ (k.keygen (H.seed (tb.salt, j, r))).1 = e.key ∧ H.announce (j, r) = e.digest := by
      simp only [Passes, model, entries, ← ho', Option.map_some, Option.some.injEq]
      exact ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩, fun h => Prod.ext h.1.symm h.2.symm⟩
    simp only [branch_some, bind_tc_ok, lift]
    have h1 : hash.announce tb.cx (UScalar.cast .U64 i) r ⦃ a => a = H.announce (j, r) ⦄ := run_spec (hr.announce _ j r hc)
    have h2 : hash.seed tb.cx tb.salt (UScalar.cast .U64 i) r ⦃ a => a = H.seed (tb.salt, j, r) ⦄ :=
      run_spec (hr.seed _ _ j r hc)
    step with h1 as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp only [hb, to_slice_val, decide_eq_true_eq, array_val_inj]
    split
    · rename_i h3
      step with h2 as ⟨s, hs⟩
      have h4 : ext.keygen s ⦃ y => y = k.keygen s ⦄ := run_spec (hr.keygen s)
      step with h4 as ⟨ek, dk, hy⟩
      step as ⟨b1, hb1⟩
      simp only [hb1, to_slice_val, decide_eq_true_eq, array_val_inj]
      have e1 : ek = (k.keygen (H.seed (tb.salt, j, r))).1 := by rw [← hs, ← hy]
      have e2 : dk = (k.keygen (H.seed (tb.salt, j, r))).2 := by rw [← hs, ← hy]
      split
      · rename_i h5
        rw [if_pos (hp.2 ⟨e1.symm.trans h5, ha.symm.trans h3⟩), e2]; simp
      · rename_i h5
        rw [if_neg fun h => h5 (e1.trans (hp.1 h).1)]; simp
    · rename_i h3
      rw [if_neg fun h => h3 (ha.trans (hp.1 h).2)]; simp
theorem fields : Fields k H := by
  intro tb i r hg hr
  by_cases hi : i.val < N
  swap
  · have hn : ∀ P : Fin N → Prop, ¬ ∃ j : Fin N, j = i.val ∧ P j := fun P ⟨j, h, _⟩ => hi (h ▸ j.isLt)
    constructor
    · unfold table.Table.check_field
      rw [if_pos (by simp only [nums, hg.size]; omega)]
      simp [hn]
    · unfold table.Table.field
      rw [if_pos (by simp only [nums, hg.size]; omega)]
      exact (WP.spec_ok _).2 fun z => ⟨nofun, fun h => absurd h (hn _)⟩
  have hl : i.val < tb.entry.val.length := by rw [hg.size]; exact hi
  have hone : ∀ P : Fin N → Prop, (∃ j : Fin N, j = i.val ∧ P j) ↔ P ⟨i.val, hi⟩ := fun P =>
    ⟨fun ⟨j, h, p⟩ => by rwa [show (⟨i.val, hi⟩ : Fin N) = j from Fin.ext h.symm], fun p => ⟨_, rfl, p⟩⟩
  have hs : ((model N tb).entry ⟨i.val, hi⟩).isSome = tb.entry.val[i.val]!.isSome := by simp [model, entries]
  refine (fun (h : _) (g : _ → _) => ⟨h, g h⟩) ?_ fun chk => ?_
  · unfold table.Table.check_field
    rw [if_neg (by simp only [nums]; omega)]
    step as ⟨o, ho⟩
    have ho' : o = tb.entry.val[i.val]! := by rw [ho]; simp_lists
    rw [hone, hs, ← ho']
    cases o with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, lift, bind_tc_ok]
      step as ⟨b, hb⟩
      rw [hb, decide_eq_true_iff, to_slice_val, to_slice_val, array_val_inj]; rfl
    | some e =>
      simp only [Option.isSome_some, if_true]
      have := passes_spec tb i ⟨i.val, hi⟩ r hg hr rfl
      step with this as ⟨o1, h1⟩
      rw [h1]; split <;> simp [*]
  · unfold table.Table.field
    rw [if_neg (by simp only [nums]; omega)]
    step as ⟨o, ho⟩
    have ho' : o = tb.entry.val[i.val]! := by rw [ho]; simp_lists
    rw [← ho'] at hs
    cases o with
    | none =>
      refine (WP.spec_ok _).2 fun z => ?_
      rw [hone, if_neg (by simp [hs]), Option.some.injEq, eq_comm]; rfl
    | some e =>
      simp only [hone, hs, Option.isSome_some, if_true] at chk ⊢
      show (do let b1 ← tb.check_field i r; if b1 = true then _ else _) ⦃ _ ⦄
      step with chk as ⟨c, hc⟩
      split
      · rename_i h
        step as ⟨y, hy⟩
        simp [hy, hc.1 h, eq_comm]
      · rename_i h
        exact (WP.spec_ok _).2 fun z => ⟨nofun, fun p => absurd (hc.2 p.1) h⟩
theorem announces : Announces k H := by
  intro cx salt i j r hr hi
  have hc : (UScalar.cast .U64 i).val = j := by rw [usize_cast_u64, hi]
  constructor
  · unfold table.digest_of
    simp only [lift, bind_tc_ok]
    have h1 : hash.announce cx (UScalar.cast .U64 i) r ⦃ a => a = H.announce (j, r) ⦄ := run_spec (hr.announce _ j r hc)
    step with h1 as ⟨a, ha⟩
    step as ⟨y, hy⟩
    exact hy.trans ha
  · unfold table.key_of table.make_key
    simp only [lift, bind_tc_ok]
    have h2 : hash.seed cx salt (UScalar.cast .U64 i) r ⦃ a => a = H.seed (salt, j, r) ⦄ := run_spec (hr.seed _ _ j r hc)
    step with h2 as ⟨s, hs⟩
    have h4 : ext.public_key s ⦃ y => y = (k.keygen s).1 ⦄ := run_spec (hr.key s)
    step with h4 as ⟨ek, hy⟩
    step
    step as ⟨y, e⟩
    rw [e, ← hs, ← hy]
end Refine.OwnKeys
