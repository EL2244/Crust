import Refine.Freshet.Proof.Setting
import Refine.Freshet.Proof.Label
/-! # table.rs: numbers and terms -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (bytes_get bytes_cut cut_length cut_get sidx vidx srange vrange sfrom sto vext aext dext vpush slice_eq_cut)
open Refine.Nilas (branch_ok branch_err residual_eq)

theorem pk_len : nilas.suite.PK_LEN = 1952#usize := by unfold nilas.suite.PK_LEN; rfl
theorem put_array {n : Usize} (v : alloc.vec.Vec U8) (a : Std.Array U8 n) (h : v.val.length + n.val ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v a.to_slice ⦃ r =>
      bytes r.val = bytes v.val ++ bytes a.val ∧ r.val.length = v.val.length + n.val ⦄ := aext n.val v a h
theorem part {T : Type} (v : Slice T) (a b : Usize) (n : ℕ) (h1 : b.val = a.val + n) (h2 : b.val ≤ v.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ v ⦃ r => r.val = cut v.val a.val n ∧ r.val.length = n ⦄ :=
  srange v a b n h1 h2
theorem usize_cast (y : U64) (n : Usize) (h : y.val ≤ n.val) : (UScalar.cast .Usize y).val = y.val :=
  (UScalar.cast_val_eq .Usize y).trans (Nat.mod_eq_of_lt (lt_of_le_of_lt h n.bv.isLt))
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (!decide (a.val = b.val)) := ne_of_eq _ (slice_eq a b)
theorem be_mod (n k : ℕ) : be n (k % 256 ^ n) = be n k := by rw [be, be, Refine.RangeKeys.le_mod]
theorem cut_succ {α : Type} [Inhabited α] (l : List α) (a k : ℕ) (h : a + k < l.length) : cut l a (k + 1) = cut l a k ++ [l[a + k]!] := by
  rw [cut, cut, List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h, getElem!_pos l _ h]; rfl
theorem numberAt_succ (b : Bytes) (a k : ℕ) (h : a + k < b.length) :
    numberAt b a (k + 1) = numberAt b a k * 256 + b[a + k]!.val := by
  rw [numberAt, numberAt, cut_succ b a k h, List.reverse_concat, number_cons]; ring

@[step] theorem number_spec (b : Slice U8) (a n : Usize) (h : a.val + n.val ≤ b.val.length) (hn : n.val ≤ 8) :
    table.number b a n ⦃ r => r.val = numberAt (bytes b.val) a.val n.val ⦄ := by
  have hb : b.val.length ≤ Usize.max := b.property
  unfold table.number table.number_loop
  refine index_loop _ (fun k (y : U64) => y.val = numberAt (bytes b.val) a.val k) _ 0#usize n 0#u64 (by simp)
    (by simp [numberAt, cut, number]) ?_ ?_
  · intro i it it' y hi e hy
    unfold table.number_loop.body
    simp only [e, bind_tc_ok]
    have hl := numberAt_lt (bytes b.val) a.val i.val
    have h7 : 256 ^ i.val ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    step with sidx as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [numberAt_succ _ _ _ (by simp; omega), ← hy, bytes_get, byte_val, ← hj, ← hc]
    have eu : u.val = y.val * 2 ^ 8 := by
      rw [hu, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [U64.size, U64.numBits]; simp; omega)]
    have ed : d.val = c.val := by rw [hd]; simp
    have lc : c.val < 2 ^ 8 := by scalar_tac
    rw [hz, UScalar.val_or, eu, ed, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt lc, Nat.mul_comm]
  · intro it it' y e hy
    unfold table.number_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

@[step] theorem count_spec (_hw : Wide) (h : SettingIs x s) (first : U64) (views span : Usize) : table.Terms.count x first views span ⦃ r =>
    Gives id (·.val) (fun _ => True) r (keyCount s first.val views.val span.val) ⦄ := by
  have big := usize_big
  have hs := h.span
  have h1024 : s.span ≤ 1024 := h.ok.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold table.Terms.count keyCount
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inl (by scalar_tac))))
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inr (.inl (by scalar_tac)))))
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inr (.inr (.inl (by scalar_tac))))))
  step as ⟨i1, hi1⟩
  have e1 : i1.val = views.val := by rw [hi1, usize_cast_u64]
  have e2 : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
  step as ⟨i2, hi2⟩
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inr (.inr (.inr (by scalar_tac))))))
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  refine ⟨?_, trivial⟩
  rw [if_neg (by scalar_tac), ← hi3, ← hi4, ← hi5]

theorem keyCount_ok {a v n k : ℕ} (h : keyCount s a v n = .ok k) :
    1 ≤ v ∧ 1 ≤ n ∧ n ≤ s.span ∧ v ≤ 16 * n ∧ k = (v + n - 1) / n ∧ 1 ≤ k ∧ k ≤ 16 := by
  unfold keyCount at h
  split at h
  · cases h
  · obtain rfl := Except.ok.inj h
    have hn : 0 < n := by omega
    refine ⟨by omega, by omega, by omega, by omega, rfl, (Nat.le_div_iff_mul_le hn).2 (by omega), ?_⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).2 (by omega))
/-- The numbers of terms that a reader gives. -/
theorem Spec.Terms.Ok.sizes {τ : Terms} (h : τ.Ok s) (hs : s.Ok) : 1 ≤ τ.views ∧ 1 ≤ τ.span ∧ τ.span ≤ 1024 ∧ τ.views ≤ 16384 ∧
    1 ≤ τ.count ∧ τ.count ≤ 16 ∧ ∀ p < τ.views, p / τ.span < τ.count := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := keyCount_ok h.2.2.1
  have h1024 : s.span ≤ 1024 := hs.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨a1, a2, by omega, by omega, a6, a7, fun p hp => ?_⟩
  rw [a5, show τ.views + τ.span - 1 = τ.views - 1 + τ.span by omega, Nat.add_div_right _ a2]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

@[step] theorem terms_encode_spec (hw : Wide) (τ : table.Terms) (h : Short τ.note.val) (h' : Short τ.keys.val) :
    τ.encode ⦃ r => bytes r.val = (termsOf τ).bytes ∧ r.val.length = 15 + τ.note.val.length + τ.keys.val.length ⦄ := by
  have w := max_eq hw
  unfold Short at h h'
  unfold table.Terms.encode
  simp only [lift, bind_tc_ok]
  step with vpush as ⟨o, ho, lo⟩
  step with dext as ⟨o1, ho1, lo1⟩
  step with put_array as ⟨o2, ho2, lo2⟩
  step with put_array as ⟨o3, ho3, lo3⟩
  step with put_array as ⟨o4, ho4, lo4⟩
  step with dext as ⟨o5, ho5, lo5⟩
  have c4 : (UScalar.cast .U32 τ.views).val = τ.views.val % 256 ^ 4 := by simp
  have c2 : (UScalar.cast .U16 τ.span).val = τ.span.val % 256 ^ 2 := by simp
  refine ⟨?_, by simp at lo; omega⟩
  rw [ho5, ho4, ho3, ho2, ho1, ho, u64_to_be, u32_to_be, u16_to_be, c4, c2, be_mod, be_mod]
  rw [Refine.RangeKeys.new_val, List.nil_append, bytes_cons, bytes_nil, byte_cast]
  simp [Terms.bytes, termsOf]

theorem ok_bind {α β : Type} (a : α) (f : α → Except Spec.Abort β) : (Except.ok a >>= f) = f a := rfl
@[step] theorem terms_decode_spec (hw : Wide) (h : SettingIs x s) (b : Slice U8) (a : Usize) (hb : Short b.val) :
    table.Terms.decode x b a ⦃ r => Gives id (fun y => (termsOf y.1, y.2.val))
      (fun y => (termsOf y.1).Ok s ∧ a.val < y.2.val ∧ y.2.val ≤ b.val.length) r (readTerms s (bytes b.val) a.val) ⦄ := by
  have w := max_eq hw
  unfold Short at hb
  unfold table.Terms.decode readTerms
  rw [pk_len, bytes_length, bytes_get, byte_val]
  dsimp only
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  have la : a.val < b.val.length := by scalar_tac
  simp only [Refine.RangeKeys.sget b rfl la, bind_tc_ok]
  generalize b.val[a.val]! = c
  have lc : c.val < 256 := by scalar_tac
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inl (by rw [‹c = _›]; rfl))))
  have c0 : 1 ≤ c.val := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨i5, hi5⟩
  have e5 : i5.val = c.val := by rw [hi5]; simp
  step as ⟨i6, hi6⟩
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inr (by scalar_tac))))
  have l1 : a.val + 15 + c.val ≤ b.val.length := by scalar_tac
  rw [if_neg (by
    rintro (u | u | u)
    · omega
    · have := congrArg Fin.val u; simp at this; omega
    · omega)]
  step as ⟨i7, hi7⟩
  step as ⟨i9, hi9⟩
  have e9 : i9.val = c.val := by rw [hi9]; simp
  step as ⟨p, hp⟩
  step as ⟨fst, hfst⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨views, hviews⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨span, hspan⟩
  step as ⟨i14, hi14⟩
  have ev : views.val = i11.val := by rw [hviews]; scalar_tac
  have es : span.val = i13.val := by rw [hspan]; scalar_tac
  step with count_spec hw h as ⟨r, hr⟩
  rw [show a.val + 1 + c.val = p.val by omega, ← hi10, ← hi12, ← hi14, ← hfst, ← hi11, ← hi13, ← ev, ← es]
  rcases r with k | k
  swap
  · rw [show keyCount _ _ _ _ = _ from hr]
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 rfl
  have hk : keyCount s fst.val views.val span.val = .ok k.val := hr.1
  have k16 := (keyCount_ok hk).2.2.2.2.2.2
  rw [hk, ok_bind]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨i15, hi15⟩
  step as ⟨e, he⟩
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  have l2 : e.val ≤ b.val.length := by scalar_tac
  rw [if_neg (by omega)]
  step as ⟨i17, hi17⟩
  step with part (n := c.val) as ⟨u, hu, lu⟩
  step as ⟨note, hnote⟩
  step as ⟨i18, hi18⟩
  step with part (n := 1952 * k.val) as ⟨v, hv, lv⟩
  step as ⟨keys, hkeys⟩
  have ec : (termsOf ⟨note, fst, views, span, keys⟩).count = k.val := by simp [Terms.count, termsOf, hkeys, lv]
  refine ⟨?_, ⟨?_, ?_, ec ▸ hk, ?_⟩, ?_, l2⟩
  · simp only [termsOf, hnote, hkeys, hu, hv, bytes_cut, hi17, hi18, hi14, he, hi15]
    rfl
  · simp [termsOf, hnote, lu, c0]
  · simp only [termsOf, hnote, lu, bytes_length]; omega
  · rw [ec]; simp [termsOf, hkeys, lv]
  · show a.val < e.val; omega

theorem terms_place (τ : table.Terms) (v : U64) :
    τ.place v ⦃ r => Gives id (·.val) (fun p => p.val < τ.views.val) r ((termsOf τ).place v.val) ⦄ := by
  unfold table.Terms.place
  rw [show (termsOf τ).place v.val = if v.val < τ.first.val ∨ τ.first.val + τ.views.val ≤ v.val then .error .View
    else .ok (v.val - τ.first.val) from rfl]
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e1 : i1.val = τ.views.val := by rw [hi1, usize_cast_u64]
  split
  · exact (spec_ok _).2 (if_pos (.inr (by scalar_tac)))
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = i2.val := by rw [hi3, usize_cast _ τ.views (by scalar_tac)]
  refine ⟨?_, by scalar_tac⟩
  rw [if_neg (by scalar_tac), ← hi2, ← e3]
@[step] theorem terms_place_spec (_hw : Wide) (τ : table.Terms) (v : U64) :
    τ.place v ⦃ r => Gives id (·.val) (fun p => p.val < τ.views.val) r ((termsOf τ).place v.val) ⦄ := terms_place τ v

@[step] theorem view_of_spec (hw : Wide) (τ : table.Terms) (h : Short τ.note.val) (M : Slice U8) :
    τ.view_of M ⦃ r => Gives id (·.val) (fun _ => True) r ((termsOf τ).viewOf (bytes M.val)) ⦄ := by
  have w := max_eq hw
  unfold Short at h
  unfold table.Terms.view_of Terms.viewOf
  simp only [termsOf, bytes_length, bytes_get, byte_val]
  step as ⟨e, he⟩
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  have l1 : 9 + τ.note.val.length ≤ M.val.length := by scalar_tac
  step with sidx as ⟨c, hc⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = c.val := by rw [hi3]; simp
  rw [← show c = M.val[8]! from hc]
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inl (by scalar_tac))))
  have l2 : c.val = τ.note.val.length := by scalar_tac
  step with part (n := τ.note.val.length) as ⟨u, hu, lu⟩
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok, slice_ne]
  have eu : bytes u.val = cut (bytes M.val) 9 τ.note.val.length := by rw [hu, bytes_cut]
  rw [← eu]
  have ne {p : Prop} {_ : Decidable p} : (!decide p) = true ↔ ¬ p := by simp
  split
  · exact (spec_ok _).2 (if_pos (.inr (.inr fun c => ne.1 ‹_› (bytes_inj.1 c))))
  have e4 : u.val = τ.note.val := not_not.1 (mt ne.2 ‹_›)
  step as ⟨r, hr⟩
  refine ⟨?_, trivial⟩
  rw [if_neg (by simp [e4, l1, l2]), ← hr]

@[step] theorem expand_spec (τ : table.Terms) :
    τ.expand ⦃ r => if (termsOf τ).Expand then ∃ k, r = .Ok k ∧ KeysAre k.val (termsOf τ) else r = .Err .Malformed ⦄ := by
  have hl : τ.keys.val.length ≤ Usize.max := τ.keys.property
  unfold table.Terms.expand table.Terms.expand_loop
  step as ⟨n, hn⟩
  · simp [pk_len]
  have en : n.val = (termsOf τ).count := by rw [hn, pk_len]; simp [Terms.count, termsOf]
  have ln : 1952 * n.val ≤ τ.keys.val.length := by rw [hn, pk_len]; simp; omega
  apply spec_bind (index_loop _ (fun k (y : alloc.vec.Vec mldsa.verify.PublicKey × Bool) => y.1.val.length ≤ k ∧
    (y.2 = true ↔ ∀ j < k, Refine.RangeKeys.Spec.Expands (keyAt (bytes τ.keys.val) j)) ∧ (y.2 = true → y.1.val.length = k ∧
      ∀ j key, y.1.val[j]? = some key → key.set = .MlDsa65 ∧ Refine.Mldsa.IsPublic key (keyAt (bytes τ.keys.val) j)))
    (fun y => (y.2 = true ↔ (termsOf τ).Expand) ∧ (y.2 = true → KeysAre y.1.val (termsOf τ))) 0#usize n _ (by simp) (by simp) ?_ ?_)
  · rintro ⟨out, good⟩ ⟨h1, h2⟩
    simp only [uncurry_apply_pair] at h1 h2 ⊢
    by_cases c : good = true
    · rw [if_pos c, spec_ok, if_pos (h1.1 c)]; exact ⟨_, rfl, h2 c⟩
    · rw [if_neg c, spec_ok, if_neg (mt h1.2 c)]
  · rintro i it it' ⟨out, good⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold table.Terms.expand_loop.body
    simp only [e, bind_tc_ok, pk_len]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    step with vrange (n := 1952) as ⟨u, hu, lu⟩
    have eu : bytes u.val = keyAt (bytes τ.keys.val) i.val := by rw [hu, bytes_cut, ha]; rfl
    step with Refine.Mldsa.public_expand_spec as ⟨o, o1, o2⟩
    have o1 : o.isSome ↔ Refine.RangeKeys.Spec.Expands (keyAt (bytes τ.keys.val) i.val) := by
      rw [o1, eu]; exact and_iff_right lu
    rcases o with _ | key
    · refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ⟨by simp, fun c => ?_⟩, by simp⟩
      simpa using o1.2 (c _ (Nat.lt_succ_self _))
    dsimp only
    step with vpush as ⟨out1, ho, lo⟩
    refine ⟨_, rfl, by dsimp only; omega, ?_, fun g => ?_⟩
    · rw [Nat.forall_lt_succ_right, ← h2]; exact (and_iff_left (o1.1 rfl)).symm
    obtain ⟨h4, h5⟩ := h3 g
    refine ⟨by dsimp only; omega, fun m key' hm => ?_⟩
    dsimp only at hm
    rw [ho, List.getElem?_append] at hm
    split at hm
    · exact h5 m key' hm
    · obtain ⟨m0, e'⟩ := List.getElem?_eq_some_iff.1 hm
      have : m = i.val := by simp at m0; omega
      rw [List.getElem_singleton] at e'
      rw [this, ← eu, ← e']
      exact o2 key rfl
  · rintro it it' ⟨out, good⟩ e ⟨-, h2, h3⟩
    unfold table.Terms.expand_loop.body
    simp only [e, bind_tc_ok]
    rw [en] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩

end Refine.Freshet
