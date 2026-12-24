import Refine.Freshet.Proof.Table.Terms
/-! # table.rs: the tests of a reader, and the weights of the base -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (bytes_get bytes_cut cut_length cut_get sidx vidx srange vrange sfrom sto vext aext dext vpush slice_eq_cut
  nats_get sget vget alen)
open Refine.Nilas (branch_ok branch_err residual_eq)

@[step] theorem entry_len_spec : table.ENTRY_LEN ⦃ r => r.val = 774 ⦄ := by
  unfold table.ENTRY_LEN
  step*
theorem entry_len : table.ENTRY_LEN = ok 774#usize :=
  Refine.RangeKeys.eq_ok (spec_mono entry_len_spec fun r h => UScalar.eq_of_val_eq (by simpa using h))
theorem none_val : table.NONE.val = noNonce := by unfold table.NONE; rfl

theorem read_base_spec (h : SettingIs x s) (b : Slice U8) : table.read_base x b ⦃ r =>
    Gives id (nats ·.val) (fun _ => True) r (if s.Rising (nats b.val) then .ok (nats b.val) else .error .Malformed) ⦄ := by
  have hb : b.val.length ≤ Usize.max := b.property
  unfold table.read_base table.read_base_loop
  apply spec_bind (index_loop _ (fun k (y : setting.Setting × alloc.vec.Vec U32 × U8 × Bool) => y.1 = x ∧
    nats y.2.1.val = (nats b.val).take k ∧ y.2.2.1.val = ((nats b.val).take k).getLastD 0 ∧
    (y.2.2.2 = true ↔ s.Rising ((nats b.val).take k)))
    (fun y => nats y.1.val = nats b.val ∧ (y.2 = true ↔ s.Rising (nats b.val))) 0#usize b.len _ (by simp)
    (by simp [Setting.Rising, Refine.Nilas.Rising, nats]) ?_ ?_)
  · rintro ⟨base, good⟩ ⟨h1, h2⟩
    simp only [uncurry_apply_pair] at h1 h2 ⊢
    by_cases c : good = true
    · rw [if_pos c, spec_ok, if_pos (h2.1 c), ← h1]; exact ⟨rfl, trivial⟩
    · rw [if_neg c, spec_ok, if_neg (mt h2.2 c)]; rfl
  · rintro i it it' ⟨y, base, last, good⟩ hi e ⟨h0, h1, h2, h3⟩
    have hi : i.val < b.val.length := by simpa using hi
    dsimp only at h0 h1 h2 h3
    subst h0
    unfold table.read_base_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget b rfl hi, lift]
    rw [Refine.Nilas.nats_take_succ _ _ hi, List.getLastD_concat, Setting.Rising, Refine.Nilas.rising_concat, ← h2,
      ← getElem!_pos b.val i.val hi, ← h.n]
    generalize b.val[i.val]! = c
    have lb : base.val.length < Usize.max := by
      have := congrArg List.length h1; simp at this; omega
    rw [Setting.Rising, ← h.n] at h3
    have ec : (UScalar.cast .Usize c).val = c.val := by simp
    have next (g : Bool) (hg : g = true ↔ good = true ∧ last.val < c.val ∧ c.val ≤ y.n.val) : (do
        let base1 ← base.push (UScalar.cast .U32 c)
        ok (ControlFlow.cont (β := alloc.vec.Vec U32 × Bool) (it', y, base1, c, g))) ⦃ r => ∃ s', r = .cont (it', s') ∧ s'.1 = y ∧
          nats s'.2.1.val = (nats b.val).take i.val ++ [c.val] ∧ s'.2.2.1.val = c.val ∧ (s'.2.2.2 = true ↔
            Refine.Nilas.Rising y.n.val ((nats b.val).take i.val) ∧ last.val < c.val ∧ c.val ≤ y.n.val) ⦄ := by
      step with vpush as ⟨o, ho, lo⟩
      exact ⟨_, rfl, rfl, by rw [ho, nats_append, h1]; simp [nats], rfl, by rw [← h3]; exact hg⟩
    split_ifs <;> simp only [bind_tc_ok, uncurry_apply_pair] <;> exact next _ (by simp; scalar_tac)
  · rintro it it' ⟨_, base, last, good⟩ e ⟨rfl, h1, -, h3⟩
    unfold table.read_base_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩

theorem numberAt_drop (b : Bytes) (a c n : ℕ) : numberAt (b.drop a) c n = numberAt b (a + c) n := by
  simp [numberAt, cut]
theorem fit_drop (τ : Terms) (b : Bytes) (a : ℕ) : EntriesFit τ (b.drop a) 0 ↔ EntriesFit τ b a := by
  simp only [EntriesFit, entryAt, numberAt_drop, Nat.zero_add, Nat.add_assoc]
theorem entries_fit_spec (τ : table.Terms) (b : Slice U8) (hs : 1 ≤ τ.span.val) (hl : 774 * τ.views.val ≤ b.val.length) :
    table.entries_fit τ b ⦃ r => r = true ↔ EntriesFit (termsOf τ) (bytes b.val) 0 ⦄ := by
  have hb : b.val.length ≤ Usize.max := b.property
  unfold table.entries_fit table.entries_fit_loop EntriesFit
  simp only [entryAt, Nat.zero_add, termsOf]
  generalize hN : (fun p => numberAt (bytes b.val) (774 * p) 4) = N
  generalize hS : (fun p => numberAt (bytes b.val) (774 * p + 4) 2) = S
  simp only [show ∀ p, numberAt (bytes b.val) (774 * p) 4 = N p from congrFun hN,
    show ∀ p, numberAt (bytes b.val) (774 * p + 4) 2 = S p from congrFun hS]
  refine index_loop _ (fun k (y : U64 × Bool) => (y.2 = true ↔ ∀ p < k, N p ≠ noNonce → N p / τ.span.val = p / τ.span.val ∧
    S p < 8192 ∧ ∀ u < p, N u ≠ noNonce → N u < N p) ∧ (y.2 = true → ∀ m, y.1.val ≤ m ↔ ∀ u < k, N u ≠ noNonce → N u < m))
    _ 0#usize τ.views _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨least, good⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold table.entries_fit_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, entry_len]
    step as ⟨i2, hi2⟩
    step as ⟨c, hc⟩
    have lc : c.val < 256 ^ 4 := hc ▸ numberAt_lt _ _ _
    have ec : c.val = N i.val := by rw [hc, hi2, ← hN]
    step as ⟨i3, hi3⟩
    have e3 : i3.val = noNonce := by rw [hi3, ← none_val]; simp
    simp only [Nat.forall_lt_succ_right, ← h1, ← ec]
    split
    swap
    · have c0 : c.val = noNonce := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [c0], fun g m => by simp [c0, h2 g m]⟩
    have c0 : c.val ≠ noNonce := by scalar_tac
    have next (g : Bool) (hg : g = true ↔ good = true ∧ least.val ≤ c.val ∧ c.val / τ.span.val = i.val / τ.span.val ∧ S i.val < 8192) :
        (do let least1 ← c + 1#u64
            ok (ControlFlow.cont (β := Bool) (it', least1, g))) ⦃ r => ∃ s', r = .cont (it', s') ∧ (s'.2 = true ↔ good = true ∧
          (c.val ≠ noNonce → c.val / τ.span.val = i.val / τ.span.val ∧ S i.val < 8192 ∧ ∀ u < i.val, N u ≠ noNonce → N u < c.val)) ∧
          (s'.2 = true → ∀ m, s'.1.val ≤ m ↔ (∀ u < i.val, N u ≠ noNonce → N u < m) ∧ (c.val ≠ noNonce → c.val < m)) ⦄ := by
      step as ⟨l1, hl1⟩
      refine ⟨_, rfl, hg.trans (and_congr_right fun g0 => ?_), fun g1 m => ?_⟩
      · rw [h2 g0]; tauto
      · obtain ⟨g0, g2, -⟩ := hg.1 g1
        rw [← h2 g0]
        exact ⟨fun u => ⟨by scalar_tac, fun _ => by scalar_tac⟩, fun u => by have := u.2 c0; scalar_tac⟩
    split
    · simp only [bind_tc_ok, uncurry_apply_pair]
      exact next _ (by simp; scalar_tac)
    have l0 : least.val ≤ c.val := by scalar_tac
    simp only [bind_assoc_eq]
    step as ⟨i4, hi4⟩
    have big := usize_big
    have e4 : i4.val = c.val := by rw [hi4, usize_cast c core.num.Usize.MAX (by scalar_tac)]
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    rw [e4] at hi5
    split
    · simp only [bind_tc_ok, uncurry_apply_pair]
      exact next _ (by simp; scalar_tac)
    have e5 : c.val / τ.span.val = i.val / τ.span.val := by scalar_tac
    simp only [bind_assoc_eq]
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    have e10 : i10.val = S i.val := by rw [hi10, hi9, hi8, ← hS]
    have e11 : i11.val = 8192 := by rw [hi11]; unfold table.SHIFTS; rfl
    split <;> simp only [bind_tc_ok] <;> exact next _ (by simp [l0, e5]; scalar_tac)
  · rintro it it' ⟨least, good⟩ e ⟨h1, -⟩
    unfold table.entries_fit_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

theorem Spec.Setting.Rising.nodup {S : List ℕ} (h : s.Rising S) : S.Nodup := h.1.imp ne_of_lt
theorem Spec.Setting.Rising.sub {S : List ℕ} (h : s.Rising S) : S ⊆ s.parties := fun p hp => mem_parties.2 (h.2 p hp)
@[step] theorem extension_spec (h : SettingIs x s) (base : Slice U32) (hb : s.Rising (nats base.val)) :
    table.extension x base ⦃ r => (∀ w ∈ r.val, Red w.val) ∧ rowsOf r.val =
      (List.range (s.n + 1)).map fun a : ℕ => if a ∈ nats base.val then [] else lagrange (points (nats base.val)) a ⦄ := by
  have big := usize_big
  have hn := h.n
  have n128 := h.ok.2
  have hl : base.val.length ≤ Usize.max := base.property
  have up : ∀ a b, a < b → b < base.val.length → base.val[a]!.val < base.val[b]!.val := fun a b u v => by
    have := List.pairwise_iff_getElem.1 hb.1 a b (by simp; omega) (by simpa using v) u
    rw [getElem!_pos _ a (by omega), getElem!_pos _ b v]
    simpa [nats] using this
  have mem (a : ℕ) : a ∈ nats base.val ↔ ∃ j < base.val.length, base.val[j]!.val = a := by
    simp only [List.mem_iff_getElem, ← nats_get]
    exact ⟨fun ⟨j, u, e⟩ => ⟨j, by simpa using u, by rwa [getElem!_pos _ j u]⟩,
      fun ⟨j, u, e⟩ => ⟨j, by simpa using u, by rwa [getElem!_pos _ j (by simpa using u)] at e⟩⟩
  unfold table.extension table.extension_loop
  step as ⟨m, hm⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U32) × Usize) => (∀ w ∈ y.1.val, Red w.val) ∧ rowsOf y.1.val =
      ((List.range k).map fun a : ℕ => if a ∈ nats base.val then [] else lagrange (points (nats base.val)) a) ∧
      (∀ j < y.2.val, base.val[j]!.val < k) ∧ ∀ j < base.val.length, y.2.val ≤ j → k ≤ base.val[j]!.val)
    _ 0#usize m _ (by simp) (by simp [rowsOf]) ?_ ?_
  · rintro i it it' ⟨out, next⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have lo : out.val.length = i.val := by simpa [rowsOf] using congrArg List.length h2
    have ei : (UScalar.cast .U32 i).val = i.val := by scalar_tac
    unfold table.extension_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
    have miss (hj : ∀ j < base.val.length, next.val ≤ j → i.val < base.val[j]!.val) : (do
        let v1 ← x.weights base (UScalar.cast .U32 i)
        let out1 ← out.push v1
        ok (ControlFlow.cont (β := alloc.vec.Vec (alloc.vec.Vec U32)) (it', out1, next))) ⦃ r => ∃ s', r = .cont (it', s') ∧
          (∀ w ∈ s'.1.val, Red w.val) ∧ rowsOf s'.1.val = ((List.range (i.val + 1)).map fun a : ℕ =>
            if a ∈ nats base.val then [] else lagrange (points (nats base.val)) a) ∧
          (∀ j < s'.2.val, base.val[j]!.val < i.val + 1) ∧ ∀ j < base.val.length, s'.2.val ≤ j → i.val + 1 ≤ base.val[j]!.val ⦄ := by
      step with weights_spec h base _ hb.nodup hb.sub (by rw [ei, Refine.RangeKeys.q_val]; omega) as ⟨v, v1, v2, v3⟩
      step with vpush as ⟨o, ho, lo'⟩
      have no : i.val ∉ nats base.val := fun c => by
        obtain ⟨j, u, v⟩ := (mem _).1 c
        rcases Nat.lt_or_ge j next.val with w | w
        · have := h3 j w; omega
        · have := hj j u w; omega
      refine ⟨_, rfl, fun w hw => ?_, ?_, fun j u => Nat.lt_succ_of_lt (h3 j u), hj⟩
      · rcases List.mem_append.1 (ho ▸ hw) with c | c
        exacts [h1 w c, List.mem_singleton.1 c ▸ v1]
      · rw [List.range_succ, List.map_append, ← h2, List.map_singleton, if_neg no, ← ei, ← v3]; simp [ho, rowsOf]
    split
    swap
    · exact miss fun j u v => by scalar_tac
    have ln : next.val < base.val.length := by scalar_tac
    simp only [sget base rfl ln, bind_tc_ok]
    have := h4 _ ln le_rfl
    split
    swap
    · refine miss fun j u v => ?_
      rcases Nat.eq_or_lt_of_le v with rfl | w
      · scalar_tac
      · have := up _ _ w u; omega
    have en : base.val[next.val]!.val = i.val := by scalar_tac
    step with vpush as ⟨o, ho, lo'⟩
    step as ⟨n1, hn1⟩
    refine ⟨_, rfl, fun w hw => ?_, ?_, fun j u => ?_, fun j u v => ?_⟩
    · rcases List.mem_append.1 (ho ▸ hw) with c | c
      exacts [h1 w c, List.mem_singleton.1 c ▸ Refine.RangeKeys.Red.nil]
    · rw [List.range_succ, List.map_append, ← h2, List.map_singleton, if_pos ((mem _).2 ⟨_, ln, en⟩)]; simp [ho, rowsOf]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (hn1 ▸ u) with w | rfl
      · exact Nat.lt_succ_of_lt (h3 j w)
      · omega
    · have := up next.val j (by dsimp only at v; omega) u; omega
  · rintro it it' ⟨out, next⟩ e ⟨h1, h2, -⟩
    unfold table.extension_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [← hn, ← hm]; exact h2⟩

end Refine.Freshet
