import Refine.Freshet.Proof.Setting
import Refine.Freshet.Proof.Label
import Refine.Freshet.Proof.Puts
import Refine.QuorumLock.Proof.Search
/-! # Ballots: taking a vote, and the tests on one or two ballots -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust freshet Spec Classical
open Refine.RangeKeys (fq Red Wide Gives A64 eq_ok vget sget vempty vpush vmut less more times party_loop upto_succ srange sto vrange
  bytes_cut list_ext!)
open Refine.RangeKeys.Spec (cut lagrange points)
open Refine.QuorumLock (Elem elem Reduced AllReduced Flags get_set get_repeat get_mem)
variable {O : Oracles} {s : Setting} {x : setting.Setting}

theorem flag_get {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < 200) (a : Flags) : a.index_usize i = ok a.val[k]! :=
  hi ▸ eq_ok (Refine.QuorumLock.array_get a i (hi ▸ h))
theorem flag_put {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < 200) (a : Flags) (v : Bool) : a.update i v = ok (a.set i v) :=
  eq_ok (Array.update_spec a i v (by simpa [hi] using h))
theorem flag_set (a : Flags) {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < 200) (v : Bool) (j : ℕ) :
    (a.set i v).val[j]! = if j = k then v else a.val[j]! := by
  rw [Array.set_val_eq, hi, get_set (by simpa using h)]
theorem flag_none (j : ℕ) : (Std.Array.repeat 200#usize false).val[j]! = false := by
  by_cases h : j < 200
  · exact get_repeat _ (by simpa using h)
  · rw [getElem!_neg (Std.Array.repeat 200#usize false).val j (by rw [Std.Array.property]; exact h)]; rfl
theorem vec_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) :=
  Eq.trans (b := core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref)
    (by simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv])
    (by simpa using slice_eq a.deref b.deref)
theorem elem_clone (a : Elem) : (core.clone.CloneArray 9#usize core.clone.CloneU32).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
  exact e
theorem byte_of (i : Usize) (h : i.val < 256) : (UScalar.cast .U8 i).val = i.val := by scalar_tac
theorem word_of (i : Usize) (h : i.val < 256) : (UScalar.cast .U32 i).val = i.val := by scalar_tac
theorem SettingIs.most (h : SettingIs x s) : s.n ≤ 128 := h.ok.2

variable [Lock]
/-- One place for each party, and the lengths of the ballots. -/
structure Sound (s : Setting) (l : List (Option lock.Ballot)) : Prop where
  (length : l.length = s.n)
  (ballots : ∀ b, some b ∈ l → b.spice.val.length = 16 ∧ AllReduced b.row.val (s.f + 1) ∧ b.tags.val.length = 10 * s.n)
theorem TallyGood.sound {y : lock.Tally} (h : TallyGood O s y) : Sound s y.ballots.val := ⟨h.length, h.ballots⟩
omit [Lock] in
theorem Sound.at {l : List (Option lock.Ballot)} (h : Sound s l) {k : ℕ} {b : lock.Ballot} (e : l[k]! = some b) :
    b.spice.val.length = 16 ∧ AllReduced b.row.val (s.f + 1) ∧ b.tags.val.length = 10 * s.n := by
  by_cases c : k < l.length
  · exact h.ballots b (e ▸ get_mem c)
  · rw [getElem!_neg l k c] at e; cases e

theorem ballot_succ (y : lock.Tally) (k : ℕ) : (tallyOf y).ballot (k + 1) = (y.ballots.val[k]!).map ballotOf := by
  by_cases c : k < y.ballots.val.length <;> simp [Tally.ballot, tallyOf, c]
  rfl
theorem has_mem {y : lock.Tally} (h : Sound s y.ballots.val) {i : ℕ} (hi : (tallyOf y).Has i) : 1 ≤ i ∧ i ≤ s.n := by
  rcases i with _ | k
  · simp [Tally.Has, Tally.ballot] at hi
  · refine ⟨by omega, not_lt.1 fun c => ?_⟩
    rw [Tally.Has, ballot_succ, getElem!_neg _ _ (by rw [h.length]; omega)] at hi
    cases hi
theorem Spec.Tally.Passes.has {y : Tally} {i : ℕ} {p : List F} (h : y.Passes O i p) : y.Has i := by
  obtain ⟨b, e, -⟩ := h
  exact Option.isSome_iff_exists.2 ⟨b, e⟩
theorem Spec.Tally.Refuses.has {y : Tally} {i j : ℕ} (h : y.Refuses O i j) : y.Has i ∧ y.Has j := by
  obtain ⟨b, e, c, e', -⟩ := h
  exact ⟨Option.isSome_iff_exists.2 ⟨b, e⟩, Option.isSome_iff_exists.2 ⟨c, e'⟩⟩
theorem mem_compared {y : lock.Tally} (h : Sound s y.ballots.val) {i : ℕ} :
    i ∈ (tallyOf y).compared ↔ 1 ≤ i ∧ i ≤ s.n ∧ y.compared.val[i - 1]! = true := by
  simp only [tallyOf, List.mem_filter, Refine.RangeKeys.mem_upto, h.length, and_assoc]
theorem opened_nil (y : lock.Tally) : (tallyOf y).opened = [] ↔ y.opened.val = [] := by simp [tallyOf, elems]

@[step] theorem tally_new_spec (h : SettingIs x s) (l : U8) (dig : A64) :
    lock.Tally.new x l dig ⦃ y => tallyOf y = .new s l.val (bytes dig.val) ∧ TallyGood O s y ∧ y.lock = l ⦄ := by
  unfold lock.Tally.new lock.Tally.new_loop
  have := h.most; have := h.n; have := usize_big
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (Option lock.Ballot)) => v.val = .replicate k none)
    (fun v => v.val = .replicate s.n none) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e hv
    simp only [lock.Tally.new_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vpush v none (by simp [hv]; omega)) fun v' ⟨h', _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h', hv, List.replicate_succ']
  · intro it it' v e hv
    simp only [lock.Tally.new_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h.n ▸ hv⟩
  · have e : tallyOf ⟨l, dig, v, .repeat _ false, .new _, .repeat _ false, .new _, .repeat _ false, .repeat _ false, 0#usize⟩ =
        .new s l.val (bytes dig.val) := by simp only [tallyOf, Tally.new, hv, flag_none]; simp [elems]
    have none : ∀ i, ¬ (Tally.new s l.val (bytes dig.val)).Has i := fun i => by
      by_cases c : i - 1 < s.n <;> simp [Tally.Has, Tally.ballot, Tally.new, c]
      exact fun _ => rfl
    refine (spec_ok _).2 ⟨e, ⟨by simp [hv], by simp [hv], fun i _ => ?_, ?_, ?_, by simp, .inl rfl, fun i _ => ?_, fun i _ => ?_⟩, rfl⟩
    · simp only [e, flag_none, none]; simp
    · rw [e]; simp [Tally.new]
    · rw [e]; simp [Tally.new]
    · simp only [flag_none]; simp
    · simp only [flag_none]; simp

theorem ballot_read_spec (h : SettingIs x s) (l : U8) (vote : Slice U8)
    (hv : (if l.val = 0 then 48 else 40) + s.rowLen + 10 * s.n ≤ vote.val.length) : lock.Ballot.read x l vote ⦃ r =>
      Gives id ballotOf (fun b => b.spice.val.length = 16 ∧ AllReduced b.row.val (s.f + 1) ∧ b.tags.val.length = 10 * s.n) r
        (readBallot s l.val (bytes vote.val)) ⦄ := by
  unfold lock.Ballot.read setting.SPICE_LEN setting.TAG_LEN readBallot
  have := h.most; have := h.n; have := h.f; have := usize_big; have := h.ok.sizes
  have hr : s.rowLen = 26 * (s.f + 1) := rfl
  have : (if l = 0#u8 then ok 32#usize else ok 24#usize : Result Usize) ⦃ a => a.val = if l.val = 0 then 32 else 24 ⦄ := by
    split <;> simp_all [UScalar.eq_equiv]
  refine spec_bind this fun a ha => ?_
  rw [← ha]
  have : a.val + 16 + s.rowLen + 10 * s.n ≤ vote.val.length ∧ a.val ≤ 32 := by split at ha <;> simp_all
  clear hv ha
  step as ⟨b, hb⟩
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  step as ⟨m, hm⟩
  refine spec_bind (read_elems vote b m (by omega)) fun o ho => ?_
  rw [show b.val = a.val + 16 from hb, show m.val = s.f + 1 by omega] at ho
  cases o with
  | none => simp only [spec_ok, Gives, ho]; rfl
  | some row =>
    refine spec_bind (sto vote a (by omega)) fun v ⟨hv, _⟩ => ?_
    rw [to_vec_eq, bind_tc_ok]
    refine spec_bind (srange vote a b 16 hb (by omega)) fun v1 ⟨hv1, l1⟩ => ?_
    rw [to_vec_eq, bind_tc_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    refine spec_bind (srange vote c i3 (10 * s.n) (by omega) (by omega)) fun v2 ⟨hv2, l2⟩ => ?_
    rw [to_vec_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨?_, l1, ho.2, l2⟩
    simp only [ho.1, ballotOf, vec_mk_val, hv, hv1, hv2, bytes_cut, bytes_take, show c.val = a.val + 16 + s.rowLen by omega]
    rfl

theorem ballot_set {y z : lock.Tally} {k : ℕ} {b : lock.Ballot} (hk : k < y.ballots.val.length)
    (e : z.ballots.val = y.ballots.val.set k (some b)) {i : ℕ} (hi : i ≠ k + 1) : (tallyOf z).ballot i = (tallyOf y).ballot i := by
  rcases i with _ | j
  · rfl
  · rw [ballot_succ, ballot_succ, e, get_set hk, if_neg (by omega)]

/-- A new ballot keeps the invariant. -/
theorem TallyGood.add (h : SettingIs x s) {y : lock.Tally} (hy : TallyGood O s y) {i : Usize} {k : ℕ} (hi : i.val = k) (hk : k < s.n)
    (new : ¬ (tallyOf y).Has (k + 1)) {b : lock.Ballot}
    (hb : b.spice.val.length = 16 ∧ AllReduced b.row.val (s.f + 1) ∧ b.tags.val.length = 10 * s.n)
    {v : alloc.vec.Vec (Option lock.Ballot)} (e : v.val = y.ballots.val.set k (some b)) :
    TallyGood O s { y with ballots := v, present := y.present.set i true } := by
  have := h.most
  generalize hz : ({ y with ballots := v, present := y.present.set i true } : lock.Tally) = z
  have eb : z.ballots.val = y.ballots.val.set k (some b) := hz ▸ e
  have hl := hy.length
  have old : ∀ j, (tallyOf y).Has j → (tallyOf z).ballot j = (tallyOf y).ballot j := fun j hj =>
    ballot_set (by omega) eb fun c => new (c ▸ hj)
  have has : ∀ j, (tallyOf y).Has j → (tallyOf z).Has j := fun j hj => by rwa [Tally.Has, old j hj]
  have ec : (tallyOf z).compared = (tallyOf y).compared := by simp only [tallyOf, eb, List.length_set]; rw [← hz]
  have fit : ∀ j, (tallyOf y).Has j → ((tallyOf z).Fits O j ↔ (tallyOf y).Fits O j) := fun j hj => by
    simp only [Tally.Fits, Tally.Passes, old j hj]; rw [← hz]; rfl
  refine ⟨by simp [eb, hl], fun c hc => ?_, fun j hj => ?_, fun j hj => has j (hy.compared j (ec ▸ hj)), ?_, fun j r hr l hl => ?_,
    ?_, fun j hj => ?_, fun j hj hj' => ?_⟩
  · rcases List.mem_or_eq_of_mem_set (eb ▸ hc) with c | c
    exacts [hy.ballots _ c, Option.some.inj c ▸ hb]
  · rw [show z.present = y.present.set i true from hz ▸ rfl, flag_set _ hi (by omega)]
    split
    · subst j; simp [Tally.Has, ballot_succ, eb, get_set (hl ▸ hk)]
    · rw [hy.present j hj, Tally.Has, Tally.Has, ballot_set (by omega) eb (by omega)]
  · rw [ec, ← hz]; exact hy.rows
  · rw [hy.rejects j r (by rwa [← hz] at hr) l hl, ec]
    refine and_congr_right fun a => and_congr_right fun c => ?_
    simp only [Tally.Refuses, old _ (hy.compared _ a), old _ (hy.compared _ c)]; rw [← hz]; rfl
  · refine (show z.opened = y.opened from hz ▸ rfl) ▸ hy.opened.imp_right fun ⟨a, c⟩ => ⟨a, c.trans ?_⟩
    refine (List.monotone_filter_right _ fun j hj => ?_).length_le
    rw [decide_eq_true_eq] at hj ⊢
    exact (fit j hj.2.has).2 hj
  · rw [show z.fits = y.fits from hz ▸ rfl, show z.judged = y.judged from hz ▸ rfl, hy.fits j hj]
    exact and_congr_right fun a => (fit _ (hy.judged j hj a).2).symm
  · have := hy.judged j hj (by rwa [← hz] at hj')
    exact ⟨(show z.opened = y.opened from hz ▸ rfl) ▸ this.1, has _ this.2⟩

omit [Lock] in
theorem serves_eq (y : lock.Tally) (x : setting.Setting) : y.serves x = ok (decide (x.n.val = y.ballots.val.length)) := by
  unfold lock.Tally.serves
  exact congrArg ok (decide_eq_decide.2 ⟨fun e => by scalar_tac, fun e => by scalar_tac⟩)
theorem TallyGood.serves (h : SettingIs x s) {y : lock.Tally} (hy : TallyGood O s y) : y.serves x = ok true := by
  rw [serves_eq, decide_eq_true (h.n.trans hy.length.symm)]

@[step] theorem tally_add_spec (h : SettingIs x s) {y : lock.Tally} (hy : TallyGood O s y) (i : Usize) (vote : Slice U8)
    (hv : (if y.lock.val = 0 then 48 else 40) + s.rowLen + 10 * s.n ≤ vote.val.length) : y.add x i vote ⦃ r z =>
      Changes tallyOf (fun z => TallyGood O s z ∧ z.lock = y.lock) y r z ((tallyOf y).add s i.val (bytes vote.val)) ⦄ := by
  unfold lock.Tally.add Tally.add
  rw [hy.serves h, bind_tc_ok, if_pos rfl]
  have := h.most; have := h.n; have hl := hy.length
  split
  · rw [if_pos (.inl (by scalar_tac))]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  split
  · rw [if_pos (.inr (by scalar_tac))]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by scalar_tac⟩
  have hn : k < s.n := by scalar_tac
  obtain ⟨j, ej, hj⟩ := less i hk
  rw [if_neg (by omega), hk, ← hy.present k hn]
  simp only [ej, bind_tc_ok, flag_get hj (show k < 200 by omega)]
  split
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  rename_i c
  refine spec_bind (ballot_read_spec h y.lock vote hv) fun r hr => ?_
  cases r with
  | Err k =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    refine (spec_ok _).2 ⟨?_, rfl⟩
    rw [show readBallot s (tallyOf y).lock (bytes vote.val) = .error k from hr]; rfl
  | Ok b =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (vmut y.ballots j (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => ?_
    simp only [flag_put hj (show k < 200 by omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨?_, hy.add h hj hn (fun a => c ((hy.present k hn).2 a)) hr.2 (hj ▸ hb _), rfl⟩
    rw [show readBallot s (tallyOf y).lock (bytes vote.val) = .ok (ballotOf b) from hr.1]
    simp only [tallyOf, hb, hj, List.length_set, List.map_set]
    rfl

theorem has_spec (h : SettingIs x s) {y : lock.Tally} (hy : TallyGood O s y) (i : Usize) :
    y.has i = ok (decide ((tallyOf y).Has i.val)) := by
  unfold lock.Tally.has
  have := h.most; have hl := hy.length
  have no : ¬ (1 ≤ i.val ∧ i.val ≤ s.n) → ok false = ok (decide ((tallyOf y).Has i.val)) := fun c => by
    rw [decide_eq_false fun a => c (has_mem hy.sound a)]
  split
  · dsimp only
    split
    · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by scalar_tac⟩
      have hn : k < s.n := by scalar_tac
      obtain ⟨j, ej, hj⟩ := less i hk
      simp only [ej, bind_tc_ok, flag_get hj (show k < 200 by omega), hk, ← hy.present k hn, Bool.decide_eq_true]
    · exact no (by scalar_tac)
  · exact no (by scalar_tac)

variable [X : Ext]
theorem passes_spec (W : Under X O x s) {y : lock.Tally} (hy : Sound s y.ballots.val) {i : Usize} {k : ℕ} (hi : i.val = k + 1)
    (hk : k < s.n) (p : Slice Elem) (hp : ∀ a ∈ p.val, Reduced a) :
    y.passes i p = ok (decide ((tallyOf y).Passes O (k + 1) (elems p.val))) := by
  refine eq_ok ?_
  unfold lock.Tally.passes
  have := W.setting.most; have hl := hy.length
  obtain ⟨j, ej, hj⟩ := less i hi
  simp only [ej, bind_tc_ok, vget y.ballots hj (show k < _ by omega), Tally.Passes, ballot_succ]
  cases y.ballots.val[k]! with
  | none => simp
  | some b =>
    simp only [lift, bind_tc_ok]
    refine spec_bind (value_at_spec p i hp (by rw [Refine.RangeKeys.q_val]; omega)) fun a ⟨ha, ea⟩ => ?_
    refine spec_bind (label_check_spec W.runs y.dig y.lock _ a ha) fun v ⟨hv, _⟩ => ?_
    rw [vec_eq, spec_ok, byte_of i (by omega), ea, hi] at *
    simp [← bytes_inj, hv, ballotOf, tallyOf]

theorem refuses_spec (W : Under X O x s) {y : lock.Tally} (hy : Sound s y.ballots.val) {i j : Usize} {k l : ℕ} (hi : i.val = k + 1)
    (hk : k < s.n) (hj : j.val = l + 1) (hl : l < s.n) :
    y.refuses i j = ok (decide ((tallyOf y).Refuses O (k + 1) (l + 1))) := by
  refine eq_ok ?_
  unfold lock.Tally.refuses setting.TAG_LEN
  have := W.setting.most; have hn := hy.length; have := usize_big
  obtain ⟨i', ei, hi'⟩ := less i hi
  obtain ⟨j', ej, hj'⟩ := less j hj
  simp only [ei, ej, bind_tc_ok, vget y.ballots hi' (show k < _ by omega), vget y.ballots hj' (show l < _ by omega), Tally.Refuses,
    ballot_succ]
  cases e1 : y.ballots.val[k]! with
  | none => simp
  | some b =>
  cases e2 : y.ballots.val[l]! with
  | none => simp
  | some c =>
    obtain ⟨b1, -, b3⟩ := hy.at e1
    obtain ⟨-, c2, -⟩ := hy.at e2
    obtain ⟨u, eu, hu⟩ := times 10#usize 10 j' (by omega)
    obtain ⟨v, ev, hv⟩ := times 10#usize 10 j (by omega)
    simp only [lift, bind_tc_ok, eu, ev]
    refine spec_bind (value_at_spec c.row.deref i (by simpa using c2.2) (by rw [Refine.RangeKeys.q_val]; omega)) fun a ⟨ha, ea⟩ => ?_
    refine spec_bind (label_tag_spec W.runs y.dig y.lock b.spice.deref _ _ a (by simpa using b1) ha) fun t ht => ?_
    refine spec_bind (vrange b.tags u v 10 (by omega) (by omega)) fun r ⟨hr, _⟩ => ?_
    rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) t () = ok t.to_slice by
      simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice.index], bind_tc_ok, ne_of_eq _ (slice_eq r t.to_slice), spec_ok]
    rw [byte_of i (by omega), byte_of j (by omega), ea, hi, hj, deref_val, deref_val] at ht
    simp [← bytes_inj, ht, hr, hu, hj', bytes_cut, ballotOf, tallyOf]

@[step] theorem tally_fits_spec (U : Under X O x s) {y : lock.Tally} (hy : TallyGood O s y) (i : Usize) (hi : i.val ∈ s.parties) :
    lock.Tally.impl.fits y i ⦃ b z => (b = true ↔ (tallyOf y).Fits O i.val) ∧ tallyOf z = tallyOf y ∧ TallyGood O s z ∧
      z.lock = y.lock ∧ z.opened = y.opened ⦄ := by
  unfold lock.Tally.impl.fits
  have := U.setting.most
  rw [mem_parties] at hi
  obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
  have hn : k < s.n := by omega
  have h2 : k < 200 := by omega
  obtain ⟨j, ej, hj⟩ := less i hk
  simp only [ej, bind_tc_ok, flag_get hj h2, vempty, hk]
  have f := hy.fits k hn
  split
  · split
    · exact (spec_ok _).2 ⟨by simp_all, rfl, hy, rfl, rfl⟩
    split
    · refine (spec_ok _).2 ⟨?_, rfl, hy, rfl, rfl⟩
      simp_all [Tally.Fits, opened_nil]
    rename_i p c o
    rw [decide_eq_true_eq] at o
    have red := (hy.opened.resolve_left o).1.2
    have fit : ∀ i, (tallyOf y).Fits O i ↔ (tallyOf y).Passes O i (elems y.opened.val) := fun i =>
      and_iff_right fun a => o ((opened_nil y).1 a)
    simp only [passes_spec U hy.sound hk hn y.opened.deref (by simpa using red), flag_put hj h2, bind_tc_ok,
      deref_val, ← fit, flag_set _ hj h2, if_true]
    refine (spec_ok _).2 ⟨by simp, rfl, ⟨hy.length, hy.ballots, hy.present, hy.compared, hy.rows, hy.rejects, hy.opened,
      fun l hl => ?_, fun l hl => ?_⟩, rfl, rfl⟩
    · dsimp only
      rw [flag_set _ hj h2, flag_set _ hj h2]
      split
      · subst l; exact decide_eq_true_iff.trans (by rw [and_iff_right rfl]; rfl)
      · exact hy.fits l hl
    · dsimp only
      rw [flag_set _ hj h2]
      split
      · subst l; exact fun _ => ⟨o, (hy.present _ hn).1 p⟩
      · exact hy.judged l hl
  · rename_i p
    rw [hy.present k hn] at p
    exact (spec_ok _).2 ⟨f.trans ⟨fun a => a.2, fun a => absurd a.2.has p⟩, rfl, hy, rfl, rfl⟩

end Refine.Freshet
