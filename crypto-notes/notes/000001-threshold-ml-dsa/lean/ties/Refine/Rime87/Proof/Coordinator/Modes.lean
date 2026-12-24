import Refine.Rime87.Proof.Coordinator.Signed
import Refine.Rime87.Proof.Coordinator.Steered
import Refine.Rime87.Proof.SessionModes
/-! # coordinator.rs: accept bits first, and wanted attempts -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Coord
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {K : ℕ}
variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}

/-! ## Lists of bits -/
theorem set_bit {l : List U8} {m : ℕ} (hm : m < l.length) (u : U8) (k : ℕ) : (l.set m u)[k]! = if k = m then u else l[k]! := by
  split
  · subst_vars; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hm]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem ones_bits {v : alloc.vec.Vec U8} {n : Usize} (hn : n.val = K) (h : v.val = List.replicate n.val 1#u8) : AreBits v.val fun _ : Fin K => true :=
  ⟨by simp [h, hn], fun k => by rw [h, getElem!_pos _ _ (by simp [hn]), List.getElem_replicate]; rfl⟩
theorem all_picked_spec (bits : Slice U8) (picks : Slice (Option rime.steer.Pick)) {f : Fin ρ.K → Bool} (h : AreBits bits.val f) {mu W p}
    (hp : ArePicks g picks.val mu W p) : coordinator.all_picked bits picks ⦃ r => r = true ↔ ∀ k, f k → (p k).isSome ⦄ := by
  unfold coordinator.all_picked coordinator.all_picked_loop
  refine index_loop _ (fun m (r : Bool) => r = true ↔ ∀ k : Fin ρ.K, k.val < m → f k → (p k).isSome) _ _ _ _ (by simp) (by simp)
    (fun m it it' r hm e hr => ?_) fun it it' r e hr => ?_ <;> unfold coordinator.all_picked_loop.body <;> simp only [e, bind_tc_ok]
  · have lt : m.val < ρ.K := by simpa [h.1] using hm
    refine spec_bind (slice_index bits m (by rw [h.1]; exact lt)) fun u hu => ?_
    have e1 := h.2 ⟨_, lt⟩
    rw [← hu] at e1
    refine spec_bind (Pₘ := fun b => b = true ↔ (f ⟨_, lt⟩ → (p ⟨_, lt⟩).isSome)) ?_ fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · refine spec_ite (fun d => (spec_ok _).2 ?_) fun d => spec_bind (slice_index picks m (by rw [hp.1]; exact lt)) fun o ho => (spec_ok _).2 ?_
      · rw [d] at e1; revert e1; cases f _ <;> simp
      · have : f ⟨_, lt⟩ = true := by
          by_contra n; exact d (UScalar.eq_of_val_eq (by rw [e1, Bool.eq_false_iff.2 n]; rfl))
        rw [← hp.isSome ⟨_, lt⟩, ← ho]; simp [this]
    · rw [Bool.and_eq_true, hr, hb]
      refine ⟨fun ⟨a, b⟩ k hk => ?_, fun a => ⟨fun k hk => a k (by omega), a _ (by simp)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with d | d
      exacts [a k d, (show k = ⟨_, lt⟩ from Fin.ext d) ▸ b]
  · exact (spec_ok _).2 ⟨_, rfl, hr.trans ⟨fun a k => a k (by simp [h.1]), fun a k _ => a k⟩⟩
theorem and_bits_spec (b w : Slice U8) {f f' : Fin K → Bool} (h : AreBits b.val f) (h' : AreBits w.val f') :
    coordinator.and_bits b w ⦃ o => AreBits o.val fun k => f' k && f k ⦄ := by
  unfold coordinator.and_bits coordinator.and_bits_loop
  refine index_loop _ (fun m (o : Slice U8) => AreBits o.val fun k => if k.val < m then f' k && f k else f' k) _ _ _ _ (by simp)
    (by simpa using h') (fun m it it' o hm e ho => ?_) fun it it' o e ho => ?_ <;> unfold coordinator.and_bits_loop.body <;>
    simp only [e, bind_tc_ok, Std.lift]
  · have lt : m.val < K := by simpa [h.1] using hm
    refine spec_bind (slice_index b m (by rw [h.1]; exact lt)) fun u hu => spec_bind (slice_index o m (by rw [ho.1]; exact lt)) fun v hv => ?_
    have e1 := h.2 ⟨_, lt⟩; have e2 := ho.2 ⟨_, lt⟩
    rw [← hu] at e1; rw [← hv] at e2; simp only [lt_irrefl, if_false] at e2
    have l := ho.1
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun k => ?_⟩
    rw [hs, Slice.set_val_eq, set_bit (by omega)]
    split
    · obtain rfl : k = ⟨_, lt⟩ := Fin.ext ‹_›
      simp only [Nat.lt_succ_self, if_true]
      rw [UScalar.val_and, e1, e2]
      cases f ⟨_, lt⟩ <;> cases f' ⟨_, lt⟩ <;> rfl
    · simpa only [show k.val < m.val + 1 ↔ k.val < m.val by omega] using ho.2 k
  · exact (spec_ok _).2 ⟨_, rfl, ho.1, fun k => by simpa [h.1] using ho.2 k⟩
theorem count_ones_spec (hK : K ≤ 256) (b : Slice U8) {f : Fin K → Bool} (h : AreBits b.val f) :
    coordinator.count_ones b ⦃ r => r.val = (Finset.univ.filter (f · = true)).card ⦄ := by
  unfold coordinator.count_ones coordinator.count_ones_loop
  refine count_loop (Slice.len b) (by simpa using h.1) _ _ (fun i it it' c hi e hc => ?_) fun it it' c e => ?_ <;>
    unfold coordinator.count_ones_loop.body <;> simp only [e, bind_tc_ok, Std.lift]
  swap; · rfl
  refine spec_bind (slice_index b i (by rw [h.1]; exact hi)) fun u hu => ?_
  have e1 := h.2 ⟨_, hi⟩
  rw [← hu] at e1
  have e2 : (core.convert.num.FromU64U8.from u).val = u.val := by simp
  have := Bool.toNat_le (f ⟨_, hi⟩)
  refine spec_bind (U64.add_spec (by scalar_tac)) fun c' hc' => (spec_ok _).2 ⟨_, rfl, ?_⟩
  rw [hc', e2, e1]; cases f ⟨_, hi⟩ <;> rfl
theorem first_four_spec (b : Slice U8) {f : Fin K → Bool} (h : AreBits b.val f) :
    coordinator.first_four b ⦃ n o => AreBits o.val (firstFour (f · = true)) ∧ (n.val = 0 ↔ ∀ k, ¬ f k = true) ⦄ := by
  have := big
  let c (i : ℕ) := (Finset.univ.filter fun j : Fin K => j.val < i ∧ f j = true).card
  have next (i) (hi : i < K) : c (i + 1) = c i + (f ⟨i, hi⟩).toNat := by
    simp only [c, Finset.card_filter]
    rw [show (f ⟨i, hi⟩).toNat = ∑ j : Fin K, if j = ⟨i, hi⟩ then (f j).toNat else 0 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : j = ⟨i, hi⟩
    · subst e; cases f ⟨i, hi⟩ <;> simp
    · have : j.val ≠ i := fun a => e (Fin.ext a)
      simp [e, show j.val < i + 1 ↔ j.val < i by omega]
  have ff (i) (hi : i < K) : firstFour (f · = true) ⟨i, hi⟩ = (f ⟨i, hi⟩ && decide (c i < 4)) := by
    refine Bool.eq_iff_iff.2 ?_
    simp only [firstFour, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ => Iff.of_eq (congrArg (· < 4) (congrArg Finset.card ?_))
    ext j; simp [Fin.lt_def]
  unfold coordinator.first_four coordinator.first_four_loop
  refine index_loop _ (fun m (s : Slice U8 × Usize) => (AreBits s.1.val fun k => if k.val < m then firstFour (f · = true) k else f k) ∧
    s.2.val = min 4 (c m)) _ _ _ _ (by simp) ⟨by simpa using h, by simp [c]⟩ ?_ ?_
  · rintro m it it' ⟨o, n⟩ hm e ⟨ho, hn⟩
    unfold coordinator.first_four_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    have lt : m.val < K := by simpa [h.1] using hm
    dsimp only at ho hn
    have l := ho.1
    refine spec_bind (slice_index o m (by omega)) fun u hu => ?_
    have e1 := ho.2 ⟨_, lt⟩
    rw [← hu] at e1; simp only [lt_irrefl, if_false] at e1
    have e2 : (u &&& core.convert.num.FromU8Bool.from (decide (n < 4#usize))).val = (firstFour (f · = true) ⟨_, lt⟩).toNat := by
      have a : n < 4#usize ↔ c m.val < 4 := by rw [UScalar.lt_equiv, hn]; simp
      rw [UScalar.val_and, e1, ff]
      by_cases d : c m.val < 4 <;> cases f ⟨_, lt⟩ <;> simp [a, d, core.convert.num.FromU8Bool.from]
    step as ⟨s, hs⟩
    refine spec_bind (slice_index s m (by simp [hs]; omega)) fun w hw => ?_
    rw [hs, Slice.set_val_eq, set_bit (by omega), if_pos rfl] at hw
    have e3 : (core.convert.num.FromUsizeU8.from w).val = (firstFour (f · = true) ⟨_, lt⟩).toNat := by rw [← e2, ← hw]; simp
    have := Bool.toNat_le (firstFour (f · = true) ⟨_, lt⟩)
    refine spec_bind (Usize.add_spec (by omega)) fun n' hn' => (spec_ok _).2 ⟨_, rfl, ⟨by simp [hs, l], fun k => ?_⟩, ?_⟩
    · rw [hs, Slice.set_val_eq, set_bit (by omega)]
      split
      · obtain rfl : k = ⟨_, lt⟩ := Fin.ext ‹_›
        simp only [Nat.lt_succ_self, if_true]; exact e2
      · simpa only [show k.val < m.val + 1 ↔ k.val < m.val by omega] using ho.2 k
    · show n'.val = _
      rw [hn', e3, hn, next _ lt, ff]
      by_cases d : c m.val < 4 <;> cases f ⟨_, lt⟩ <;> simp [d] <;> omega
  · rintro it it' ⟨o, n⟩ e ⟨ho, hn⟩
    unfold coordinator.first_four_loop.body
    simp only [e, bind_tc_ok]
    have lb : (Slice.len b).val = K := by simpa using h.1
    rw [lb] at ho hn
    refine (spec_ok _).2 ⟨_, rfl, ⟨ho.1, fun k => by simpa using ho.2 k⟩, ?_⟩
    show n.val = 0 ↔ _
    rw [show n.val = _ from hn, show min 4 (c K) = 0 ↔ c K = 0 by omega]
    simp [c, Finset.filter_eq_empty_iff]
/-- The bytes are accept bits whose set bits have picks. -/
def Flags (p : Fin K → Option Pick) (b : Bytes) : Prop := ∃ f, b = flagBytes f ∧ ∀ k : Fin K, f k → (p k).isSome
theorem read_bits_spec (hK : ρ.K ≤ 256) (b : Slice U8) (j : U16) (picks : Slice (Option rime.steer.Pick)) (w : Slice U8) {f' : Fin ρ.K → Bool}
    (h' : AreBits w.val f') {mu W p} (hp : ArePicks g picks.val mu W p) : coordinator.read_bits b j picks w ⦃ r o =>
      if Flags p (bytes b.val) then r = .Ok () ∧ ∃ f, bytes b.val = flagBytes f ∧ AreBits o.val fun k => f' k && f k else r = .Err (.Party j) ⦄ := by
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  unfold coordinator.read_bits
  refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind (codes_at (K := ρ.K) r b _ (by simpa using h'.1) hK (by omega)) ?_
  rw [r0, List.drop_zero]
  rintro ⟨u, r2⟩ ⟨e2, ⟨v, f, rfl, f1, ⟨rest, f2⟩, f3⟩ | ⟨rfl, c⟩⟩
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]
    exact (if_neg fun ⟨f, e, _⟩ => c f ⟨[], by simp [e]⟩).mpr (by rw [r1])
  refine try_ok _ _ (spec_bind (reader_done_spec r2 b) fun u hu => ?_)
  dsimp only at e2 f3
  have lr := congrArg List.length f2
  rw [List.length_append, flagBytes_length] at lr
  split_ifs at hu with c <;> subst hu
  · have e : bytes b.val = flagBytes f := by rw [← f2, List.length_eq_zero_iff.1 (show rest.length = 0 by omega), List.append_nil]
    refine try_ok _ _ (spec_bind (all_picked_spec _ picks (by rw [deref_val]; exact f1) hp) fun q hq => ?_)
    cases q
    · refine (spec_ok _).2 ((if_neg fun ⟨f₁, e₁, a⟩ => ?_).mpr rfl)
      obtain rfl := flagBytes_inj (e.symm.trans e₁)
      exact nomatch hq.2 a
    · exact spec_bind (and_bits_spec _ w (by rw [deref_val]; exact f1) h') fun o ho =>
        (spec_ok _).2 ((if_pos ⟨f, e, hq.1 rfl⟩).mpr ⟨rfl, f, e, ho⟩)
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]
    refine (if_neg fun ⟨f₁, e₁, _⟩ => c ?_).mpr (by rw [e2, r1])
    have := congrArg List.length e₁
    rw [flagBytes_length] at this; omega
theorem read_all_bits_spec (hK : ρ.K ≤ 256) (v : Slice (alloc.vec.Vec U8)) (ms : Slice U16) (picks : Slice (Option rime.steer.Pick)) (w : Slice U8)
    (hv : v.val.length = ρ.t) (hm : ms.val.length = ρ.t) (h' : AreBits w.val fun _ : Fin ρ.K => true) {mu W p} (hp : ArePicks g picks.val mu W p) :
    coordinator.read_all_bits v ms picks w ⦃ r o => ∃ fine e, Verdict ρ.t (fun m => Flags p (bytes (v.val[m]!).val)) (fun m => .Party ms.val[m]!) fine e ∧
      if fine then r = .Ok () ∧ ∃ f : ℕ → Fin ρ.K → Bool, (∀ m < ρ.t, bytes (v.val[m]!).val = flagBytes (f m)) ∧
        AreBits o.val fun k => decide (∀ m < ρ.t, f m k) else r = .Err e ⦄ := by
  unfold coordinator.read_all_bits coordinator.read_all_bits_loop
  refine spec_bind (try_loop _ _ (fun m => Flags p (bytes (v.val[m]!).val)) (fun m => .Party ms.val[m]!)
    (fun i (o : Slice U8) => ∃ f : ℕ → Fin ρ.K → Bool, (∀ m < i, bytes (v.val[m]!).val = flagBytes (f m)) ∧
      AreBits o.val fun k => decide (∀ m < i, f m k)) _ _ ⟨fun _ _ => true, by simp, by simpa using h'⟩ ?_ ?_ ?_) ?_
  · rintro i it it' s e hi nx ⟨f, f1, f2⟩
    have hi : i.val < ρ.t := by simpa [hm] using hi
    unfold coordinator.read_all_bits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from nx]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i (by omega)) fun a ha => spec_bind (slice_index _ i (by omega)) fun j hj =>
      spec_bind (read_bits_spec hK _ j picks s f2 hp) ?_
    rintro ⟨r, o⟩ hr
    dsimp only [uncurry'] at hr
    rw [deref_val, ha] at hr
    split_ifs at hr with c
    · obtain ⟨rfl, f', a1, a2⟩ := hr
      refine (spec_ok _).2 (.inl ⟨c, _, rfl, Function.update f i.val f', fun m hm => ?_, a2.1, fun k => (a2.2 k).trans (congrArg _ ?_)⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with d | d
        · rw [Function.update_of_ne d.ne]; exact f1 m d
        · rw [d, Function.update_self]; exact a1
      · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Nat.forall_lt_succ_right, Function.update_self]
        exact and_congr_left' (forall₂_congr fun m hm => by rw [Function.update_of_ne hm.ne])
    · subst hr; exact (spec_ok _).2 (.inr ⟨c, _, by rw [hj]⟩)
  · intro i it it' s e nx
    unfold coordinator.read_all_bits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from nx]; simp
  · rintro it it' ⟨s, f, e⟩ nx
    unfold coordinator.read_all_bits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from nx]; simp
  · rintro ⟨s, f, e⟩ ⟨a, b⟩
    have l : (Slice.len ms).val = ρ.t := by simpa using hm
    rw [l] at a b
    cases f
    · exact (spec_ok _).2 ⟨_, e, a, by simp⟩
    · exact (spec_ok _).2 ⟨_, e, a, (if_pos rfl).mpr ⟨rfl, b rfl⟩⟩
theorem others_spec (v : Slice (alloc.vec.Vec U8)) (i : Usize) (tail : Slice U8) {L : List (Fin ρ.n)} (hL : L.Nodup) {F : Fin ρ.n → Bytes} {j}
    (hv : owned v.val = L.map F) (hj : L[i.val]? = some j) (hl : ∀ l, (F l).length + tail.val.length ≤ Usize.max) :
    coordinator.others v i tail ⦃ r => owned r.val = (L.filter (·.val + 1 ≠ j.val + 1)).map fun l => F l ++ bytes tail.val ⦄ := by
  have lv : v.val.length = L.length := by simpa [owned] using congrArg List.length hv
  unfold coordinator.others coordinator.others_loop
  refine index_loop _ (fun m (o : alloc.vec.Vec (alloc.vec.Vec U8)) => o.val.length ≤ m ∧
    owned o.val = ((L.take m).filter (·.val + 1 ≠ j.val + 1)).map fun l => F l ++ bytes tail.val) _ _ _ _ (by simp) (by simp [owned])
    (fun m it it' o hm e ⟨h1, h2⟩ => ?_) fun it it' o e ⟨_, h2⟩ => ?_ <;> unfold coordinator.others_loop.body <;> simp only [e, bind_tc_ok]
  · have lt : m.val < L.length := by simpa [lv] using hm
    refine spec_bind (slice_index v m (by omega)) fun a ha => ?_
    have ea : bytes a.val = F L[m.val] := by
      have := List.getElem_of_eq hv (i := m.val) (by simpa [owned, lv] using lt)
      rw [ha, getElem!_pos v.val _ (by omega)]; simpa [owned] using this
    have same : m.val = i.val ↔ L[m.val] = j := by
      obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      exact (hL.getElem_inj_iff).symm
    unfold coordinator.put_other
    rw [List.take_succ_eq_append_getElem lt, List.filter_append, List.map_append, ← h2]
    by_cases c : m.val = i.val
    · rw [if_neg (by simp; scalar_tac), bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [same.1 c]⟩
    · rw [if_pos (by simp; scalar_tac)]
      have la : a.val.length = (F L[m.val]).length := by rw [← ea, Rust.bytes_length]
      have := hl L[m.val]
      refine spec_bind (spec_bind (pack_join_spec _ _ (by simp only [Slice.length, deref_val]; omega)) fun u hu =>
        spec_mono (alloc.vec.Vec.push_spec o u (by scalar_tac)) fun o' ho' => (show o'.val = o.val ++ [u] ∧ _ from ⟨ho', hu⟩).imp id id |>.elim
          fun a b => (⟨u, a, b⟩ : ∃ u : alloc.vec.Vec U8, o'.val = o.val ++ [u] ∧ u.val = _)) ?_
      rintro o' ⟨u, h3, h4⟩
      have ne : L[m.val].val ≠ j.val := fun d => c (same.2 (Fin.ext d))
      exact (spec_ok _).2 ⟨_, rfl, by simp [h3]; omega, by simp [h3, owned, h4, ne, ea, bytes_append]⟩
  · exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp [lv])]⟩

/-! ## The calls -/
theorem flagged_spec (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.flagged x y v ⦃ r x' => if Form.mode ≠ .flags then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 3 v r x' (fun _ b => ∃ f, b = flagBytes f ∧ ∀ k : Fin ρ.K, f k → (t.pick O g k).isSome)
      (∀ f : Fin ρ.n → Fin ρ.K → Bool, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = flagBytes (f j)) →
        let all k := ∀ j ∈ t.S.1, f j k
        Gives r (fun out => out.map (owned ·.val) = if ∀ k, ¬ all k then none else
          some ((listOf t.S.1).map fun j => (t.hd j).bytes ++ flagBytes (firstFour all))) ∧
          R.desk g x' { t with stage := 4, want := firstFour all, passed := (Finset.univ.filter all).card }) ⦄ := by
  obtain ⟨t2, tn, -, -, k256, -⟩ := sizes ρ hr.mem
  have := big
  unfold coordinator.Session.flagged AtStage
  rw [hR, form_at hr, bind_tc_ok, flags_ne, bind_tc_ok]
  by_cases md : Form.mode ≠ .flags
  · rw [if_pos (by simp [md])]; exact (spec_ok _).2 ((if_pos md).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  rw [if_neg (by simp [md])]
  simp only [if_neg md]
  rw [ready_at h hg, bind_tc_ok]
  by_cases c0 : t.stage ≠ 3 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 3 ∧ v.val.length = ρ.t := by simpa using c0
  have hp : ArePicks g x.picks.val (t.mu O g) t.opened (t.pick O g) :=
    cut_all (h.want s0.le (by rw [not_not.1 md]; nofun)) (t.pick O g) ▸ h.picks.1 s0
  refine try_ok _ _ (spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun w hw => ?_)
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (read_all_bits_spec k256 v _ _ w.slice hv (by rw [deref_val]; exact parties_len h.members) (ones_bits hr.attempts hw.1)
    (by rw [deref_val]; exact hp)) ?_
  rintro ⟨r, o⟩ ⟨fine, e, hw, ha⟩
  rw [deref_val] at hw
  refine Rime.Tie.Heard.heard_bind ?_
  rw [hw.judging h.members fun m hm => by rw [entry_at hv hm, not_not]; rfl]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [Verdict, if_pos rfl] at hw
  obtain ⟨rfl, f₀, f1, f2⟩ := (if_pos rfl).mp ha
  have p0 : x.passed.val = 0 := h.passed.1.trans (h.passed.2 (by omega))
  refine try_ok _ _ (spec_bind (count_ones_spec k256 _ (by rw [deref_val]; exact f2)) fun n hn => ?_)
  have : n.val ≤ ρ.K := by rw [hn]; exact (Finset.card_filter_le ..).trans (by simp)
  refine spec_bind (U64.add_spec (by scalar_tac)) fun n' hn' => spec_bind (first_four_spec _ f2) ?_
  rintro ⟨c, o'⟩ ⟨b1, b2⟩
  refine spec_bind (flags_spec _ k256 _ (by rw [deref_val]; exact b1)) fun list hl => ?_
  have ll : list.val.length = (ρ.K + 7) / 8 := by rw [← Rust.bytes_length, hl, flagBytes_length]
  have same (f : Fin ρ.n → Fin ρ.K → Bool) (hf : ∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = flagBytes (f j)) :
      (fun k => decide (∀ m < ρ.t, f₀ m k) = true) = fun k => ∀ j ∈ t.S.1, f j k := funext fun k => propext <| by
    have at' (m) (hm : m < (listOf t.S.1).length) : f₀ m = f (listOf t.S.1)[m] :=
      flagBytes_inj ((f1 m (count t.S ▸ hm)).symm.trans ((entry_at hv hm).symm.trans (hf _ (mem_at hm))))
    rw [decide_eq_true_eq]
    refine ⟨fun a j hj => ?_, fun a m hm => at' m (count t.S ▸ hm) ▸ a _ (mem_at _)⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
    exact at' m hm ▸ a m (count t.S ▸ hm)
  have picked (k) (a : firstFour (fun k => decide (∀ m < ρ.t, f₀ m k) = true) k = true) : (t.pick O g k).isSome := by
    obtain ⟨f, e, b⟩ := hw 0 (by omega)
    obtain rfl := flagBytes_inj ((f1 0 (by omega)).symm.trans e)
    simp only [firstFour, decide_eq_true_eq] at a
    exact b k (a.1 0 (by omega))
  have desk : IsDesk O g { x with stage := 4#u8, wanted := ⟨o'⟩, passed := n' } { t with
      stage := 4, want := firstFour fun k => decide (∀ m < ρ.t, f₀ m k) = true
      passed := (Finset.univ.filter fun k => decide (∀ m < ρ.t, f₀ m k) = true).card } :=
    ⟨rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, by simp⟩, ⟨by show n'.val = _; rw [hn', p0, hn, zero_add], by simp⟩,
      fun _ => h.commits (by omega), fun _ => h.text (by omega), by simp, fun _ => ⟨hp, picked, b1⟩, by simp⟩
  refine spec_ite (fun d => (spec_ok _).2 fun f hf => ?_) fun d => spec_bind (addressed_spec _ _ (by rw [deref_val]; omega)) fun out ho =>
    (spec_ok _).2 fun f hf => ?_
  · have no : ∀ k, ¬ ∀ j ∈ t.S.1, f j k = true := fun k => congrFun (same f hf) k ▸ b2.1 (by rw [d]; rfl) k
    simp only [if_pos no, ← same f hf]
    exact ⟨⟨_, rfl, rfl⟩, by convert desk⟩
  · have no : ¬ ∀ k, ¬ ∀ j ∈ t.S.1, f j k = true := fun a => d (UScalar.eq_of_val_eq (b2.2 fun k => (congrFun (same f hf) k).symm ▸ a k))
    simp only [if_neg no, ← same f hf]
    refine ⟨⟨_, rfl, congrArg some ?_⟩, by convert desk⟩
    show owned out.val = _
    rw [ho, deref_val, deref_val, hl, show (fun a : Array U8 64#usize => bytes a.val ++ _) = (· ++ _) ∘ (bytes ·.val) from rfl,
      ← List.map_map, h.handles, List.map_map]; rfl

theorem first_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t)
    (v : Slice (alloc.vec.Vec U8)) (i : U16) : coordinator.Session.revealed_first x y v i ⦃ r x' =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    if Form.mode ≠ .wanted ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 2 v r x' (fun j b => b.length = 48 ∧ (hs O (.commit g.gid j (sd j))).1 = t.cm j)
      (∀ j : Fin ρ.n, j.val + 1 = i.val → Gives r (fun out => bytes out.val = signBytes (t.hd j) t.S sd ++ flagBytes fun _ : Fin ρ.K => true) ∧
        R.desk g x' { t with stage := 6, pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2, sd := sd, near := i.val }) ⦄ := by
  have hr := hy.row
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  have := big
  unfold coordinator.Session.revealed_first AtStage
  rw [hR]
  dsimp only
  rw [ready_at h hy.gid, bind_tc_ok]
  by_cases c0 : t.stage ≠ 2 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]
    simp only [uncurry', if_pos c0, ite_self]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 2 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ (spec_bind (has_spec _ _) fun q hq => ?_)
  have has : q = true ↔ ∃ j ∈ t.S.1, j.val + 1 = i.val := by
    rw [hq, Bool.and_eq_true, decide_eq_true_eq, show x.s.val = setNo t.S.1 from h.set, testBit_setNo]
    exact ⟨fun ⟨a, b, c⟩ => ⟨_, c, by dsimp only; omega⟩, fun ⟨j, a, b⟩ => ⟨by omega, by omega, by
      rwa [show (⟨i.val - 1, _⟩ : Fin ρ.n) = j from Fin.ext (by dsimp only; omega)]⟩⟩
  by_cases c1 : Form.mode ≠ .wanted ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val
  · rw [if_neg fun a => by
      obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 a
      obtain ⟨j, b1, b2⟩ := has.1 a2
      exact c1.elim (fun n => n (by simpa [hr.wanted] using a1)) fun n => n j b1 b2]
    exact (spec_ok _).2 ((if_pos c1).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  simp only [if_neg c1]
  obtain ⟨md, j, hj, ej⟩ : Form.mode = .wanted ∧ ∃ j ∈ t.S.1, j.val + 1 = i.val := by simpa using c1
  rw [if_pos (by simp [hr.wanted, md, has.2 ⟨j, hj, ej⟩])]
  refine spec_bind (open_all_spec hX hy h (by omega) v hv) ?_
  rintro r ⟨fine, w, hw, ha⟩
  refine Rime.Tie.Heard.heard_bind ?_
  rw [hw.judging h.members fun m hm => ⟨fun a => not_not.2 (a hm), fun a _ => not_not.1 a⟩]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  obtain ⟨pads, out, rfl, -, ho⟩ := (if_pos rfl).mp ha
  have ho : out.val.map (bytes ·.val) = _ := ho
  have lo : out.val.length = ρ.t := by simpa [t.S.2] using congrArg List.length ho
  obtain ⟨lr, er⟩ := List.getElem?_eq_some_iff.1 (listOf_rank hj)
  refine try_ok _ _ (spec_bind (place_model h.set (i := j) ej.symm) fun p hp => spec_bind (vec_index _ p (by rw [lo, hp, ← count t.S]; exact lr))
    fun a ha => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun w hw => spec_bind (flags_spec _ k256 _
      (by rw [deref_val]; exact ones_bits hr.attempts hw.1)) fun list hl => ?_)
  have ea : bytes a.val = signBytes (t.hd j) t.S fun j => fix 48 (entry v.val (listOf t.S.1) j) := by rw [ha, hp, map_at ho lr, er]
  have la : a.val.length = 64 + 48 * ρ.t := by
    rw [← Rust.bytes_length, ea, signBytes, List.length_append, row_length, listOf_length, t.S.2, length_B]
  have ll : list.val.length = (ρ.K + 7) / 8 := by rw [← Rust.bytes_length, hl, flagBytes_length]
  refine spec_bind (pack_join_spec _ _ (by simp only [Slice.length, deref_val]; omega)) fun u hu => (spec_ok _).2 fun j' ej' => ?_
  obtain rfl : j' = j := Fin.ext (by omega)
  exact ⟨⟨_, rfl, by show bytes u.val = _; rw [hu, deref_val, deref_val, bytes_append, ea, hl]⟩, rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles,
    ⟨h.made.1, fun _ => h.made.2 (by omega)⟩, ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => h.commits (by omega),
    fun _ => h.text (by omega), by simp, by simp, fun _ => ⟨_, hj, md, ej.symm, hp, ho⟩⟩

theorem steered_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s2 : 2 ≤ t.stage) (c : wanted.Picks) {z pad all}
    (hc : IsPicked O g c z pad all) : coordinator.Session.steered x y c ⦃ r => r = true ↔
      z.mu = t.mu O g ∧ Encoding.members z.S.1 (z.commits ·) = Encoding.members t.S.1 (t.cm ·) ∧ z.sum = t.sum ⦄ := by
  obtain ⟨c1, c2, -⟩ := h.commits (by omega)
  obtain ⟨x1, x2, x3, x4⟩ := h.text s2
  obtain ⟨-, e1, e2, e3, -⟩ := hc
  have lc : x.ctx.val.length < 256 := by rwa [← x1, Rust.bytes_length] at x3
  have lm : x.msg.val.length + 2 ^ 22 ≤ Usize.max := by rwa [← x2, Rust.bytes_length] at x4
  unfold coordinator.Session.steered
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (mu_spec hX hy _ _ (by rwa [deref_val]) (by simp only [deref_val]; omega)) fun mu hmu => spec_bind (same_spec _ _)
    fun a ha => spec_bind (same_spec _ _) fun b hb => spec_bind (same_spec _ _) fun e he => (spec_ok _).2 ?_
  have inj {u v : List U8} : u = v ↔ bytes u = bytes v := ⟨congrArg bytes, fun e => Rust.bytes_injective e⟩
  rw [deref_val, deref_val, x1, x2] at hmu
  rw [Bool.and_eq_true, Bool.and_eq_true, ha, hb, he, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, to_slice_val, to_slice_val,
    deref_val, deref_val, deref_val, deref_val, inj, inj (u := c.cms.val), inj (u := c.sum.val), e1, e2, e3, hmu, c1, c2, and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨wraps_inj, congrArg wraps⟩)
theorem follow_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t)
    (b : Slice U8) (c : wanted.Picks) (z pad all) (hc : dig c.gid = g.gid → IsPicked O g c z pad all) :
    coordinator.Session.follow x y b c ⦃ r x' => if t.stage ≠ 6 ∨ dig c.gid ≠ g.gid then Refuses r .refused ∧ R.desk g x' t else
      ((∀ (want : Fin ρ.K → Bool) rest, bytes b.val ≠ flagBytes want ++ rest) → Refuses r (sender t.near b) ∧ R.desk g x' t) ∧
      ∀ want rest, bytes b.val = flagBytes want ++ rest → let t' : Desk φ κ := { t with pad := pad }
        if z.mu = t.mu O g ∧ Encoding.members z.S.1 (z.commits ·) = Encoding.members t.S.1 (t.cm ·) ∧ z.sum = t.sum ∧
            ∀ k, want k → (cut all (t'.pick O g) k).isSome then
          Gives r (fun out => out.map (owned ·.val) = if ∀ k, ¬ want k then none else
            some (((listOf t.S.1).filter (·.val + 1 ≠ t.near)).map fun j => signBytes (t.hd j) t.S t.sd ++ flagBytes want)) ∧
            R.desk g x' { t' with stage := if ∀ k, ¬ want k then 5 else 3, want := want
                                  made := (Finset.univ.filter fun k => (cut all (t'.pick O g) k).isSome).card }
        else Refuses r (sender t.near b) ∧ R.desk g x' t ⦄ := by
  have hr := hy.row
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  have := big
  unfold coordinator.Session.follow
  rw [hR]
  dsimp only
  rw [ready_for_eq, if_pos (h.gid.trans hy.gid.symm), ready_spec, bind_tc_ok, h.stage]
  by_cases s6 : t.stage = 6
  swap
  · rw [if_pos (.inl s6)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_pos (.inl s6)).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by simp [s6])]
  refine try_ok _ _ ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (same_spec _ _) fun q hq => ?_
  have same : q = true ↔ dig c.gid = g.gid := by
    rw [hq, decide_eq_true_eq, to_slice_val, to_slice_val, ← hy.gid, ← inj_B, dig_bytes, dig_bytes]
    exact ⟨congrArg bytes, fun e => Rust.bytes_injective e⟩
  cases q
  · exact (spec_ok _).2 ((if_pos (.inr fun e => nomatch same.2 e)).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  have c0 : ¬ (t.stage ≠ 6 ∨ dig c.gid ≠ g.gid) := by simp [s6, same.1 rfl]
  simp only [if_neg c0, if_true]
  replace hc := hc (same.1 rfl)
  obtain ⟨j, hj, md, near, loc, wait⟩ := h.picks.2.2 s6
  obtain ⟨lr, er⟩ := List.getElem?_eq_some_iff.1 (listOf_rank hj)
  refine spec_bind (vec_index _ _ (by rw [parties_len h.members, loc, ← count t.S]; exact lr)) fun a ha => ?_
  have ea : a.val = t.near := by
    have := party_at h.members lr
    rw [er] at this; rw [ha, loc, near]; exact this
  rw [Rime.Tie.Heard.sender_eq, bind_tc_ok]
  replace ea : why (Rime.Tie.Heard.sent a b) = sender t.near b := by rw [← ea]; exact why_sent ..
  refine spec_bind (read_want_spec (K := ρ.K) b _ _ hr.attempts k256 _ (by simp)) ?_
  rw [show (0#usize).val = 0 from rfl, List.drop_zero]
  rintro r (⟨w, f, rfl, f1, rest, f2⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => ⟨⟨_, rfl, ea⟩, h⟩, fun want rest e => absurd ⟨rest, e.symm⟩ (no want)⟩
  have sole (want rest') (e : bytes b.val = flagBytes want ++ rest') : want = f :=
    flagBytes_inj (List.append_inj (e.symm.trans f2.symm) (by simp)).1
  refine try_ok _ _ (spec_bind (steered_spec hX hy h (by omega) c hc) fun q hq => ?_)
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ⟨fun a => absurd f2.symm (a _ _), fun want rest' e => ?_⟩
  swap
  · obtain rfl := sole want rest' e
    rw [if_neg fun a => d (hq.2 ⟨a.1, a.2.1, a.2.2.1⟩)]; exact ⟨⟨_, rfl, ea⟩, h⟩
  obtain ⟨n1, n2, n3⟩ := hq.1 d
  have hp : ArePicks g c.all.val (t.mu O g) ({ t with pad := pad } : Desk φ κ).opened
      (cut all (({ t with pad := pad } : Desk φ κ).pick O g)) := by
    have := hc.2.2.2.2
    rw [Masked.picks, value_each] at this
    rw [n1, n3] at this
    unfold Desk.pick Desk.opened Desk.mu Desk.sum
    unfold Desk.mu Desk.sum at this
    exact this
  refine spec_bind (all_picked_spec _ _ (by rw [deref_val]; exact f1) (by rw [deref_val]; exact hp)) fun q' hq' => ?_
  refine spec_ite (fun d' => ?_) fun d' => (spec_ok _).2 ⟨fun a => absurd f2.symm (a _ _), fun want rest' e => ?_⟩
  swap
  · obtain rfl := sole want rest' e
    rw [if_neg fun a => d' (hq'.2 a.2.2.2)]; exact ⟨⟨_, rfl, ea⟩, h⟩
  have fine := hq'.1 d'
  have m0 : x.made.val = 0 := h.made.1.trans (h.made.2 (.inr s6))
  refine spec_bind (count_picks_spec k256 (by rw [deref_val]; exact hp)) fun n hn => ?_
  have : n.val ≤ ρ.K := by rw [hn]; exact (Finset.card_filter_le ..).trans (by simp)
  refine spec_bind (U64.add_spec (by scalar_tac)) fun n' hn' => spec_bind (Sess.keep_spec _ c.all.slice (by rw [deref_val]; exact f1) hp) fun o ho =>
    spec_bind (count_ones_spec k256 _ (by rw [deref_val]; exact f1)) fun e he => ?_
  have twice : cut f (cut all (({ t with pad := pad } : Desk φ κ).pick O g)) = cut f (({ t with pad := pad } : Desk φ κ).pick O g) :=
    funext fun k => by
      have := fine k
      unfold cut at this ⊢
      split_ifs at this ⊢ <;> simp_all
  rw [twice] at ho
  have none' : e.val = 0 ↔ ∀ k, ¬ f k = true := by rw [he]; simp [Finset.filter_eq_empty_iff]
  have made : n'.val = (Finset.univ.filter fun k => (cut all (({ t with pad := pad } : Desk φ κ).pick O g) k).isSome).card := by
    rw [hn', m0, hn, zero_add]
  refine spec_ite (fun d => (spec_ok _).2 ⟨fun a => absurd f2.symm (a _ _), fun want rest' e => ?_⟩) fun d =>
    spec_bind (flags_spec _ k256 _ (by rw [deref_val]; exact f1)) fun list hl => ?_
  · obtain rfl := sole want rest' e
    have a := none'.1 (by rw [d]; rfl)
    rw [if_pos ⟨n1, n2, n3, fine⟩]
    simp only [if_pos a]
    exact ⟨⟨_, rfl, rfl⟩, rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨made, by simp⟩, ⟨h.passed.1, by simp⟩,
      fun _ => h.commits (by omega), fun _ => h.text (by omega), by simp⟩
  have ll : list.val.length = (ρ.K + 7) / 8 := by rw [← Rust.bytes_length, hl, flagBytes_length]
  refine spec_bind (others_spec _ _ _ (listOf_nodup t.S.1) (j := j) (by rw [deref_val]; exact wait) (by rw [loc]; exact listOf_rank hj) fun l => by
    rw [signBytes, List.length_append, row_length, count t.S, length_B, deref_val]; omega) fun out hout =>
    (spec_ok _).2 ⟨fun a => absurd f2.symm (a _ _), fun want rest' e => ?_⟩
  obtain rfl := sole want rest' e
  have a : ¬ ∀ k, ¬ want k = true := fun a => d (UScalar.eq_of_val_eq (none'.2 a))
  rw [if_pos ⟨n1, n2, n3, fine⟩]
  simp only [if_neg a]
  exact ⟨⟨_, rfl, congrArg some (by show owned out.val = _; rw [hout, deref_val, hl, near])⟩, rfl, fun _ n => absurd md n, h.bound, h.gid, h.set, h.members, h.handles,
    ⟨made, by simp⟩, ⟨h.passed.1, fun _ => h.passed.2 (.inr s6)⟩, fun _ => h.commits (by omega), fun _ => h.text (by omega),
    fun _ => ho, by simp, by simp⟩
theorem test_early_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (i : U16) (c : Slice U8) (n : Usize)
    (hn : n.val = 48) : coordinator.Session.test_early x y i c n ⦃ r =>
      if t.stage ≠ 2 ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val then r = .Err .Refused else ∀ j : Fin ρ.n, j.val + 1 = i.val →
        if c.length = 48 ∧ (hs O (.commit g.gid j (fixed 48 c.val))).1 = t.cm j then r = .Ok () else r = .Err (Rime.Tie.Heard.sent i c) ⦄ := by
  unfold coordinator.Session.test_early
  dsimp only
  rw [ready_for_eq, if_pos (h.gid.trans hy.gid.symm), ready_spec, bind_tc_ok, h.stage]
  by_cases s2 : t.stage = 2
  swap
  · rw [if_pos (.inl s2)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok]; exact (if_pos (.inl s2)).mpr rfl
  rw [if_neg (by simp [s2])]
  refine try_ok _ _ (spec_bind (has_spec _ _) fun q hq => ?_)
  have has : q = true ↔ ∃ j ∈ t.S.1, j.val + 1 = i.val := by
    rw [hq, Bool.and_eq_true, decide_eq_true_eq, show x.s.val = setNo t.S.1 from h.set, testBit_setNo]
    exact ⟨fun ⟨a, b, c⟩ => ⟨_, c, by dsimp only; omega⟩, fun ⟨j, a, b⟩ => ⟨by omega, by omega, by
      rwa [show (⟨i.val - 1, _⟩ : Fin ρ.n) = j from Fin.ext (by dsimp only; omega)]⟩⟩
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ((if_pos (.inr fun j a b => d (has.2 ⟨j, a, b⟩))).mpr rfl)
  obtain ⟨j, hj, ej⟩ := has.1 d
  have c0 : ¬ (t.stage ≠ 2 ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val) := fun a => a.elim (· s2) fun a => a j hj ej
  simp only [if_neg c0]
  refine spec_ite (fun l => ?_) fun l => ?_
  · rw [Rime.Tie.Heard.sender_eq, bind_tc_ok]; exact (spec_ok _).2 fun _ _ => (if_neg fun a => by have := a.1; scalar_tac).mpr rfl
  obtain ⟨lr, er⟩ := List.getElem?_eq_some_iff.1 (listOf_rank hj)
  rw [h.bound, if_neg (by simp)]
  refine spec_bind (place_model h.set (i := j) ej.symm) fun p hp => spec_bind (opens_spec hX hy h (by omega) p (hp ▸ lr) c) fun r hr => ?_
  have ep : (listOf t.S.1)[p.val]'(hp ▸ lr) = j := by simp only [hp, er]
  rw [ep] at hr
  split at hr
  · obtain ⟨_, rfl, -⟩ := hr
    exact try_ok _ _ ((spec_ok _).2 fun j' e => by obtain rfl : j' = j := Fin.ext (by omega); exact (if_pos ‹_›).mpr rfl)
  · subst hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok]
    intro j' e
    obtain rfl : j' = j := Fin.ext (by omega)
    refine (if_neg ‹_›).mpr ?_
    rw [Rime.Tie.Heard.sent_of (by scalar_tac)]
    refine congrArg (fun u => core.result.Result.Err (Abort.Party u)) (UScalar.eq_of_val_eq ?_)
    have := party_at h.members lr
    rw [er] at this; rw [hp, ← ej]; exact this
end Rime.Mldsa87.MaskedForm.Tie.Coord
