import Refine.RimeSeeded.Proof.Coordinator.Revealed
import Refine.RimeSeeded.Proof.Combine
/-! # coordinator.rs: accept bits, responses and the signature -/
noncomputable section
namespace Rime.Tie.Seeded.Signing.Coord
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Tie.Coord
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {K : ℕ}
variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}
export Rime.Tie.Sess (AreBits)
variable {all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec Poly)))}
/-- A list of K bits at the reader's place. -/
theorem codes_at (r : pack.Reader) (b : Slice U8) (n : Usize) (hn : n.val = K) (hK : K ≤ 480) (h : r.at.val ≤ b.length) :
    pack.Reader.codes r b 1#usize n ⦃ z => z.2.refusal = r.refusal ∧
      ((∃ v f, z.1 = .Ok v ∧ AreBits v.val f ∧ flagBytes (K := K) f <+: (bytes b.val).drop r.at.val ∧ z.2.at.val = r.at.val + (K + 7) / 8) ∨
        (z.1 = .Err r.refusal ∧ ∀ f : Fin K → Bool, ¬ flagBytes f <+: (bytes b.val).drop r.at.val)) ⦄ := by
  refine spec_mono (reader_codes_spec r b _ n h (.inl rfl) (by omega)) ?_
  rintro ⟨z, r'⟩ ⟨e, h2⟩
  have one : (1#usize).val = 1 := rfl
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  dsimp only at h2
  rw [one, hn, one_mul] at h2
  refine ⟨e, ?_⟩
  split_ifs at h2 with c d
  · obtain ⟨h3, v, rfl, hv⟩ := h2
    have := flagBytes_of (K := K) (((bytes b.val).drop r.at.val).take ((K + 7) / 8)) (by rw [List.length_take, List.length_drop]; omega)
      (by rwa [one_mul])
    refine .inl ⟨v, _, rfl, ⟨by simpa using congrArg List.length hv, fun k => ?_⟩, this.symm ▸ List.take_prefix .., h3⟩
    have e := congrArg (·[k.val]!) hv
    have l : k.val < v.val.length := by have := congrArg List.length hv; simp at this; rw [this]; exact k.isLt
    simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_range k.isLt,
      Option.map_some, Option.getD_some] at e ⊢
    rw [e]
    generalize Rust.number _ / _ = w
    rcases Nat.mod_two_eq_zero_or_one w with c | c <;> simp [c]
  · refine .inr ⟨h2.2, fun f hf => d ?_⟩
    rw [← flagBytes_length f, ← List.prefix_iff_eq_take.1 hf]; simpa using flags_lt f
  · exact .inr ⟨h2.1, fun f hf => c (by have := hf.length_le; simp at this ⊢; omega)⟩
theorem flags_spec (b : Slice U8) {K : ℕ} (hK : K ≤ 480) (f : Fin K → Bool) (hb : b.val.length = K ∧ ∀ k : Fin K, (b.val[k.val]!).val = (f k).toNat) :
    pack.put_codes b 1#usize ⦃ o => bytes o.val = flagBytes f ⦄ := by
  have := big
  refine spec_mono (pack_put_codes_spec b 1#usize (.inl rfl) (fun u hu => ?_) (by simp [hb.1]; omega)) fun o e => ?_
  · obtain ⟨k, hk, rfl⟩ := mem_get hu
    rw [hb.2 ⟨k, hb.1 ▸ hk⟩]; exact Bool.toNat_lt _
  · rw [e, flagBytes_le, joined, Slice.length, hb.1, show (1#usize).val = 1 from rfl, one_mul, Nat.Iio_eq_range]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [flagAt, dif_pos (Finset.mem_range.1 hk), ← hb.2 ⟨k, Finset.mem_range.1 hk⟩]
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
theorem count_ones_spec (hK : K ≤ 480) (b : Slice U8) {f : Fin K → Bool} (h : AreBits b.val f) :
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
theorem read_bits_spec (hK : ρ.K ≤ 480) (b : Slice U8) (j : U16) (picks : Slice (Option rime.steer.Pick)) (w : Slice U8) {f' : Fin ρ.K → Bool}
    (h' : AreBits w.val f') {mu W p} (hp : ArePicks g picks.val mu W p) : coordinator.read_bits b j picks w ⦃ r o =>
      if Flags p (bytes b.val) then r = .Ok () ∧ ∃ f, bytes b.val = flagBytes f ∧ AreBits o.val fun k => f' k && f k else r = .Err (.Party j) ⦄ := by
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  unfold coordinator.read_bits
  refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind (codes_at (K := ρ.K) r b _ (by simpa using h'.1) hK (by omega)) ?_
  rw [r0, List.drop_zero]
  rintro ⟨u, r2⟩ ⟨e2, ⟨v, f, rfl, f1, ⟨rest, f2⟩, f3⟩ | ⟨rfl, c⟩⟩
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok, spec_ok]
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
    dsimp only; rw [residual, bind_tc_ok, spec_ok]
    refine (if_neg fun ⟨f₁, e₁, _⟩ => c ?_).mpr (by rw [e2, r1])
    have := congrArg List.length e₁
    rw [flagBytes_length] at this; omega
theorem read_all_bits_spec (hK : ρ.K ≤ 480) (v : Slice (alloc.vec.Vec U8)) (ms : Slice U16) (picks : Slice (Option rime.steer.Pick)) (w : Slice U8)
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
theorem flagged_spec (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.flagged x y v ⦃ r x' =>
    AtStage R g t 3 v r x' (fun _ b => ∃ f, b = flagBytes f ∧ ∀ k : Fin ρ.K, f k → (t.pick O g k).isSome)
      (∀ f : Fin ρ.n → Fin ρ.K → Bool, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = flagBytes (f j)) →
        let all k := ∀ j ∈ t.S.1, f j k
        Gives r (fun out => out.map (owned ·.val) = if ∀ k, ¬ all k then none else
          some ((listOf t.S.1).map fun j => (t.hd j).bytes ++ flagBytes (firstFour all))) ∧
          R.desk g x' { t with stage := 4, want := firstFour all, passed := (Finset.univ.filter all).card }) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  have := big
  unfold coordinator.Session.flagged AtStage
  rw [hR, form_at hr, bind_tc_ok, flags_ne, bind_tc_ok]
  rw [if_neg (by simp)]
  dsimp only
  rw [ready_at h hg, bind_tc_ok]
  by_cases c0 : t.stage ≠ 3 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok, spec_ok]; exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 3 ∧ v.val.length = ρ.t := by simpa using c0
  have hp : ArePicks g x.picks.val (t.mu O g) t.opened (t.pick O g) := h.picks.1 s0
  refine try_ok _ _ (spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun w hw => ?_)
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (read_all_bits_spec (by omega) v _ _ w.slice hv (by rw [deref_val]; exact parties_len h.members) (ones_bits hr.attempts hw.1)
    (by rw [deref_val]; exact hp)) ?_
  rintro ⟨r, o⟩ ⟨fine, e, hw, ha⟩
  rw [deref_val] at hw
  refine Rime.Tie.Heard.heard_bind ?_
  rw [judging_of (h := hw) h.members fun m hm => by rw [entry_at hv hm, not_not]; rfl]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [Verdict, if_pos rfl] at hw
  obtain ⟨rfl, f₀, f1, f2⟩ := (if_pos rfl).mp ha
  have p0 : x.passed.val = 0 := h.passed.1.trans (h.passed.2 (by omega))
  refine try_ok _ _ (spec_bind (count_ones_spec (by omega) _ (by rw [deref_val]; exact f2)) fun n hn => ?_)
  have : n.val ≤ ρ.K := by rw [hn]; exact (Finset.card_filter_le ..).trans (by simp)
  refine spec_bind (U64.add_spec (by scalar_tac)) fun n' hn' => spec_bind (first_four_spec _ f2) ?_
  rintro ⟨c, o'⟩ ⟨b1, b2⟩
  refine spec_bind (flags_spec _ (by omega) _ (by rw [deref_val]; exact b1)) fun list hl => ?_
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
      fun _ => h.commits (by omega), fun _ => h.text (by omega), by simp, fun _ => ⟨hp, picked, b1⟩⟩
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
/-- The bytes are the responses to the wanted attempts. -/
def Responds (t : Desk φ κ) (b : Bytes) (z : Fin ρ.K → Option (Vec 5 Fq)) : Prop :=
  b = responsesBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome = t.want k
theorem responds_spec (hr : IsRow y.row ρ) (h : IsDesk O g x t) (s4 : t.stage = 4) : Reads x y (Responds t) ρ.t := by
  intro m hm b
  have lm := parties_len h.members
  obtain ⟨hp, picked, w1, w2⟩ := h.picks.2 s4
  replace hp : ArePicks g x.picks.deref.val _ _ _ := deref_val x.picks ▸ hp
  have l : b.length = b.val.length := rfl
  have bit (k : Fin ρ.K) : x.wanted.val[k.val]! = 1#u8 ↔ t.want k = true := by
    rw [UScalar.eq_equiv, w2]; cases t.want k <;> simp
  unfold coordinator.Session.answers coordinator.Session.listed
  refine spec_bind (vec_index _ m (by omega)) fun j hj => spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => ?_
  rw [if_neg (by have := h.stage; scalar_tac), ← hj, Rust.vec_clone, bind_tc_ok, bind_tc_ok]
  have back : ∀ z : Fin ρ.K → _, Responds t (bytes b.val) z →
      (∀ k < ρ.K, Marks x.wanted.val x.picks.deref.val k (onNat z k)) ∧ (bytes b.val).drop r.at.val = toldTo (onNat z) ρ.K := fun z ⟨e, hz⟩ => by
    refine ⟨fun k hk => ?_, by rw [r0, List.drop_zero, e, ← toldTo_onNat]; rfl⟩
    rw [onNat, dif_pos hk]
    exact ⟨by rw [hz, bit ⟨k, hk⟩], fun a => (hp.isSome ⟨k, hk⟩).trans (picked _ (hz _ ▸ a))⟩
  refine try_ok _ _ (spec_bind (vec_index _ m (by omega)) fun j' hj' => ?_)
  obtain rfl : j = j' := hj.trans hj'.symm
  refine spec_bind (responses_spec (K := ρ.K) r b j _ _ _ hr.level.l' (by omega) r1 (by rw [deref_val, w1]) hp.1) ?_
  rw [deref_val x.wanted]
  rintro ⟨u, r4⟩ ⟨e4, ⟨out, z, rfl, z1, z2, z3⟩ | ⟨rfl, c⟩⟩
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [residual, spec_ok, if_neg fun ⟨z, e⟩ => c _ (back z e).1 (back z e).2]
  refine try_ok _ _ (spec_bind (reader_done_spec r4 b) fun u hu => ?_)
  split_ifs at hu with c <;> subst hu
  · have e : Responds t (bytes b.val) fun k : Fin ρ.K => z k := by
      refine ⟨?_, fun k => Bool.eq_iff_iff.2 ((z1.2 k k.isLt).2.1.trans (bit k))⟩
      rw [r0, List.drop_zero, List.drop_of_length_le (by simp; omega), List.append_nil] at z3
      exact z3.trans (toldTo_fin z).symm
    refine try_ok _ _ ((spec_ok _).2 ((if_pos ⟨_, e⟩).mpr ⟨_, rfl, fun z' e' => ?_⟩))
    obtain rfl : (fun k : Fin ρ.K => z k) = z' := funext fun k =>
      told_inj _ _ (fun k => (e.2 k).trans (e'.2 k).symm) _ (e.1.symm.trans e'.1) k (List.mem_finRange k)
    exact ⟨z1.1, fun k => (z1.2 k k.isLt).1⟩
  · refine try_err _ _ ?_
    dsimp only
    rw [residual, spec_ok]
    refine (if_neg fun ⟨z', e⟩ => c ?_).mpr (by rw [e4])
    obtain ⟨b1, b2⟩ := back z' e
    have := congrArg List.length (z3.symm.trans b2)
    rw [List.length_append, toldTo_length (z := z) (z' := onNat z') _ fun k hk =>
      Bool.eq_iff_iff.2 ((z1.2 k hk).2.1.trans (b1 k hk).1.symm)] at this
    simp at this; omega
theorem all_answers_spec {F : Bytes → (Fin ρ.K → Option (Vec 5 Fq)) → Prop} (one : Reads x y F ρ.t) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = ρ.t) :
    coordinator.Session.all_answers x y v ⦃ r => ∃ fine w, Verdict ρ.t (fun m => ∃ z, F (bytes (v.val[m]!).val) z)
      (fun m => .Party x.members.val[m]!) fine w ∧ if fine then ∃ out, r = .Ok out ∧
        Kept (fun m a => ∀ z, F (bytes (v.val[m]!).val) z → AreTold a.val z) ρ.t out.val else r = .Err w ⦄ := by
  unfold coordinator.Session.all_answers coordinator.Session.all_answers_loop
  refine spec_bind (try_loop _ _ (fun m => ∃ z, F (bytes (v.val[m]!).val) z) (fun m => .Party x.members.val[m]!)
    (fun i (p : alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec Poly)))) =>
      Kept (fun m a => ∀ z, F (bytes (v.val[m]!).val) z → AreTold a.val z) i p.val) _ _ (by simp [Kept]) ?_ ?_ ?_) ?_
  · intro i it it' s w hi e hs
    have hi : i.val < v.val.length := by simpa using hi
    unfold coordinator.Session.all_answers_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i hi) fun a ha => spec_bind (one i (hv ▸ hi) _) fun r hr => ?_
    rw [deref_val, ha] at hr
    split_ifs at hr with c
    · obtain ⟨p, rfl, hp⟩ := hr
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hs.1]; scalar_tac)) fun s' h' => (spec_ok _).2 (.inl ⟨c, _, rfl, h' ▸ hs.push hp⟩)
    · subst hr; exact (spec_ok _).2 (.inr ⟨c, _, rfl⟩)
  · intro i it it' s w e
    unfold coordinator.Session.all_answers_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro it it' ⟨s, f, w⟩ e
    unfold coordinator.Session.all_answers_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro ⟨s, f, w⟩ ⟨a, b⟩
    have e : (Slice.len v).val = ρ.t := by simpa using hv
    rw [e] at a b
    cases f
    · exact (spec_ok _).2 ⟨_, w, a, by simp⟩
    · exact (spec_ok _).2 ⟨_, w, a, (if_pos rfl).mpr ⟨_, rfl, b rfl⟩⟩
/-- The signature from a commitment hash, a challenge, a sum of responses and high bits. -/
def signatureOf (O : Oracles (ρ := ρ.toRow) φ κ) (g : Group (G φ κ)) (ctx msg ct : Bytes) (c : Challenge) (z : Vec 5 Fq) (w1 : Vec 6 (ZMod 16)) : Option Bytes :=
  ((combine g.A g.key w1 ct c z).map sigBytes).filter fun s =>
    Fips204.verify Fips204.ml65 (xof O) Refine.Mldsa.used g.pk.encode msg s ctx = some (some true)
variable [rime.Ext] (hX : Computes φ O)
include hX
theorem signature_spec (hy : Serves O y g) (p : rime.steer.Pick) (v : Slice Poly) (ctx msg : Slice U8) {Z : Vec 5 Fq} {w1 : Vec 6 (ZMod 16)}
    (hz : IsVq 5 v.val Z) (hw : p.w1.val.length = 6) (hw' : ∀ i : Fin (6 * 256), coef p.w1.val i = (w1 i).val) (hc : p.ctilde.val.length = 48) :
    coordinator.signature y p v ctx msg ⦃ r => r.map (bytes ·.val) = 
      signatureOf O g (bytes ctx.val) (bytes msg.val) (bytes p.ctilde.val) (pz p.c) Z w1 ⦄ := by
  have l5 := hy.keyed.row.level.l'; have k6 := hy.keyed.row.level.k
  have hq : (q : ℤ) = 8380417 := rfl
  unfold coordinator.signature signatureOf
  refine spec_bind (unsigned_spec _ v _ (by simp [l5]) (by rw [hz.1, l5])) fun zq h1 =>
    spec_bind (unsigned_spec _ _ _ (by simp [k6]) (by rw [deref_val, hw, k6])) fun wq h2 => ?_
  rw [l5] at h1; rw [k6, deref_val] at h2
  have e1 : Refine.Mldsa.vq zq.val 5 = polys Z := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vq, Refine.Mldsa.rq, polys, Vector.getElem_ofFn]
    rw [← hz.2.2, vq, coef_pair, ← Int.cast_natCast, h1 l hl i hi, ZMod.intCast_mod]
  have e2 : Refine.Mldsa.vi wq.val 6 = polys fun i => ((w1 i).val : ℤ) := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vi, Refine.Mldsa.ri, polys, Vector.getElem_ofFn]
    have := ZMod.val_lt (w1 (finProdFinEquiv (⟨l, hl⟩, ⟨i, hi⟩)))
    rw [h2 l hl i hi, ← coef_pair _ (⟨l, hl⟩ : Fin 6) ⟨i, hi⟩, hw', hq]; omega
  have red : Refine.Mldsa.AllRed zq.val 5 := ⟨by simp, fun l hl j hj => by
    have := h1 l hl j hj
    rw [hq] at this
    show _ < 8380417
    omega⟩
  rw [hy.set]
  refine spec_bind (Refine.Mldsa.sig_len_spec _) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun sig hsig => ?_
  obtain ⟨key, hkey, hs, tr, hk⟩ := hy.expanded
  rw [hkey]
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  obtain ⟨set, ka, kt, ktr⟩ := key
  obtain rfl : set = .MlDsa65 := hs
  have on := Combine.on_combine g.pk g.key rfl (toMat_hat g.A) (Vector.ofFn (pz p.c)) (bytes p.ctilde.val) Z w1
  rw [show g.pk.A = g.A from rfl] at on
  rw [show (Vector.ofFn (pz p.c)).get = pz p.c from funext fun k => Vector.getElem_ofFn .., ← e1, ← e2] at on
  generalize (combine g.A g.key w1 (bytes p.ctilde.val) (pz p.c) Z).map sigBytes = S at on
  refine spec_bind (Pₘ := fun r => S = if r.2 then some (bytes r.1.val) else none) (spec_bind (unsigned_poly_spec p.c) fun cq hcq => ?_) ?_
  · have made := Refine.Mldsa.assemble_for_spec ⟨.MlDsa65, ka, kt, ktr⟩ (hat g.A) cq p.ctilde.deref zq.to_slice wq.to_slice sig.slice hk
      fun j hj => by have := hcq j hj; rw [hq] at this; show _ < 8380417; omega
    have ec : Refine.Mldsa.rq cq = Fips204.toRq (Vector.ofFn (pz p.c)) := Vector.ext fun j hj => by
      simp only [Refine.Mldsa.rq, Fips204.toRq, Vector.getElem_ofFn, Vector.getElem_map]
      rw [← Int.cast_natCast, hcq j hj, ZMod.intCast_mod]; rfl
    dsimp only at made
    erw [Refine.Mldsa.assembleOn_centre1 (P := Fips204.ml65) (hat g.A) ec] at made
    rw [to_slice_val, to_slice_val, deref_val, ← bytes_take,
      List.take_of_length_le (by rw [hc]; decide)] at made
    refine spec_bind made ?_
    rintro ⟨made, s⟩ ⟨a1, -, a3⟩
    cases made
    · exact (spec_ok _).2 (on.symm.trans (Option.not_isSome_iff_eq_none.1 fun c =>
        nomatch a1.2 ⟨by rw [hc]; decide, hsig.2.trans hn, red, by simp; decide, c⟩))
    · exact (spec_ok _).2 (on.symm.trans (a3 rfl))
  rintro ⟨s, made⟩ rfl
  cases made
  · exact (spec_ok none).2 rfl
  refine spec_bind (hX.stock _ _ ctx msg _) fun b hb => ?_
  rw [deref_val, deref_val, hy.pk, show Refine.Mldsa.par .MlDsa65 = Fips204.ml65 from rfl] at hb
  cases b
  · exact (spec_ok none).2 (by simp [Option.filter_some, show ¬ _ from fun c => nomatch hb.2 c])
  · exact (spec_ok (some s)).2 (by simp [Option.filter_some, hb.1 rfl])
omit hX in
/-- What attempt k gives. -/
abbrev tryAt (O : Oracles (ρ := ρ.toRow) φ κ) (g : Group (G φ κ)) (t : Desk φ κ) (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)) (k : Fin ρ.K) : Option Bytes :=
  if t.Every z k then (t.pick O g k).bind fun x => t.signature O g k x (∑ j ∈ t.S.1, (z j k).getD 0) else none
variable {z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)} {d : Fin ρ.n}
omit hX in
theorem every_iff (k : Fin ρ.K) : (∀ m < ρ.t, (z ((listOf t.S.1).getD m d) k).isSome) ↔ t.Every z k := by
  refine ⟨fun h j hj => ?_, fun h m hm => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
    have := h m (count t.S ▸ hm)
    rwa [List.getD_eq_getElem _ _ hm] at this
  · rw [List.getD_eq_getElem _ _ (count t.S ▸ hm)]; exact h _ (mem_at _)
theorem combine_at_spec (hy : Serves O y g) {p} (hp : ArePicks g x.picks.val (t.mu O g) t.opened p) (same : ∀ k, t.Every z k → p k = t.pick O g k)
    (hc : bytes x.ctx.val = t.ctx) (hm : bytes x.msg.val = t.msg)
    (h : Kept (fun m a => AreTold a.val (z ((listOf t.S.1).getD m d))) ρ.t all.val) (k : Usize) (hk : k.val < ρ.K) :
    coordinator.Session.combine_at x y all k ⦃ r => r.map (bytes ·.val) = tryAt O g t z ⟨k.val, hk⟩ ⦄ := by
  have hl := hy.keyed.row.level
  unfold coordinator.Session.combine_at tryAt
  refine spec_bind (answered_spec h k hk) fun b hb => ?_
  rw [every_iff] at hb
  cases b
  · exact (spec_ok none).2 (if_neg fun c => nomatch hb.2 c).symm
  rw [if_pos rfl, if_pos (hb.1 rfl)]
  refine spec_bind (vec_index _ k (hp.1 ▸ hk)) fun o ho => ?_
  have := hp.2 ⟨_, hk⟩
  rw [← ho, same _ (hb.1 rfl)] at this
  generalize t.pick O g ⟨_, hk⟩ = w at this
  cases this with
  | none => exact (spec_ok none).2 rfl
  | some u =>
    obtain ⟨w6, j, w1, pt⟩ := u.w1
    refine spec_bind (Tie.Coord.zeros_spec _) fun s ⟨z1, z2⟩ => ?_
    rw [hl.l'] at z1 z2
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_answers_spec h k hk s.slice ⟨z1, in_of fun i hi => ?_, funext fun i => ?_⟩) fun s1 h1 =>
      spec_bind (offset_spec _ _ hl u.shift) fun v ⟨v1, v2, v3⟩ => spec_bind (add_short _ s1 (by rw [deref_val, v1]) (by
        rw [deref_val]; intro p hp j hj; exact ⟨(v2 p hp j hj).1, (v2 p hp j hj).2.trans (by decide)⟩) h1) fun s4 h4 =>
      spec_mono (signature_spec hX hy _ _ _ _ (by rw [deref_val]; exact h4) w6 w1 u.ctilde.2) fun r hr => ?_
    · rw [show coef s.slice.val i = 0 from z2 i (by rwa [show s.slice.val.length = 5 from z1] at hi)]; decide
    · rw [vq, show coef s.slice.val i = 0 from z2 i i.isLt]; rfl
    · rw [hr, Option.bind_some, Desk.signature, Seeded.Combine.combined_eq O g t _ pt, signatureOf, deref_val, deref_val, deref_val, hc, hm,
        u.ctilde.1, u.c.1, v3, ← sum_list]
      congr 4
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm : m < (listOf t.S.1).length := count t.S ▸ Finset.mem_range.1 hm
      rw [List.getD_eq_getElem _ _ hm, List.getElem?_eq_getElem hm]; rfl
theorem combine_spec (hy : Serves O y g) {p} (hp : ArePicks g x.picks.val (t.mu O g) t.opened p) (same : ∀ k, t.Every z k → p k = t.pick O g k)
    (hc : bytes x.ctx.val = t.ctx) (hm : bytes x.msg.val = t.msg)
    (h : Kept (fun m a => AreTold a.val (z ((listOf t.S.1).getD m d))) ρ.t all.val) (a : Usize) (ha : a.val = ρ.K) :
    coordinator.Session.combine x y all a ⦃ r => r.map (bytes ·.val) = t.first O g z ⦄ := by
  unfold coordinator.Session.combine coordinator.Session.combine_loop
  refine index_loop _ (fun i (r : Option (alloc.vec.Vec U8)) => r.map (bytes ·.val) = (List.range i).findSome? (onNat (tryAt O g t z)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    unfold coordinator.Session.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    rw [List.range_succ, List.findSome?_append, ← hs]
    cases s
    · refine spec_bind (combine_at_spec hX hy hp same hc hm h i (ha ▸ hi)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr]; simp [onNat, show i.val < ρ.K from ha ▸ hi]
    · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · intro it it' s e hs
    unfold coordinator.Session.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, ha, ← List.map_coe_finRange_eq_range, List.findSome?_map, Desk.first]
    congr 1; funext k; simp [onNat]

omit hX in
/-- The values of all members, read in the form F. -/
theorem chosen {F : Bytes → (Fin ρ.K → Option (Vec 5 Fq)) → Prop} {v : List (alloc.vec.Vec U8)} (hv : v.length = ρ.t)
    {all : alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec Poly)))} (d : Fin ρ.n) (hw : ∀ m < ρ.t, ∃ z, F (bytes (v[m]!).val) z)
    (ha : Kept (fun m a => ∀ z, F (bytes (v[m]!).val) z → AreTold a.val z) ρ.t all.val) :
    ∃ z₀ : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq), (∀ j ∈ t.S.1, F (entry v (listOf t.S.1) j) (z₀ j)) ∧
      Kept (fun m a => AreTold a.val (z₀ ((listOf t.S.1).getD m d))) ρ.t all.deref.val := by
  have ok' : ∀ j : Fin ρ.n, ∃ z : Fin ρ.K → Option (Vec 5 Fq), j ∈ t.S.1 → F (entry v (listOf t.S.1) j) z := fun j => by
    by_cases hj : j ∈ t.S.1
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
      obtain ⟨z, e⟩ := hw m (count t.S ▸ hm)
      exact ⟨z, fun _ => (entry_at hv hm).symm ▸ e⟩
    · exact ⟨fun _ => none, fun c => absurd c hj⟩
  choose z₀ hz₀ using ok'
  refine ⟨z₀, hz₀, ?_⟩
  rw [deref_val]
  refine ⟨ha.1, fun m hm => ha.2 m hm _ ?_⟩
  have hm : m < (listOf t.S.1).length := count t.S ▸ hm
  rw [List.getD_eq_getElem _ _ hm, ← entry_at hv hm]; exact hz₀ _ (mem_at hm)
omit hX in
theorem first_congr {z z' : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)} (same : ∀ j ∈ t.S.1, z j = z' j) :
    t.Every z = t.Every z' ∧ t.first O g z = t.first O g z' := by
  have ev : t.Every z = t.Every z' := funext fun k => propext (forall₂_congr fun j hj => by rw [same j hj])
  refine ⟨ev, ?_⟩
  unfold Desk.first
  congr 1; funext k
  rw [ev, Finset.sum_congr rfl fun j hj => by rw [same j hj]]
omit hX in
theorem some_member (h : 1 ≤ ρ.t) (S : SignerSet (G φ κ)) : ∃ j, j ∈ S.1 := Finset.card_pos.1 (by rw [S.2]; exact h)

theorem responded_spec (hy : Serves O y g) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.responded x y v ⦃ r x' =>
    AtStage R g t 4 v r x' (fun _ b => ∃ z, b = responsesBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome = t.want k)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq),
        (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = responsesBytes (z j) ∧ ∀ k, (z j k).isSome = t.want k) →
        Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧ R.desk g x' { t with stage := 5 }) ⦄ := by
  have hr := hy.keyed.row
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  unfold coordinator.Session.responded AtStage
  rw [hR]
  dsimp only
  rw [ready_at h hy.keyed.gid, bind_tc_ok]
  by_cases c0 : t.stage ≠ 4 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok, spec_ok]; exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 4 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ (spec_bind (all_answers_spec (responds_spec hr h s0) v hv) ?_)
  rintro r ⟨fine, w, hw, ha⟩
  refine Rime.Tie.Heard.heard_bind ?_
  rw [judging_of (h := hw) h.members fun m hm => by rw [entry_at hv hm, not_not]; rfl]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_pos rfl] at ha
  rw [Verdict, if_pos rfl] at hw
  obtain ⟨all, rfl, ha⟩ := ha
  have d : Fin ρ.n := ⟨0, by omega⟩
  obtain ⟨z₀, hz₀, kept⟩ := chosen (t := t) hv d hw ha
  obtain ⟨e1, e2, e3, e4⟩ := h.text (by omega)
  refine try_ok _ _ (spec_bind (combine_spec (x := { x with stage := 5#u8 }) hX hy (h.picks.2 s0).1 (fun _ _ => rfl) e1 e2 kept _
    hr.attempts) fun out ho => (spec_ok _).2 fun z hz => ?_)
  obtain ⟨-, fi⟩ := first_congr (O := O) (g := g) fun j hj => funext fun k => told_inj _ _
    (fun k => ((hz₀ j hj).2 k).trans ((hz j hj).2 k).symm) _ ((hz₀ j hj).1.symm.trans (hz j hj).1) k (List.mem_finRange k)
  exact ⟨⟨_, rfl, ho.trans fi⟩, rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, by simp⟩, ⟨h.passed.1, by simp⟩,
    fun _ => h.commits (by omega), fun _ => ⟨e1, e2, e3, e4⟩, by simp⟩
end Rime.Tie.Seeded.Signing.Coord
