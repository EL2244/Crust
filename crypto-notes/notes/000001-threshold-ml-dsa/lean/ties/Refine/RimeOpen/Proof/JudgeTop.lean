import Refine.RimeOpen.Proof.JudgeBegin
import Refine.RimeOpen.Proof.JudgeSigned
/-! # judge.rs: the counts, the suspects, and all claims -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Rime.Open Sess
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
  {t : Record φ κ} {x : judge.OpenSession}

/-- The number of the first i attempts that meet p. -/
def below' {K : ℕ} (p : Fin K → Prop) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, if h : k < K then (if p ⟨k, h⟩ then 1 else 0) else 0
theorem below_succ {K i : ℕ} (p : Fin K → Prop) (h : i < K) : below' p (i + 1) = below' p i + if p ⟨i, h⟩ then 1 else 0 := by
  rw [below', Finset.sum_range_succ, dif_pos h]; rfl
theorem below_all {K : ℕ} (p : Fin K → Prop) [DecidablePred p] : below' p K = (Finset.univ.filter p).card := by
  rw [below', Finset.card_filter, Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [dif_pos k.isLt]; congr
theorem attempts_spec (hl : ℓ ∈ lines) (h : IsJ O g x t) : judge.OpenSession.attempts x ⦃ a b =>
    a.val = t.made O g ∧ b.val = if t.step = 4 then (Finset.univ.filter (t.Every t.outs)).card else 0 ⦄ := by
  obtain ⟨-, -, -, -, k125, -⟩ := line_sizes ℓ hl
  obtain ⟨m1, m2⟩ := h.marks hl
  unfold judge.OpenSession.attempts judge.OpenSession.attempts_loop
  have fin : ∀ it it' (a : U64 × U64), nextOf it = ok (none, it') → judge.OpenSession.attempts_loop.body x.gid x.s x.step x.quiet x.records x.ctx x.msg
      x.mu x.ssid x.live x.sum x.picks it a.1 a.2 = ok (done a) := fun it it' a e => by
    unfold judge.OpenSession.attempts_loop.body
    rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  refine spec_mono (same_loop _ (fun i (s : U64 × U64) => s.1.val ≤ i ∧ s.2.val ≤ i ∧
    s.1.val = ∑ k ∈ Finset.range i, (if x.picks.val[k]!.isSome then 1 else 0) ∧
    s.2.val = below' (fun m => t.step = 4 ∧ t.Every t.outs m) i) _ _ ⟨by simp, by simp, rfl, rfl⟩ ?_ fin) ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨a1, a2, a3, a4⟩
    have hi' : i.val < x.picks.val.length := by simpa using hi
    have hi : i.val < ℓ.K := by omega
    unfold judge.OpenSession.attempts_loop.body
    dsimp only at a1 a2 a3 a4 ⊢; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (vec_index _ i hi') fun o ho => spec_bind (Coord.bump a (by omega) _) fun a' ha =>
      spec_bind (Pₘ := fun r : Bool => r = true ↔ t.step = 4 ∧ t.Every t.outs ⟨i.val, hi⟩) ?_ fun r hr =>
      spec_bind (Coord.bump b (by omega) _) fun b' hb => (spec_ok _).2 ⟨_, rfl, by dsimp only; split_ifs at ha <;> omega,
        by dsimp only; split_ifs at hb <;> omega, ?_, by dsimp only; rw [hb, below_succ _ hi, a4]; simp only [hr]; congr⟩
    · have := h.step
      split_ifs with s4
      · have s4 : t.step = 4 := by scalar_tac
        obtain ⟨l1, l2⟩ := h.at s4 le_rfl
        exact spec_mono (answered_spec l1 (fun a ha => (l2 a ha).2 rfl) i hi) fun r hr => by rw [hr]; simp [s4, Record.Every]
      · exact (spec_ok _).2 ⟨nofun, fun a => absurd (by scalar_tac) s4⟩
    · dsimp only
      rw [ha, Finset.sum_range_succ, a3, core.option.Option.is_some, ho]
  · rintro ⟨a, b⟩ ⟨-, -, a3, a4⟩
    refine ⟨a3.trans m2, a4.trans ?_⟩
    split_ifs with s4
    · obtain ⟨q, -, -, -, -, -, -, -, q8⟩ := h.knows.asked (by omega) (by omega)
      rw [show (alloc.vec.Vec.len x.picks).val = ℓ.K by simpa using (q8 (by omega)).1, below_all]; simp [s4]
    · simp [below', s4]
theorem marks_spec (c : judge.Record) {K : ℕ} (f : Fin K → ℕ) (h : nats c.codes.val = List.ofFn f) :
    judge.Record.abstentions c ⦃ r => r.val = (Finset.univ.filter fun m => f m = 3).card ⦄ := by
  have l : c.codes.val.length = K := by simpa using congrArg List.length h
  unfold judge.Record.abstentions judge.Record.abstentions_loop
  refine spec_mono (same_loop _ (fun i (s : Usize) => s.val ≤ i ∧ s.val = below' (fun m => f m = 3) i) _ _ ⟨by simp, rfl⟩ ?_ fun it it' a e => ?_)
    fun r hr => by rw [hr.2, show (alloc.vec.Vec.len c.codes).val = K by simpa using l, below_all]
  · rintro i it it' s hi e ⟨a1, a2⟩
    have hi : i.val < K := by simpa [l] using hi
    unfold judge.Record.abstentions_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (vec_index _ i (by omega)) fun u hu => ?_
    have : u.val = f ⟨i.val, hi⟩ := by rw [hu, ← nats_get, h, getElem!_pos _ _ (by simpa using hi)]; simp
    have v : (core.convert.num.FromUsizeBool.from (decide (u = 3#u8))).val = if f ⟨i.val, hi⟩ = 3 then 1 else 0 := by
      rw [← this]; by_cases c : u = 3#u8 <;> simp [c, core.convert.num.FromUsizeBool.from]; scalar_tac
    step as ⟨s', hs⟩
    · rw [v]; split_ifs <;> scalar_tac
    · exact ⟨_, rfl, by rw [hs, v]; split_ifs <;> omega, by rw [hs, v, below_succ _ hi, a2]; congr⟩
  · unfold judge.Record.abstentions_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem suspects_spec (hl : ℓ ∈ lines) (h : IsJ O g x t) : judge.OpenSession.suspects x ⦃ s => s.val = setNo t.suspects ⦄ := by
  obtain ⟨-, -, n5, -⟩ := line_sizes ℓ hl
  have e : x.quiet = 0#u16 ↔ t.quiet = ∅ := by
    rw [UScalar.eq_equiv, show x.quiet.val = _ from h.knows.quiet]
    exact ⟨fun a => by rw [← bitsOf_setNo t.quiet, a]; simp [bitsOf], fun a => by rw [a]; rfl⟩
  unfold judge.OpenSession.suspects Record.suspects
  by_cases c : t.quiet = ∅
  swap
  · rw [if_pos (by simpa using e.not.2 c), if_pos c]; exact (spec_ok _).2 h.knows.quiet
  rw [if_neg (by simp [e.2 c]), if_neg (not_not.2 c)]
  unfold judge.OpenSession.abstainers judge.OpenSession.abstainers_loop
  have fin : ∀ it it' (a : Usize × U16), nextOf it = ok (none, it') → judge.OpenSession.abstainers_loop.body x.records it a.1 a.2 = ok (done a.2) :=
    fun it it' a e => by
      unfold judge.OpenSession.abstainers_loop.body
      rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  by_cases s4 : t.step ≤ 4
  swap
  · refine index_loop _ (fun _ s => s.2 = 0#u16) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => absurd hi (by simp [(h.ended (by omega)).1]))
      fun it it' a e ha => ?_
    dsimp only; rw [fin it it' a e, Finset.filter_eq_empty_iff.2 fun j _ => by simp [Record.marks, show t.step ≠ 4 by omega]]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ha]; rfl⟩
  obtain ⟨l1, l2⟩ := h.at rfl s4
  refine index_loop _ (fun k (s : Usize × U16) => 1 ≤ s.1.val ∧ (∀ a (ha : a < (listOf t.S.1).length), a < k → t.marks (listOf t.S.1)[a] ≤ s.1.val) ∧
    (s.1.val = 1 ∨ ∃ a, ∃ ha : a < (listOf t.S.1).length, t.marks (listOf t.S.1)[a] = s.1.val) ∧ ∀ b, s.2.val.testBit b ↔
      ∃ a, ∃ ha : a < (listOf t.S.1).length, a < k ∧ (listOf t.S.1)[a].val = b ∧ t.marks (listOf t.S.1)[a] = s.1.val) _ _ _ _ (by simp)
    ⟨le_rfl, fun _ _ => nofun, .inl rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨most, set⟩ hk e ⟨a1, a2, a3, a4⟩
    have hk : k.val < (listOf t.S.1).length := by simpa [l1] using hk
    have pc : (x.records.val[k.val]!).l.val = _ := (l2 _ hk).1.party
    have lt : (listOf t.S.1)[k.val].val < ℓ.n := (listOf t.S.1)[k.val].isLt
    have ab : judge.Record.abstentions x.records.val[k.val]! ⦃ r => r.val = t.marks (listOf t.S.1)[k.val] ⦄ := by
      unfold Record.marks
      split_ifs with s
      · exact marks_spec _ _ ((l2 _ hk).2 s).1
      · exact spec_mono (marks_spec _ (K := 0) nofun (by rw [((l2 _ hk).1.fresh (by omega)).1]; rfl)) fun r hr => by simpa using hr
    unfold judge.OpenSession.abstainers_loop.body
    dsimp only at a1 a2 a3 a4 ⊢; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (vec_index _ k (by omega)) fun r hr => spec_bind (hr ▸ ab) fun n hn =>
      spec_bind (Pₘ := fun p : Usize × U16 => n.val ≤ p.1.val ∧ 1 ≤ p.1.val ∧
        (∀ a (ha : a < (listOf t.S.1).length), a < k.val → t.marks (listOf t.S.1)[a] ≤ p.1.val) ∧
        (p.1.val = 1 ∨ ∃ a, ∃ ha : a < (listOf t.S.1).length, t.marks (listOf t.S.1)[a] = p.1.val) ∧ ∀ b, p.2.val.testBit b ↔
          ∃ a, ∃ ha : a < (listOf t.S.1).length, a < k.val ∧ (listOf t.S.1)[a].val = b ∧ t.marks (listOf t.S.1)[a] = p.1.val) ?_ ?_
    · split_ifs with g
      · have g : most.val < n.val := by scalar_tac
        exact (spec_ok _).2 ⟨le_rfl, by dsimp only; omega, fun a ha b => (a2 a ha b).trans g.le, .inr ⟨_, hk, hn.symm⟩,
          fun b => ⟨by simp, fun ⟨a, ha, b1, _, b3⟩ => by have := a2 a ha b1; dsimp only at b3; omega⟩⟩
      · exact (spec_ok _).2 ⟨by scalar_tac, a1, a2, a3, a4⟩
    rintro ⟨most, set⟩ ⟨b0, b1, b2, b3, b4⟩
    dsimp only at b0 b1 b2 b3 b4 ⊢
    have up (a : ℕ) (ha : a < (listOf t.S.1).length) (lt : a < k.val + 1) : t.marks (listOf t.S.1)[a] ≤ most.val :=
      (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (b2 a ha) fun e => by subst e; omega
    refine spec_ite (fun g => ?_) fun g => ?_
    · have g : n.val = most.val := by rw [g]
      refine spec_bind (vec_index _ k (by omega)) fun r hr => ?_
      subst hr
      step as ⟨i, hi⟩
      step as ⟨w, hw⟩
      have ew : w.val = 2 ^ (listOf t.S.1)[k.val].val := by
        rw [hw, hi, pc, Nat.add_sub_cancel, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (show _ < 16 by omega)) (by simp [U16.size, U16.numBits]))
      refine ⟨_, rfl, b1, up, b3, fun b => ?_⟩
      dsimp only
      rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, b4, ew, Nat.testBit_two_pow, decide_eq_true_iff]
      exact ⟨fun c => c.elim (fun ⟨a, ha, c1, c2⟩ => ⟨a, ha, by omega, c2⟩) fun c => ⟨_, hk, by omega, c, by omega⟩,
        fun ⟨a, ha, c1, c2⟩ => (Nat.lt_succ_iff_lt_or_eq.1 c1).elim (fun c => .inl ⟨a, ha, c, c2⟩) fun e => .inr (by subst e; exact c2.1)⟩
    · refine (spec_ok _).2 ⟨_, rfl, b1, up, b3, fun b => (b4 b).trans ⟨fun ⟨a, ha, c1, c2⟩ => ⟨a, ha, by omega, c2⟩, fun ⟨a, ha, c1, c2⟩ =>
        ⟨a, ha, (Nat.lt_succ_iff_lt_or_eq.1 c1).resolve_right fun e => g ?_, c2⟩⟩⟩
      subst e
      rw [UScalar.eq_equiv, hn]; exact c2.2
  · rintro it it' ⟨most, set⟩ e ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    rw [show (alloc.vec.Vec.len x.records).val = (listOf t.S.1).length by simpa using l1] at a2 a4
    rw [fin it it' (most, set) e]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun b => ?_⟩
    have le (j) (hj : j ∈ t.S.1) : t.marks j ≤ most.val := by
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj); exact a2 a ha ha
    rw [Bool.eq_iff_iff, a4, testBit_setNo]
    refine ⟨fun ⟨a, ha, _, c2, c3⟩ => c2 ▸ ⟨_, Finset.mem_filter.2 ⟨signer_mem ha, c3.ge.trans_lt' a1, fun i hi => (le i hi).trans c3.ge⟩⟩, fun ⟨hb, c⟩ => ?_⟩
    obtain ⟨c1, c2, c3⟩ := Finset.mem_filter.1 c
    obtain ⟨a, ha, ea⟩ := List.getElem_of_mem ((mem_listOf ..).2 c1)
    refine ⟨a, ha, ha, by rw [ea], ?_⟩
    have := le _ c1
    rw [ea]
    rcases a3 with a3 | ⟨a', ha', a3⟩
    · omega
    · have := c3 _ (signer_mem ha'); omega
theorem split_spec (j : U16) (b : Slice U8) : judge.OpenSession.split_reply j b ⦃ r =>
    if 0 < b.length ∧ b.length < 4867 then Refuses r (.party j.val) else Gives r fun z => z.1.val = b.val.take 4867 ∧ z.2.val = b.val.drop 4867 ⦄ := by
  have len : judge.OpenSession.REVEAL_LEN ⦃ n => n.val = 4867 ⦄ := by
    unfold judge.OpenSession.REVEAL_LEN audit.AUDITS params.SIGNATURE
    step*
  unfold judge.OpenSession.split_reply core.slice.Slice.is_empty
  rw [bind_tc_ok]
  refine spec_ite (fun c => (spec_ok _).2 ?_) fun ne => ?_
  · have z : b.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    rw [if_neg (by simp [z])]; exact ⟨_, rfl, by simp [z], by simp [z]⟩
  have ne : 0 < b.length := by scalar_tac
  refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind len fun n hn => spec_bind (reader_take_spec r b n (by omega)) ?_
  rintro ⟨u, r'⟩ ⟨e, h⟩
  rw [r0, hn] at h
  split_ifs at h with c
  · obtain ⟨⟨a, rfl, ha⟩, h⟩ := h
    refine try_ok _ _ (spec_bind (reader_rest_spec r' b (by omega)) ?_)
    rintro ⟨_, _⟩ ⟨-, ⟨w, rfl, hw⟩, -⟩
    refine try_ok _ _ ((spec_ok _).2 ((if_neg (by omega)).mpr ⟨_, rfl, by simpa using ha, by rw [hw, h]⟩))
  · rw [h.1]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok, if_pos (by omega), r1]; exact ⟨_, rfl, rfl⟩
theorem vec_clone' {T : Type} (inst : core.clone.Clone T) (hc : ∀ a, inst.clone a = ok a) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun a _ => hc a)
  simp [alloc.vec.CloneVec.clone, e]
theorem record_clone (c : judge.Record) : judge.Record.Insts.CoreCloneClone.clone c = ok c := by
  have p (a : Poly) : (core.clone.CloneArray 256#usize core.clone.CloneI32).clone a = ok a := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a fun _ _ => rfl); exact e
  unfold judge.Record.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok, Rust.vec_clone, array_clone, vec_clone' _ p, vec_clone' (core.clone.CloneallocvecVec _) (vec_clone' _ p)]
theorem beside_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsJ O g x t) (own : U16) (b c : Slice U8) (hb : Room b.length) :
    judge.OpenSession.pair_request x y own b c ⦃ r =>
    if ℓ.t ≠ 2 ∨ t.step ≠ 2 ∨ ∀ j ∈ t.S.1, own.val ≠ j.val + 1 then Refuses r .refused else
    if t.quiet ≠ ∅ ∨ c.val = [] then Refuses r .nobody else ∀ j ∈ t.S.1, own.val = j.val + 1 →
      if t.Fails O g (· matches .reveal _) j (bytes c.val) then Refuses r (.party own.val) else
        Gives r fun out => out.val = b.val ++ c.val.take 48 ++ c.val.drop 240 ⦄ := by
  have no : Refuses (.Err .Refused : Res (alloc.vec.Vec U8)) .refused := ⟨_, rfl, rfl⟩
  have ht := hy.row.t; have hs := h.step; have room : b.val.length + 2 ^ 22 ≤ Usize.max := hb
  unfold judge.OpenSession.pair_request
  rw [gid_ne, bind_tc_ok, if_neg (by simp [h.knows.gid, hy.gid])]
  refine spec_ite (fun a => (spec_ok _).2 ((if_pos (.inl (by scalar_tac))).mpr no)) fun t2 =>
    spec_ite (fun a => (spec_ok _).2 ((if_pos (.inr (.inl (by scalar_tac)))).mpr no)) fun s2 => spec_bind (has_spec _ _) fun u hu => ?_
  have t2 : ℓ.t = 2 := by scalar_tac
  have s2 : t.step = 2 := by scalar_tac
  rw [show x.s.val = _ from h.knows.set] at hu
  cases u
  · refine (spec_ok _).2 ((if_pos (.inr (.inr fun j hj e => ?_))).mpr no)
    rw [e, Nat.add_sub_cancel, (testBit_setNo ..).2 ⟨_, hj⟩] at hu; simp at hu
  obtain ⟨u1, lt, hj⟩ : 1 ≤ own.val ∧ ∃ lt : own.val - 1 < ℓ.n, ⟨_, lt⟩ ∈ t.S.1 := by simpa [testBit_setNo] using hu.symm
  have pj : IsParty own (⟨_, lt⟩ : Fin ℓ.n) := by unfold IsParty; dsimp only; omega
  generalize (⟨_, lt⟩ : Fin ℓ.n) = j at hj pj
  obtain ⟨l1, l2⟩ := h.at s2 (by decide)
  obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.1 (listOf_rank hj)
  rw [if_pos rfl]
  simp only [if_neg (show ¬ (ℓ.t ≠ 2 ∨ t.step ≠ 2 ∨ ∀ j ∈ t.S.1, own.val ≠ j.val + 1) from fun a => a.elim (· t2) fun a => a.elim (· s2) fun a => a j hj pj)]
  have eq : x.quiet = 0#u16 ↔ t.quiet = ∅ := by
    rw [UScalar.eq_equiv, show x.quiet.val = _ from h.knows.quiet]
    exact ⟨fun a => by rw [← bitsOf_setNo t.quiet, a]; simp [bitsOf], fun a => by rw [a]; rfl⟩
  refine spec_ite (fun a => (spec_ok _).2 ((if_pos (.inl (eq.not.1 (by simpa using a)))).mpr ⟨_, rfl, rfl⟩)) fun a => ?_
  unfold core.slice.Slice.is_empty
  simp only [pure, bind_tc_ok]
  refine spec_ite (fun z => (spec_ok _).2 ((if_pos (.inr (List.eq_nil_of_length_eq_zero (by scalar_tac)))).mpr ⟨_, rfl, rfl⟩)) fun z => ?_
  simp only [if_neg (not_or.2 ⟨not_not.2 (eq.1 (by rw [UScalar.eq_equiv]; simpa using a)), fun e => z (by simp [e])⟩ :
    ¬ (t.quiet ≠ ∅ ∨ c.val = []))]
  refine spec_bind (place_model h.knows.set pj) fun i hi => spec_bind (vec_index _ i (by omega)) fun r hr => ?_
  have rc := (l2 _ hm).1
  rw [e, ← hi, ← hr] at rc
  rw [record_clone, bind_tc_ok]
  refine spec_mono (P₀ := fun r => if t.Fails O g (· matches .reveal _) j (bytes c.val) then Refuses r (.party own.val) else _)
    (spec_bind (reveal_need hX hy hj s2 h.knows rc c) ?_) fun r hr j' _ e' => by
      obtain rfl : j = j' := Fin.ext (by have : own.val = _ := pj; omega)
      exact hr
  rintro ⟨w, _⟩ ⟨-, p2, p3⟩
  by_cases bad : t.Fails O g (· matches .reveal _) j (bytes c.val)
  · obtain ⟨e, rfl, he⟩ := p2 bad
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok, if_pos bad]; exact ⟨_, rfl, by rw [he, show own.val = _ from pj]⟩
  obtain ⟨z, k, eb, jd⟩ := not_not.1 bad
  cases z <;> simp at k
  rename_i z
  obtain ⟨⟨_, rfl, -⟩, -⟩ := p3 z eb jd
  have four : z.2.1.length = 4 := by
    obtain ⟨kp, k1, -⟩ := rc.kept (by decide)
    obtain ⟨q, q1, -⟩ := h.knows.asked (by omega) (by omega)
    have hb : t.batch j = ⟨(t.batch j).u, (t.batch j).salt, (t.batch j).S, some kp, some q, (t.batch j).sd⟩ := by rw [← k1, ← q1 j hj]
    simp only [Judged, Record.request, s2, q1 j hj] at jd
    rw [hb] at jd
    simp only [OpenForm.Blame.judge, value_bind, value_pure] at jd
    exact jd.1
  have lc : c.val.length = 4867 := by
    rw [← Rust.bytes_length, ← eb]; simp [valueBytes, revealBytes, List.length_flatMap, four]
  simp only [if_neg bad]
  refine try_ok _ _ ?_
  unfold audit.AUDITS
  step as ⟨s, s1, s1'⟩
  step as ⟨v, hv⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨u, u1, u1'⟩
  refine spec_bind (pack_join_spec _ _ (by simp [hv, s1, u1]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
  dsimp only
  rw [ho, deref_val, hv, s1, u1, h2, h1]; simp
theorem foreign_spec [rime.Ext] (h : IsJ O g x t) (y' : group.Group) (v ctx msg aud own b c) (n : dig y'.gid ≠ g.gid) :
    judge.OpenSession.committed x y' v ⦃ r x' => Refuses r .refused ∧ IsJ O g x' t ⦄ ∧
    judge.OpenSession.reveal x y' ctx msg aud ⦃ r x' => Refuses r .refused ∧ IsJ O g x' t ⦄ ∧
    judge.OpenSession.revealed x y' v ⦃ r x' => Refuses r .refused ∧ IsJ O g x' t ⦄ ∧
    judge.OpenSession.signed x y' v ⦃ r x' => Refuses r .refused ∧ IsJ O g x' t ⦄ ∧
    judge.OpenSession.pair_request x y' own b c ⦃ r => Refuses r .refused ⦄ := by
  have ne : dig x.gid ≠ dig y'.gid := fun e => n (e.symm.trans h.knows.gid)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold judge.OpenSession.committed; rw [turn_on_other ne, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  · unfold judge.OpenSession.reveal; dsimp only
    refine spec_ite (fun _ => (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩) fun _ => ?_
    rw [turn_other ne, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  · unfold judge.OpenSession.revealed; rw [turn_on_other ne, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  · unfold judge.OpenSession.signed; rw [turn_on_other ne, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  · unfold judge.OpenSession.pair_request; rw [gid_ne, bind_tc_ok, if_pos (decide_eq_true ne)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
/-- **The claims on the coordinator of the open form.** -/
theorem judges [rime.Ext] (hX : Computes φ O) (hy : Serves O y g) : Judges O g (IsJ O g) y where
  begin := begin_spec hX hy.keyed
  silent _ _ q h := silent_spec h q
  committed _ _ v h := committed_spec hX hy.keyed h v
  reveal _ _ ctx msg aud h := asks_spec hX hy.keyed h ctx msg aud
  revealed _ _ v h := revealed_spec hX hy.keyed h v
  signed _ _ v h := signed_spec hX hy h v
  attempts _ _ h := attempts_spec hy.keyed.row.mem h
  suspects _ _ h := suspects_spec hy.keyed.row.mem h
  split := split_spec
  pair _ _ own b c h := beside_spec hX hy.keyed h own b c
  foreign _ _ y' v ctx msg aud own b c h := foreign_spec h y' v ctx msg aud own b c
end Rime.Tie.OpenTie
