import Refine.RimeOpen.Proof.JudgeBase
/-! # judge.rs: begin, silent and committed -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Rime.Open Sess
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
  {t : Record φ κ} {x : judge.OpenSession}

/-- A word names a signer set of the line exactly where it has t bits, all below n. -/
theorem inside_iff (hn : ℓ.n ≤ 16) (s : U16) :
    (ones s.val 16 = ℓ.t ∧ ones s.val ℓ.n = ℓ.t) ↔ ∃ S : SignerSet (G φ κ), s.val = setNo S.1 := by
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨bitsOf ℓ.n s.val, by rw [← ones_card, b]⟩, (setNo_bitsOf (lt_of_ones (u16_lt s) (a.trans b.symm))).symm⟩
  · rintro ⟨S, e⟩
    rw [e, ones_setNo _ hn, ones_setNo _ le_rfl, S.2]; exact ⟨rfl, rfl⟩
theorem silent_spec (h : IsJ O g x t) (q : U16) : judge.OpenSession.silent x q ⦃ x' =>
    IsJ O g x' { t with quiet := t.quiet ∪ t.S.1.filter fun j => q.val.testBit j.val } ⦄ := by
  unfold judge.OpenSession.silent
  simp only [lift, bind_tc_ok]
  refine (spec_ok _).2 ⟨⟨h.knows.gid, h.knows.set, Nat.eq_of_testBit_eq fun k => ?_, h.knows.sets, h.knows.none, h.knows.asked⟩, h.step, h.records, h.ended⟩
  rw [UScalar.val_or, UScalar.val_and, Nat.testBit_or, Nat.testBit_and, show x.quiet.val = _ from h.knows.quiet, show x.s.val = _ from h.knows.set,
    Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, testBit_setNo, Finset.mem_union, Finset.mem_filter]
  exact ⟨fun a => a.elim (fun ⟨b, c⟩ => ⟨b, .inl c⟩) fun ⟨c, b, d⟩ => ⟨b, .inr ⟨d, c⟩⟩,
    fun ⟨b, a⟩ => a.elim (fun c => .inl ⟨b, c⟩) fun ⟨d, c⟩ => .inr ⟨c, b, d⟩⟩
variable [X : rime.Ext] (hX : Computes φ O) (hy : Keyed O y g)
include hX hy
theorem new_spec {l : U16} {j : Fin ℓ.n} (hb : IsParty l j) {s : U16} {S : SignerSet (G φ κ)} (hs : IsSet s S.1) (hd : Slice U8)
    (salt : Array U8 32#usize) : judge.Record.new y s l hd salt ⦃ c => hd.val.length = 64 →
      IsRec O g S 0 j ⟨fix 64 (bytes hd.val), key salt, S, none, none, none⟩ c ⦄ := by
  unfold judge.Record.new
  dsimp only
  by_cases c : hd.len = 64#usize
  · simp only [c, if_true, lift, bind_tc_ok, Array.to_slice_mut]
    step as ⟨s2, e2⟩
    subst e2
    refine spec_bind (token_spec hX hy hb hs _ salt) fun tk htk => (spec_ok _).2 fun hl => ?_
    have e : dig ((Array.repeat 64#usize 0#u8).from_slice s2) = fix 64 (bytes s2.val) := by
      rw [dig, Rust.fixed, Array.from_slice_val _ _ (by simp [hl])]
    exact ⟨hb, e, by rw [htk, e], nofun, nofun, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [c, if_false, bind_tc_ok]
    exact spec_bind (token_spec hX hy hb hs _ salt) fun _ _ => (spec_ok _).2 fun hl => absurd (by scalar_tac) c
theorem begin_spec (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)) (room : ∀ h ∈ hds.val, Room h.val.length) :
    judge.OpenSession.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ℓ.t ∨ salts.length ≠ ℓ.t then Refuses r .refused else
      let l := listOf S.1
      (l.find? fun j => decide ((entry hds.val l j).length ≠ 64 ∧ entry hds.val l j ≠ [])).elim
        (if ∃ j ∈ S.1, entry hds.val l j = [] then Refuses r .nobody else
          let b (j : Fin ℓ.n) : OpenForm.Blame.Batch ℓ (φ.world κ) :=
          ⟨fix 64 (entry hds.val l j), (salts.val.map key).getD (l.idxOf j) 0, S, none, none, none⟩;
          Gives r fun z => Each z.2.val l (fun j => commitRequestBytes (b j).u (b j).salt S) ∧ IsJ O g z.1 ⟨0, S, b, ∅, fun _ _ => .idle⟩)
        fun j => Refuses r (.party (j.val + 1)) ⦄ := by
  obtain ⟨-, -, n5, -⟩ := line_sizes ℓ hy.row.mem
  have ht := hy.row.t; have hn := hy.row.n; have := big
  have no : Refuses (.Err .Refused : Res (judge.OpenSession × alloc.vec.Vec (alloc.vec.Vec U8))) .refused := ⟨_, rfl, rfl⟩
  unfold judge.OpenSession.begin
  refine spec_bind (members_spec s) fun l hl => ?_
  have ll : l.val.length = ones s.val 16 := by simpa [ones] using congrArg List.length hl
  simp only [lift, bind_tc_ok, hy.row.form]
  generalize hn' : core.convert.num.FromUsizeU16.from y.row.t = n
  have hn' : n.val = ℓ.t := by rw [← hn', ← ht]; simp
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∃ S : SignerSet (G φ κ), s.val = setNo S.1) ?_ fun q hq => ?_
  · rw [← inside_iff (by omega)]
    split_ifs with c
    · step as ⟨i, hi⟩
      step as ⟨p, hp⟩
      have : l.val.length = n.val := by scalar_tac
      rw [hi, hn, Nat.add_sub_cancel] at hp
      simp [UScalar.eq_equiv, hp, hn', ← ll, this]
    · exact (spec_ok _).2 ⟨nofun, fun a => absurd (by scalar_tac) c⟩
  rw [show core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm params.Form.Open params.Form.Open = ok false from
    ne_of_eq (c := true) _ (by simp [params.Form.Insts.CoreCmpPartialEqForm.eq, params.Form.read_discriminant])]
  simp only [bind_tc_ok, Bool.false_eq_true, if_false]
  cases q
  · exact (spec_ok _).2 ⟨fun _ => no, fun S h => nomatch hq.2 ⟨S, h⟩⟩
  obtain ⟨S, hS⟩ := hq.1 rfl
  have hp : AreParties l.val (listOf S.1) := by rw [AreParties, hl, hS, members_nums (show (G φ κ).n ≤ 16 from n5.trans (by omega))]
  have lS := signers S
  have ll : l.val.length = ℓ.t := by simpa [lS] using congrArg List.length hp
  refine spec_mono (P₀ := fun r => if hds.length ≠ ℓ.t ∨ salts.length ≠ ℓ.t then Refuses r .refused else _) ?_ fun r h =>
    ⟨fun a => absurd hS (a S), fun S' e => by
      obtain rfl : S = S' := Subtype.ext (by rw [← bitsOf_setNo S.1, ← hS, e, bitsOf_setNo])
      exact h⟩
  rw [if_pos rfl]
  by_cases c1 : hds.val.length = ℓ.t
  swap
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 (by rw [if_pos (.inl c1)]; exact no)
  by_cases c2 : salts.val.length = ℓ.t
  swap
  · rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]; exact (spec_ok _).2 (by rw [if_pos (.inr c2)]; exact no)
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  simp only [if_neg (show ¬ (hds.length ≠ ℓ.t ∨ salts.length ≠ ℓ.t) by simp [c1, c2])]
  have en (m : ℕ) (hm : m < (listOf S.1).length) := entry_get (v := hds.val) (by omega) hm
  unfold judge.OpenSession.begin_loop
  refine spec_bind (same_loop _ (fun k (z : alloc.vec.Vec judge.Record × alloc.vec.Vec (alloc.vec.Vec U8) × U16 × Bool) =>
    Coord.Kept (fun m c => ∀ hm : m < (listOf S.1).length, (hds.val[m]!).val.length = 64 →
      IsRec O g S 0 (listOf S.1)[m] ⟨fix 64 (bytes (hds.val[m]!).val), key salts.val[m]!, S, none, none, none⟩ c) k z.1.val ∧
    Coord.Kept (fun m (v : alloc.vec.Vec U8) => bytes v.val = bytes (hds.val[m]!).val ++ bytes (salts.val[m]!).val ++ le16 (setNo S.1)) k z.2.1.val ∧
    z.2.2.1.val = failedNo (listOf S.1) (fun j => (entry hds.val (listOf S.1) j).length ≠ 64 ∧ entry hds.val (listOf S.1) j ≠ []) k ∧
    (z.2.2.2 = true ↔ ∀ m < k, (hds.val[m]!).val ≠ [])) _ _
    ⟨⟨rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, by simp⟩ ?_ (fun it it' z e => ?_)) ?_
  · rintro i it it' ⟨rs, qs, f, d⟩ hi e ⟨a1, a2, a3, a4⟩
    have hm : i.val < (listOf S.1).length := by omega
    have party : IsParty l.val[i.val]! (listOf S.1)[i.val] := by
      rw [IsParty, ← nats_get, hp, getElem!_pos _ i.val (by simpa using hm)]; simp
    have lh : (hds.val[i.val]!).val.length + 64 ≤ Usize.max := by
      have := room _ (List.getElem_mem (show i.val < hds.val.length by omega))
      rw [← getElem!_pos] at this; unfold Room at this; omega
    unfold judge.OpenSession.begin_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, lift]
    refine spec_bind (slice_index hds i (by omega)) fun v0 hv0 => spec_bind (alloc.vec.Vec.is_empty_spec _ v0) fun c hc =>
      spec_bind (vec_index l i (by omega)) fun j hj => spec_bind (slice_index hds i (by omega)) fun v hv => ?_
    subst hj hv hv0
    refine spec_bind (Pₘ := fun b : Bool => b = false ↔ (hds.val[i.val]!).val.length ≠ 64 ∧ (hds.val[i.val]!).val ≠ []) (spec_ite
      (fun d => (spec_ok _).2 ⟨nofun, fun a => absurd (by scalar_tac) a.1⟩) fun d => spec_bind (slice_index hds i (by omega)) fun u hu =>
        spec_mono (alloc.vec.Vec.is_empty_spec _ u) fun b hb => by
          rw [hb, hu, List.isEmpty_eq_false_iff]; exact ⟨fun a => ⟨fun e => d (by scalar_tac), a⟩, (·.2)⟩) fun b3 hb3 => ?_
    refine spec_bind (first_no hm a3 party (by rw [hb3, en _ hm]; simp [bytes])) fun f1 hf1 =>
      spec_bind (vec_index l i (by omega)) fun j hj => spec_bind (slice_index hds i (by omega)) fun v hv =>
      spec_bind (slice_index salts i (by omega)) fun a ha => ?_
    subst hj hv ha
    have b1 := a1.1; have b2 := a2.1
    refine spec_bind (new_spec hX hy party hS _ _) fun r hr => spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun rs' hrs =>
      spec_bind (slice_index hds i (by omega)) fun v hv => spec_bind (slice_index salts i (by omega)) fun a ha => ?_
    subst hv ha
    refine spec_bind (pack_join_spec _ _ (by simp [-List.getElem!_eq_getElem?_getD]; omega)) fun v1 h1 =>
      spec_bind (pack_join_spec _ _ (by simp [-List.getElem!_eq_getElem?_getD, h1]; omega)) fun v2 h2 =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun qs' hqs => (spec_ok _).2 ⟨_, rfl, ?_, ?_, hf1, ?_⟩
    · dsimp only; rw [hrs]; exact a1.push fun _ => by simpa only [deref_val] using hr
    · dsimp only; rw [hqs]; refine a2.push ?_
      simp only [h2, deref_val, h1, to_slice_val, bytes_append, u16_to_le, le16_eq, hS]
    · dsimp only at a4 ⊢
      rw [Bool.and_eq_true, a4, hc, decide_eq_true_iff, List.isEmpty_iff, Nat.forall_lt_succ_right]
  · unfold judge.OpenSession.begin_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  rintro ⟨rs, qs, f, d⟩ ⟨a1, a2, a3, a4⟩
  rw [show n.val = (listOf S.1).length by omega] at a1 a2 a3 a4
  refine spec_bind (convict_spec a3 (fun j => decide ((entry hds.val (listOf S.1) j).length ≠ 64 ∧ entry hds.val (listOf S.1) j ≠ []))
    (fun _ => decide_eq_true_iff)) fun r hr => ?_
  rcases hf : (listOf S.1).find? fun j => decide ((entry hds.val (listOf S.1) j).length ≠ 64 ∧ entry hds.val (listOf S.1) j ≠ []) with _ | j <;>
    rw [hf] at hr
  · subst hr
    have heard : d = true ↔ ¬ ∃ j ∈ S.1, entry hds.val (listOf S.1) j = [] := a4.trans ⟨fun a ⟨j, hj, e⟩ => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
      exact a m hm (by simpa [en m hm, bytes] using e), fun a m hm e => a ⟨_, signer_mem hm, by rw [en m hm, e]; rfl⟩⟩
    refine try_ok _ _ (spec_ite (fun c => ?_) fun c => (spec_ok _).2 (by
      rw [Option.elim_none, if_pos (not_not.1 (mt heard.2 c))]; exact ⟨_, rfl, rfl⟩))
    simp only [Option.elim_none, if_neg (heard.1 c)]
    have all (m : ℕ) (hm : m < (listOf S.1).length) : (hds.val[m]!).val.length = 64 := by
      have := List.find?_eq_none.1 hf _ (List.getElem_mem hm)
      rw [decide_eq_true_iff, not_and, not_not, en m hm, Rust.bytes_length] at this
      exact by_contra fun ne => a4.1 c m hm (by simpa [bytes] using this ne)
    have sa (m : ℕ) (hm : m < (listOf S.1).length) : (salts.val.map key).getD ((listOf S.1).idxOf (listOf S.1)[m]) 0 = key salts.val[m]! := by
      rw [(listOf_nodup _).idxOf_getElem, getElem!_pos salts.val m (by omega)]; simp [show m < salts.val.length by omega]
    refine ((spec_ok _).2 ⟨_, rfl, each_of a2.1 fun m hm => ?_,
      ⟨hy.gid, hS, rfl, fun _ _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩, nofun⟩, rfl, fun _ => pairs_get.2 ⟨a1.1, fun m hm => ⟨?_, nofun⟩⟩, nofun⟩)
    · rw [a2.2 m hm, commitRequestBytes, en m hm, sa m hm, key_bytes, bytes_fix_self _ (by simpa using all m hm)]
    · dsimp only; rw [en m hm, sa m hm]; exact a1.2 m hm hm (all m hm)
  · obtain ⟨e, rfl, he⟩ := hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual]; exact (spec_ok _).2 ⟨_, rfl, he⟩

omit hX hy in
theorem committed_body (v) : judge.OpenSession.committed_loop.body x y v = judging x v (judge.Record.commit · y ·) := by
  funext it rs out f
  refine bind_congr fun ⟨o, _⟩ => ?_
  cases o
  · rfl
  · refine bind_congr fun ⟨_, _⟩ => bind_congr fun _ => bind_congr fun ⟨r, _⟩ => ?_
    cases r <;> rfl
theorem committed_spec (h : IsJ O g x t) (v : Slice (alloc.vec.Vec U8)) : judge.OpenSession.committed x y v ⦃ r x' =>
    AtStep O g t (IsJ O g) 0 v r x' (fun w => w matches .commit _) (∀ c : Fin ℓ.n → Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig,
      t.Took O g v (fun j => .commit (c j)) → Gives r (fun out => Each out.val (listOf t.S.1) fun j => (c j).2.2.2.bytes) ∧
        IsJ O g x' { t with step := 1, batch := fun j => { t.batch j with kept := some ((c j).1, (c j).2.1, (c j).2.2.1) } }) ⦄ := by
  unfold judge.OpenSession.committed
  obtain ⟨-, -, n5, -⟩ := line_sizes ℓ hy.row.mem
  refine at_step (by omega) h hy.gid 0#u8 (by decide) v (fun t (r : Res (alloc.vec.Vec (alloc.vec.Vec U8))) x' => ∀ c : Fin ℓ.n → Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig,
      t.Took O g v (fun j => .commit (c j)) → Gives r (fun out => Each out.val (listOf t.S.1) fun j => (c j).2.2.2.bytes) ∧
        IsJ O g x' { t with step := 1, batch := fun j => { t.batch j with kept := some ((c j).1, (c j).2.1, (c j).2.2.1) } }) _
    fun x t h e hv => ?_
  obtain ⟨l1, l2⟩ := h.at e (by decide)
  have en (m : ℕ) (hm : m < (listOf t.S.1).length) := entry_get (v := v.val) (by rw [hv, signers]) hm
  unfold judge.OpenSession.committed_loop
  rw [committed_body]
  refine spec_bind (judging_loop (x := taken x) (F := fun j => t.Fails O g (· matches .commit _) j (entry v.val (listOf t.S.1) j))
    (P := fun j (a : alloc.vec.Vec U8) c => ∀ w, commitBytes w = entry v.val (listOf t.S.1) j →
      Judged O g t j (t.request j) (.commit w) → bytes a.val = w.2.2.2.bytes ∧
        IsRec O g t.S 1 j { t.batch j with kept := some (w.1, w.2.1, w.2.2.1) } c)
    h.knows.quiet v hv (judge.Record.commit · y ·) x.records l1 fun m hm => ?_) ?_
  · refine spec_mono (commit_need hX hy (signer_mem hm) e (l2 m hm).1 _) ?_
    rintro ⟨r, c⟩ ⟨p1, p2, p3⟩
    rw [deref_val, ← en m hm] at p2 p3
    refine ⟨p1 ▸ (l2 m hm).1.party, ?_⟩
    split_ifs with bad
    · exact p2 bad
    · obtain ⟨w, k, b, j⟩ := not_not.1 bad
      cases w <;> simp at k
      obtain ⟨⟨a, rfl, -⟩, -⟩ := p3 _ b j
      exact ⟨a, rfl, fun w b j => by obtain ⟨⟨_, ⟨⟩, c⟩, d⟩ := p3 w b j; exact ⟨c, d⟩⟩
  rintro ⟨rs, out, f⟩ a
  refine spec_bind (judge_spec (x := taken x) h.knows.quiet a.failed) fun r hr => ?_
  rcases hw : t.verdict _ with _ | w <;> rw [hw] at hr
  · subst hr
    obtain ⟨g1, g2⟩ := a.good fun m hm _ => verdict_good hw hm
    refine try_ok _ _ ((spec_ok _).2 fun c hc => ?_)
    have g3 (m : ℕ) (hm : m < (listOf t.S.1).length) := g2 m hm hm (c _) (hc _ (signer_mem hm)).1 (hc _ (signer_mem hm)).2
    exact ⟨⟨_, rfl, each_of g1 fun m hm => (g3 m hm).1⟩, ⟨h.knows.gid, h.knows.set, h.knows.quiet, h.knows.sets, fun _ => h.knows.none (e ▸ by decide), nofun⟩, rfl,
      fun _ => pairs_get.2 ⟨a.len.trans l1, fun m hm => ⟨(g3 m hm).2, nofun⟩⟩, nofun⟩
  · obtain ⟨e, rfl, he⟩ := hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, he⟩, h.over _ (h.marks hy.row.mem)⟩
end Rime.Tie.OpenTie
