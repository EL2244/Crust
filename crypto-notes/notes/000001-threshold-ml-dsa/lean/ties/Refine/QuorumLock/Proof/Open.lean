import Refine.QuorumLock.Proof.Search
import Refine.QuorumLock.Proof.Bytes
/-! # Tests on votes, and the module open -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Polynomial Finset Rust quorum_lock
variable {F : Type} [Field F] {U : F}
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
open quorum_lock.vote (Vote)
open _root_.QuorumLock.Opening
open scoped Classical

theorem eval_poly (l : List Elem) (y : F) : (poly U l).eval y = ∑ k ∈ range l.length, elem U l[k]! * y ^ k := by
  simp [poly, eval_finsetSum]

/-- The value of a polynomial at the point of a party. -/
theorem eval_at (hU : Root U) (c : Slice Elem) (n : Usize) (x : U32) (i : ℕ) (hn : n.val = c.val.length) (hi : i < 200)
    (hx : x.val = i + 1) (hc : ∀ a ∈ c.val, Reduced a) :
    field.eval c 0#usize 1#usize n x ⦃ r => Reduced r ∧ elem U r = (poly U c.val).eval (pt i) ⦄ := by
  refine spec_mono (eval_spec hU c _ _ _ x (by omega) hc (by simp [hn])) fun r ⟨h1, h2⟩ => ⟨h1, ?_⟩
  simpa [eval_poly, hn, hx, pt] using h2

theorem number_spec (i : Usize) (hi : i.val < 200) {β : Type} (k : U8 → Result β) (post : β → Prop)
    (h : ∀ j : U8, j.val = i.val + 1 → k j ⦃ post ⦄) :
    (do let a ← lift (UScalar.cast .U8 i); let b ← a + 1#u8; k b) ⦃ post ⦄ := by
  step as ⟨a, ha⟩
  have : a.val = i.val := by rw [ha, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨b, hb⟩
  exact h b (by omega)

@[step] theorem xor_spec (a : alloc.vec.Vec U8) (b : Slice U8) (h : a.val.length = b.val.length) :
    vote.xor a b ⦃ r => r.val = xor a.val b.val ⦄ := by
  unfold vote.xor vote.xor_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = a.val.length ∧
    ∀ j, r.val[j]! = if j < k then a.val[j]! ^^^ b.val[j]! else a.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [vote.xor_loop.body, e, bind_tc_ok]
    have hk' : k.val < r.val.length := by simp at hk; omega
    step as ⟨x, hx⟩
    step as ⟨y, back, hy, hb⟩
    step as ⟨z, hz, _⟩
    replace hz : z = y ^^^ x := UScalar.eq_of_val_eq hz
    refine ⟨_, rfl, by simp [hb, h1], fun j => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set hk', h2 j, hz, hy, hx, ← getElem!_pos r.val k.val hk', h2 k.val]
    by_cases c : j = k.val
    · simp [c]
    · simp [c, show j < k.val + 1 ↔ j < k.val by omega]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [vote.xor_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [xor, h1, h]) fun j j1 j2 => ?_⟩
    have := h2 j
    rw [if_pos (by simp; omega), getElem!_pos r.val j j1, getElem!_pos a.val j (by omega), getElem!_pos b.val j (by omega)] at this
    simpa [xor] using this

variable [X : Ext] {H : Hashes F} {p : Params}

theorem passes_spec (hU : Root U) (hX : Plays U X p H) (v : Vote) (d : Digest) (i : Usize) (keys : Slice Elem)
    (hi : i.val < 200) (hk : ∀ a ∈ keys.val, Reduced a) : v.passes d i keys ⦃ b =>
      b = true ↔ v.check = H.check d v.salt (i.val + 1) ((poly U keys.val).eval (pt i.val)) ⦄ := by
  unfold vote.Vote.passes MAX_N
  rw [if_neg (by scalar_tac)]
  step as ⟨x, hx⟩
  refine spec_bind (eval_at hU keys _ x i.val (by simp) hi hx hk) fun key ⟨h1, h2⟩ => number_spec i hi _ _ fun j hj => ?_
  simp only [hash.check, hX.check _ _ _ _ h1, bind_tc_ok, array_eq, spec_ok, hj, h2, decide_eq_true_eq]
  exact eq_comm

theorem decrypt_spec (hU : Root U) (hX : Plays U X p H) (v : Vote) (d : Digest) (i : Usize) (keys : Slice Elem)
    (hi : i.val < 200) (hk : ∀ a ∈ keys.val, Reduced a) (hv : v.ciphertext.val.length = p.payload.val) :
    v.decrypt d i keys ⦃ o => o.map (·.val) =
      if v.check = H.check d v.salt (i.val + 1) ((poly U keys.val).eval (pt i.val)) then
        some (xor (H.pad d v.salt (i.val + 1) ((poly U keys.val).eval (pt i.val))) v.ciphertext.val) else none ⦄ := by
  unfold vote.Vote.decrypt
  refine spec_bind (passes_spec hU hX v d i keys hi hk) fun b hb => ?_
  split
  · rw [if_pos (hb.1 ‹_›)]
    step as ⟨x, hx⟩
    refine spec_bind (eval_at hU keys _ x i.val (by simp) hi hx hk) fun key ⟨h1, h2⟩ => number_spec i hi _ _ fun j hj => ?_
    rw [show v.ciphertext.len = p.payload from UScalar.eq_of_val_eq (by simpa using hv)]
    refine spec_bind (hX.pad d v.salt j key h1) fun w ⟨h3, h4⟩ => ?_
    step as ⟨r, hr⟩
    · simp [h4, hv]
    simp [hr, h3, hj, h2]
  · rw [if_neg (mt hb.2 ‹_›)]; simp

omit X in
theorem vote_refines' : VoteRefines := by
  refine ⟨vote_decode_spec, fun F _ U X H p b v d i keys hU hX hv hk => ?_⟩
  by_cases hi : i.val < 200
  · simpa only [hi, true_and] using decrypt_spec hU hX v d i keys hi hk hv.2.2.1
  · unfold vote.Vote.decrypt vote.Vote.passes MAX_N
    rw [if_pos (by scalar_tac)]
    simp [hi]

theorem rejects_spec (hU : Root U) (hp : Valid p) (hX : Plays U X p H) (v : Vote) (d : Digest) (i j : Usize) (row : Slice Elem)
    (hi : i.val < p.n.val) (hj : j.val < p.n.val) (hr : ∀ a ∈ row.val, Reduced a) (hv : v.tags.val.length = p.tag.val * p.n.val) :
    v.rejects p d i j row ⦃ b => b = true ↔
      tagAt p v j.val ≠ H.tag d v.salt (i.val + 1) (j.val + 1) ((poly U row.val).eval (pt i.val)) ⦄ := by
  unfold vote.Vote.rejects
  have := hp.most
  have h6 : p.tag.val * p.n.val ≤ 32 * 200 := Nat.mul_le_mul hp.tag hp.most
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨l, hl⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨x, hx⟩
  refine spec_bind (eval_at hU row _ x i.val (by simp) (by omega) hx hr) fun y ⟨h1, h2⟩ =>
    number_spec i (by omega) _ _ fun a ha => number_spec j (by omega) _ _ fun b hb => ?_
  refine spec_bind (hX.tag d v.salt a b y h1) fun t ⟨h3, h4⟩ => ?_
  have h5 : (j.val + 1) * p.tag.val ≤ p.tag.val * p.n.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hj
  have h7 : (j.val + 1) * p.tag.val = j.val * p.tag.val + p.tag.val := Nat.succ_mul _ _
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  step as ⟨s, hs⟩
  step as ⟨k, hk⟩
  step as ⟨e, he⟩
  step as ⟨w, hw, _⟩
  · change e.val ≤ v.tags.val.length
    rw [he, hk, hv]; exact h5
  change w.val = List.slice s.val e.val v.tags.val at hw
  rw [ne_of_eq _ (slice_eq _ _), spec_ok, hw, tagAt, hs, he, hk, h7, List.slice, Nat.add_sub_cancel_left, ← ha, ← hb, ← h2, ← h3,
    Bool.not_eq_true', decide_eq_false_iff_not]
  exact ne_comm

omit X in
/-- The slice holds the votes, and each has the lengths of the setting. -/
structure Box (p : Params) (vs : List (Option Vote)) (votes : Fin p.n.val → Option Vote) : Prop where
  len : vs.length = p.n.val
  get : ∀ i : Fin p.n.val, vs[i.val]! = votes i
  sent : ∀ i v, votes i = some v → ∃ b, Sent p b v

omit X in
theorem poly_eq {l : List Elem} {n : ℕ} (h : l.length = n) : poly U l = ∑ e ∈ range n, C (elem U l[e]!) * Polynomial.X ^ e := by
  rw [poly, h]

omit X in
theorem add_row_spec (hU : Root U) (s : Slice Elem) (o : Option Vote) (w : U32) (n : ℕ) (hs : AllReduced s.val n)
    (hw : w.val < 8380417) (ho : ∀ v, o = some v → AllReduced v.row.val n) : «open».add_row s o w ⦃ r =>
      AllReduced r.val n ∧ poly U r.val = poly U s.val + C (w.val : F) * o.elim 0 fun v => poly U v.row.val ⦄ := by
  unfold «open».add_row
  cases o with
  | none => simpa using hs
  | some v =>
    obtain ⟨v1, v2⟩ := ho v rfl
    obtain ⟨s1, s2⟩ := hs
    unfold «open».add_row_loop
    refine index_loop _ (fun k (r : Slice Elem) => AllReduced r.val n ∧ ∀ e, elem U r.val[e]! =
      elem U s.val[e]! + if e < k then elem U v.row.val[e]! * w.val else 0) _ _ _ _ (by simp) ⟨⟨s1, s2⟩, by simp⟩ ?_ ?_
    · rintro k it it' r hk e ⟨⟨h1, h2⟩, h3⟩
      simp only [«open».add_row_loop.body, e, bind_tc_ok]
      have hk' : k.val < n := by simp at hk; omega
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have := ha ▸ v2 _ (get_mem (v1 ▸ hk'))
      have := hb ▸ h2 _ (get_mem (h1 ▸ hk'))
      step as ⟨c, hc, hc'⟩
      step as ⟨r', hr⟩
      refine ⟨_, rfl, ⟨by simp [hr, h1], fun x hx => ?_⟩, fun j => ?_⟩
      · rw [hr, Slice.set_val_eq] at hx
        rcases List.mem_or_eq_of_mem_set hx with c | rfl
        exacts [h2 x c, hc]
      · rw [hr, Slice.set_val_eq, get_set (h1 ▸ hk')]
        by_cases c : j = k.val
        · rw [if_pos c, hc', ha, hb, h3, c]; simp; ring
        · simp only [if_neg c, h3, show j < k.val + 1 ↔ j < k.val by omega]
    · rintro it it' r e ⟨h1, h2⟩
      simp only [«open».add_row_loop.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, h1, ?_⟩
      rw [poly_eq h1.1, poly_eq s1, Option.elim, poly_eq v1, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [h2, if_pos (by simpa [s1] using hj), C_add, C_mul]; ring

variable {votes : Fin p.n.val → Option Vote}

omit X in
theorem clone_zero : (core.clone.CloneArray 9#usize core.clone.CloneU32).clone field.ZERO = ok field.ZERO := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 field.ZERO fun _ _ => rfl)
  exact e

theorem test_spec (hU : Root U) (hp : Valid p) (hX : Plays U X p H) (d : Digest) (vs : Slice (Option Vote))
    (B : Box p vs.val votes) (w : Flags) : «open».test p d vs w ⦃ o => match o with
      | some keys => Keeps U H p d votes (members _ w) ∧ AllReduced keys.val (p.f.val + 1) ∧
          poly U keys.val = guess U p votes (members _ w)
      | none => ¬ Keeps U H p d votes (members _ w) ⦄ := by
  unfold «open».test «open».test_loop0 «open».test_loop1
  have := hp.most; have := hp.f_lt; have := B.len
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ field.ZERO n clone_zero) fun z ⟨hz, _⟩ => ?_
  let g : ℕ → F[X] := fun j => if h : j < p.n.val then
    if w.val[j]! = true then C (weight (members p.n.val w) (fun i => pt i.val) ⟨j, h⟩) * rowOf U p votes ⟨j, h⟩ else 0 else 0
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec Elem) => AllReduced r.val (p.f.val + 1) ∧ poly U r.val = ∑ j ∈ range k, g j)
    (fun r : alloc.vec.Vec Elem => AllReduced r.val (p.f.val + 1) ∧ poly U r.val = guess U p votes (members _ w))
    _ _ _ (by simp) ?_ ?_ ?_) fun keys ⟨k1, k2⟩ => ?_
  · refine ⟨⟨by simp [hz, hn], fun a ha => by rw [hz] at ha; exact List.eq_of_mem_replicate ha ▸ zero_reduced⟩, ?_⟩
    refine (sum_eq_zero fun e he => ?_).trans (by simp)
    have := mem_range.1 he
    rw [getElem!_pos z.val e this]; simp [hz, elem_zero]
  · rintro j it it' r hj e ⟨h1, h2⟩
    simp only [«open».test_loop0.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    split
    · simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step as ⟨o, ho⟩
      step as ⟨x, hx, hx'⟩
      rw [B.get ⟨j.val, hj⟩] at ho
      refine spec_bind (add_row_spec hU r.slice o x (p.f.val + 1) h1 hx fun v hv => ?_) fun s ⟨s1, s2⟩ => ?_
      · obtain ⟨_, c⟩ := B.sent _ v (ho ▸ hv); exact c.1
      · simp only [spec_ok]
        refine ⟨_, rfl, s1, ?_⟩
        rw [sum_range_succ, ← h2]
        simp only [g, dif_pos hj, if_pos (hb ▸ ‹b = true› :), ← hx', rowOf, ← ho]
        exact s2
    · simp only [spec_ok]
      refine ⟨_, rfl, h1, ?_⟩
      rw [sum_range_succ, ← h2]
      simp only [g, dif_pos hj, if_neg (hb ▸ ‹¬ b = true› :), add_zero]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [«open».test_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1, ?_⟩
    rw [h2, ← Fin.sum_univ_eq_sum_range g, guess, interp]
    conv_rhs => rw [members, sum_filter]
    exact sum_congr rfl fun j _ => by simp only [g, dif_pos j.isLt]; rfl
  refine spec_bind (flags_loop _ _ rfl hp.most ((voters p votes).filter fun i =>
    Passes H p d votes i ((guess U p votes (members _ w)).eval (pt i.val))) _ (fun i hi it it' x e => ?_) fun it it' x e => ?_)
    fun passed hpass => ?_
  · simp only [«open».test_loop1.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    rw [B.get ⟨i.val, hi⟩] at ho
    unfold «open».passes
    cases o with
    | none => step*; exact ⟨false, by simp [voters, ← ho], by rw [a_post]⟩
    | some v =>
      refine spec_bind (passes_spec hU hX v d i _ (by omega) (by simpa using k1.2)) fun b hb => ?_
      step*
      refine ⟨b, ?_, by rw [a_post]⟩
      rw [hb, mem_filter, deref_val, k2]; simp [voters, Passes, ← ho]
  · simp [«open».test_loop1.body, e]
  · step as ⟨c, hc⟩
    step as ⟨t, ht⟩
    rw [← card_members, hpass] at hc
    split <;> simp only [spec_ok, Keeps, Kept, ← hc, ← ht]
    · exact ⟨by scalar_tac, k1, k2⟩
    · scalar_tac

theorem rejected_by_spec (hU : Root U) (hp : Valid p) (hX : Plays U X p H) (d : Digest) (vs : Slice (Option Vote))
    (B : Box p vs.val votes) (i : Usize) (hi : i.val < p.n.val) : «open».rejected_by p d vs i ⦃ r =>
      ∀ j : Fin p.n.val, r.val[j.val]! = true ↔ Rejects U H p d votes ⟨i.val, hi⟩ j ⦄ := by
  unfold «open».rejected_by «open».rejected_by_loop
  have := hp.most; have := B.len
  step as ⟨o, ho⟩
  rw [B.get ⟨i.val, hi⟩] at ho
  cases o with
  | none =>
    simp only [spec_ok]
    intro j
    rw [get_repeat _ (by simp; omega)]; simp [Rejects, ← ho]
  | some v =>
    obtain ⟨_, sv⟩ := B.sent _ v ho.symm
    refine spec_mono (flags_loop _ _ rfl hp.most (univ.filter (Rejects U H p d votes ⟨i.val, hi⟩)) _
      (fun j hj it it' x e => ?_) fun it it' x e => ?_) fun r h j => by rw [← mem_members, h]; simp
    · simp only [«open».rejected_by_loop.body, e, bind_tc_ok]
      step as ⟨o', ho'⟩
      rw [B.get ⟨j.val, hj⟩] at ho'
      unfold «open».rejects
      cases o' with
      | none => step*; exact ⟨false, by simp [Rejects, ← ho'], by rw [a_post]⟩
      | some w =>
        obtain ⟨_, sw⟩ := B.sent _ w ho'.symm
        refine spec_bind (rejects_spec hU hp hX v d i j _ hi hj (by simpa using sw.1.2) sv.2.1) fun b hb => ?_
        step*
        exact ⟨b, by simpa [Rejects, rowOf, ← ho, ← ho'] using hb, by rw [a_post]⟩
    · simp [«open».rejected_by_loop.body, e]

/-- What the search gives for the list L of sets. -/
def Outcome (U : F) (H : Hashes F) (p : Params) (d : Digest) (votes : Fin p.n.val → Option Vote)
    (L : List (Finset (Fin p.n.val))) : Option (alloc.vec.Vec Elem) → ℕ → Prop
  | some keys, k => ∃ before J after, L = before ++ J :: after ∧ (∀ J' ∈ before, ¬ Keeps U H p d votes J') ∧
      Keeps U H p d votes J ∧ k = before.length + 1 ∧ AllReduced keys.val (p.f.val + 1) ∧ poly U keys.val = guess U p votes J
  | none, _ => ∀ J ∈ L, ¬ Keeps U H p d votes J

theorem search_spec (hU : Root U) (hp : Valid p) (hX : Plays U X p H) (d : Digest) (vs : Slice (Option Vote))
    (B : Box p vs.val votes) (w : Flags) (hw : members _ w = voters p votes) :
    «open».search p d vs w ⦃ r => Outcome U H p d votes (tested U H p d votes) r.1 r.2.val ⦄ := by
  unfold «open».search «open».search_loop0 «open».search_loop1
  have := hp.most; have := hp.f_lt
  step as ⟨t, ht⟩
  step as ⟨a, ha⟩
  have ha := ha _ rfl
  rw [hw, ht] at ha
  refine spec_bind (test_spec hU hp hX d vs B a) fun o ho => ?_
  cases o with
  | some keys => exact (spec_ok _).2 ⟨[], _, _, by rw [ha]; rfl, by simp, ho.1, rfl, ho.2⟩
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
    refine spec_bind (push_loop _ (fun i (r : Flags) => ∀ h : i < p.n.val, ∀ j : Fin p.n.val, r.val[j.val]! = true ↔
      Rejects U H p d votes ⟨i, h⟩ j) _ _ rfl (fun i it it' x hi e hx => ?_) fun it it' x e => ?_) fun rej ⟨r1, r2⟩ => ?_
    · simp only [«open».search_loop0.body, e, bind_tc_ok]
      refine spec_bind (rejected_by_spec hU hp hX d vs B i hi) fun r hr => ?_
      step as ⟨y, hy⟩
      exact ⟨r, y, fun _ => hr, hy, rfl⟩
    · simp [«open».search_loop0.body, e]
    have G : Graph rej.deref p.n.val (Rejects U H p d votes) :=
      ⟨by simpa using r1, hp.most, fun i j => by simpa using pushed r2 (i.isLt.trans_eq r1.symm) i.isLt j⟩
    step as ⟨t', ht'⟩
    step as ⟨h, hh⟩
    step as ⟨ρ, hρ⟩
    refine spec_bind (plan_spec G w t' ρ (by omega)) fun L ⟨hL, hL'⟩ => ?_
    rw [hw, ht', hρ, hh] at hL
    have e : tested U H p d votes = members _ a :: L.val.map (members _) := by rw [ha, hL]; rfl
    rw [e]
    refine spec_bind (loop.spec_decr_nat (fun s => L.val.length - s.2.val) (fun s => s.2.val ≤ L.val.length ∧
      Outcome U H p d votes (members _ a :: (L.val.take s.2.val).map (members _)) s.1 (s.2.val + 1))
      (fun s : Option (alloc.vec.Vec Elem) × Usize => s.2.val ≤ L.val.length ∧
        Outcome U H p d votes (members _ a :: L.val.map (members _)) s.1 (s.2.val + 1)) _ _ ?_ ⟨by simp, by simpa [Outcome] using ho⟩) ?_
    · rintro ⟨o, k⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold «open».search_loop1.body
      cases o with
      | some keys =>
        obtain ⟨b, J, c, h3, h4⟩ := h2
        have : Outcome U H p d votes (members _ a :: L.val.map (members _)) (some keys) (k.val + 1) :=
          ⟨b, J, c ++ (L.val.drop k.val).map (members _), by
            rw [← List.cons_append, ← List.append_assoc, ← h3, List.cons_append, ← List.map_append, List.take_append_drop], h4⟩
        simp [h1, this]
      | none =>
        dsimp only
        split
        · have hk : k.val < L.val.length := by scalar_tac
          simp only [core.option.Option.is_none, Option.isNone_none, if_true]
          step as ⟨s, hs⟩
          refine spec_bind (test_spec hU hp hX d vs B s) fun o ho => ?_
          step as ⟨k', hk'⟩
          have e : members p.n.val a :: (L.val.take k'.val).map (members _) =
              (members _ a :: (L.val.take k.val).map (members _)) ++ [members _ s] := by
            rw [hk', List.take_add_one, hs, getElem!_pos L.val k.val hk, List.getElem?_eq_getElem hk, Option.toList_some,
              List.map_append]; rfl
          refine ⟨by omega, ?_, by omega⟩
          rw [e]
          cases o with
          | some keys => exact ⟨_, _, [], rfl, h2, ho.1, by simp; omega, ho.2⟩
          | none => exact fun J hJ => (List.mem_append.1 hJ).elim (h2 J) fun c => List.mem_singleton.1 c ▸ ho
        · simp only [spec_ok]
          exact ⟨h1, by rwa [List.take_of_length_le (by scalar_tac)] at h2⟩
    · rintro ⟨o, k⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      step as ⟨k', hk'⟩
      rwa [hk']

omit X in
theorem open_refines' : OpenRefines := by
  intro F _ U X H p inst m sent votes hU hp hX hl d
  unfold «open».open «open».open_loop0 «open».open_loop1
  have := hp.most; have := hp.f_lt
  dsimp only
  split
  · simp only [spec_ok]; rw [if_neg (by scalar_tac)]; trivial
  have hn : sent.val.length = p.n.val := by scalar_tac
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Option Vote) × Flags) => s.1.val.length = k ∧
    ∀ i : Fin p.n.val, i.val < k → s.1.val[i.val]! = votes i ∧ (s.2.val[i.val]! = true ↔ (votes i).isSome))
    (fun s : alloc.vec.Vec (Option Vote) × Flags => Box p s.1.val votes ∧ members _ s.2 = voters p votes) _ _ _ (by simp)
    ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro k it it' ⟨vs, w⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [«open».open_loop0.body, e, bind_tc_ok]
    step with Slice.index_usize_spec as ⟨b, hb⟩
    refine spec_bind (vote_decode_spec p _ hp) fun r ⟨_, hr⟩ => ?_
    have key := hl ⟨k.val, hk⟩ b (by rw [hb]; exact List.getElem?_eq_getElem _)
    obtain ⟨o, ho, ho'⟩ : ∃ o, core.result.Result.ok r = ok o ∧ o = votes ⟨k.val, hk⟩ := by
      cases r with
      | Ok v => exact ⟨_, rfl, ((key v).1 (by simpa using (hr v).2 rfl)).symm⟩
      | Err _ =>
        refine ⟨_, rfl, (Option.eq_none_iff_forall_ne_some.2 fun v c => ?_).symm⟩
        simpa using (hr v).1 (by simpa using (key v).2 c)
    simp only [ho, bind_tc_ok]
    step as ⟨w', hw⟩
    step as ⟨vs', hv⟩
    refine ⟨_, rfl, by simp [hv, h1], fun i hi => ?_⟩
    dsimp only
    rw [hv, hw, Array.set_val_eq, get_set (by simp; omega)]
    by_cases c : i.val = k.val
    · obtain rfl : i = ⟨k.val, hk⟩ := Fin.ext c
      simp [← h1, ho']
    · have := h2 i (by omega)
      rw [if_neg c, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      exact this
  · rintro it it' ⟨vs, w⟩ e ⟨h1, h2⟩
    simp only [«open».open_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ⟨h1, fun i => (h2 i i.isLt).1, fun i v hv => ?_⟩, ?_⟩
    · exact ⟨_, (hl i _ (List.getElem?_eq_getElem (i.isLt.trans_eq hn.symm)) v).2 hv⟩
    · ext i; rw [mem_members, (h2 i i.isLt).2]; simp [voters]
  rintro ⟨vs, w⟩ ⟨B, hw⟩
  dsimp only at B hw ⊢
  step as ⟨c, hc⟩
  step as ⟨t, ht⟩
  rw [← card_members, hw] at hc
  split
  · simp only [spec_ok, if_pos hn, true_and]; exact .inl (by scalar_tac)
  simp only [hash.digest, hX.digest, bind_tc_ok]
  refine spec_bind (search_spec hU hp hX d _ (by simpa using B) w hw) ?_
  rintro ⟨o, k⟩ ho
  cases o with
  | none => exact (spec_ok _).2 (by simpa [hn] using .inr ho)
  | some keys =>
    obtain ⟨b, J, a, h1, h2, h3, h4, h5, h6⟩ := ho
    dsimp only at h4 ⊢
    refine spec_bind (push_loop _ (fun i (r : Option (alloc.vec.Vec U8)) => ∀ h : i < p.n.val, r.map (·.val) =
      payloadOf H p d votes ⟨i, h⟩ ((guess U p votes J).eval (pt i))) _ _ rfl (fun i it it' x hi e hx => ?_)
      fun it it' x e => ?_) fun r ⟨r1, r2⟩ => ?_
    · simp only [«open».open_loop1.body, e, bind_tc_ok]
      have := B.len
      step as ⟨o, ho⟩
      rw [B.get ⟨i.val, hi⟩] at ho
      unfold «open».decrypt
      cases o with
      | none => step*; exact ⟨_, _, fun _ => by simp [payloadOf, ← ho], payloads1_post, rfl⟩
      | some v =>
        obtain ⟨_, sv⟩ := B.sent _ v ho.symm
        refine spec_bind (decrypt_spec hU hX v d i _ (by omega) (by simpa using h5.2) sv.2.2.1) fun y hy => ?_
        step*
        exact ⟨_, _, fun _ => by simpa [payloadOf, Passes, ← ho, h6] using hy, payloads1_post, rfl⟩
    · simp [«open».open_loop1.body, e]
    · simp only [spec_ok]
      refine ⟨hn, by scalar_tac, b, J, a, h1, h2, h3, h4, h5, h6, List.ext_getElem (by simp [r1]) fun i i1 i2 => ?_⟩
      simpa using r2 i _ (List.getElem?_eq_getElem (by simpa using i1)) (by simpa using i2)

end Refine.QuorumLock
