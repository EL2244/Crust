import Refine.MoulinMajorityFull.Proof.StreamDrawsLane
namespace Refine.MoulinMajorityFull.Spent
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Finset Refine.MoulinMajorityFull.Turns
variable {F : Type} {I : field.Scalar F} {m bits w : ℕ} {α β : Type}

theorem div_of {x : Result α} (h : x ⦃ _ => False ⦄div) : x = div := by
  cases h with
  | ret h => exact h.elim
  | div => rfl
theorem div_bind {x : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop} (h : dspec x P) (k : ∀ a, P a → dspec (f a) Q) :
    dspec (x >>= f) Q := dspec_bind' h k
theorem bind_div {x : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop} (h : spec x P) (k : ∀ a, P a → dspec (f a) Q) :
    dspec (x >>= f) Q := div_bind (spec_dspec _ _ _ h) k
theorem loop_div (measure : α → ℕ) (inv : α → Prop) (post : β → Prop) (body : α → Result (ControlFlow α β)) (x : α)
    (h : ∀ x, inv x → dspec (body x) fun r => match r with | .done y => post y | .cont x' => inv x' ∧ measure x' < measure x)
    (h0 : inv x) : dspec (loop body x) post := by
  induction hn : measure x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [loop]
    refine dspec_bind' (h x h0) fun r hr => ?_
    cases r with
    | done y => exact (dspec_ok _).2 hr
    | cont x' => exact ih _ (hn ▸ hr.2) x' hr.1 rfl
theorem span_div {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄div)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄div) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄div := by
  refine loop_div (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine dspec_mono' (hs _ it it' s ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine dspec_mono' (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
theorem spend_div (f : Unit → Result α) (Q : α → Prop) : dspec (hash.spend >>= f) Q := div_bind (.div fun _ => False) fun _ h => h.elim
theorem owed_div (lacks : Usize) (last : Bool) : hash.owed lacks last ⦃ r => r = lacks ∧ (last → lacks.val = 0) ⦄div := by
  unfold hash.owed
  split
  · split
    · exact spend_div ..
    · exact (dspec_ok _).2 ⟨rfl, fun _ => by scalar_tac⟩
  · next y => exact (dspec_ok _).2 ⟨rfl, fun h => (y h).elim⟩

set_option maxHeartbeats 600000 in
theorem round_spent (L : Laws I m) (z : Sizes m bits w) (n count room : Usize) (starts : Slice Usize) (adds : Slice Bool)
    (d : ℕ → ℕ → ZMod m) (base : List F) (c c' : ℕ → ℕ) (words : Slice U64) (t : ℕ → Xof) (last : Bool) (hn : n.val ≤ 4)
    (hs : n.val ≤ starts.val.length) (ha : n.val ≤ adds.val.length) (hi : ∀ l < n.val, starts.val[l]!.val + count.val ≤ base.length)
    (hw : words.val.length = 204) (h : ∀ j < 204, words.val[j]!.val = wordOfFour t j)
    (hc : ∀ l < n.val, let v := (t l).vals m bits w (min (17 * (24 / w)) room.val)
      c' l = c l + min v.length (count.val - c l) ∧ ∀ j, c l + j < c' l → d l (c l + j) = (v.getD j 0 : ℕ))
    (into : Slice F) (left : alloc.vec.Vec Usize) (all : Usize) (kept : Slice F) (hk : kept.val.length = 17 * (24 / w))
    (h0 : Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base c into.val left.val all.val) :
    hash.draws_into_loop0_loop0 I ⟨0#usize, n⟩ count into starts adds room left all words kept last ⦃ r =>
      (last → ∀ l < n.val, c' l = count.val) ∧ r.2.2.2.val.length = kept.val.length ∧
        Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base c' r.1.val r.2.1.val r.2.2.1.val ⦄div := by
  unfold hash.draws_into_loop0_loop0
  refine span_div _ (fun k (r : Slice F × alloc.vec.Vec Usize × Usize × Slice F) =>
    (last → ∀ l < k, c' l = count.val) ∧ r.2.2.2.val.length = kept.val.length ∧
    Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base (fun l => if l < k then c' l else c l) r.1.val r.2.1.val
      r.2.2.1.val) _ _ _ _ (Nat.zero_le _) ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, h0⟩ ?_ ?_
  · rintro l it it' ⟨into, left, all, kp⟩ hl e ⟨q, k0, s⟩
    dsimp only at k0 s
    obtain ⟨c1, c3⟩ := hc l.val hl
    have s1 := s.le l.val hl
    have s2 := s.left l.val hl
    have s3 := s.len
    have s4 := s.size
    have s5 := hi l.val hl
    rw [if_neg (lt_irrefl _)] at s1 s2
    have := into.property
    simp only [hash.draws_into_loop0_loop0.body, e, bind_tc_ok]
    refine bind_div (kept_of_spec L z words t l room kp (by omega) hw h (k0.trans hk)) ?_
    rintro ⟨held, kp'⟩ ⟨k1, k2, k3, k4⟩
    rw [k0, hk] at k1 k2 k4
    generalize (t l.val).vals m bits w (min (17 * (24 / w)) room.val) = v at *
    dsimp only at k1 k2 k3 k4
    have k5 : held.val ≤ kp'.val.length := by have := congrArg List.length k4; simp at this; omega
    step as ⟨due, hd⟩
    have ed : due.val = count.val - c l.val := by rw [hd, ← s2, getElem!_pos]
    refine bind_div (P := fun x : Usize => x.val = min held.val due.val) (by split <;> rw [spec_ok] <;> scalar_tac) fun tk ht => ?_
    step as ⟨st, hst⟩
    have es : starts.val[l.val]!.val = st.val := by rw [hst, getElem!_pos]
    step as ⟨i1, h1⟩
    step as ⟨fr, hfr⟩
    step as ⟨i2, h2⟩
    refine bind_div (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨fr, i2⟩ into (by scalar_tac) (by scalar_tac)) ?_
    rintro ⟨o, back⟩ ⟨o1, o2, o3⟩
    dsimp only at o1 o2 o3
    simp only [Std.uncurry_apply_pair]
    step as ⟨s1', e1, e2⟩
    step as ⟨b, hb⟩
    have eb : adds.val[l.val]! = b := by rw [hb, getElem!_pos]
    have e1' : s1'.val = (kp'.val.take held.val).take tk.val := by rw [e1, List.take_take, min_eq_left (by omega)]; simp [List.slice]
    refine bind_div (add_spec L o s1' b (by scalar_tac) (fun x hx => s.good x ?_) fun x hx => k3 x (List.mem_of_mem_take (e1' ▸ hx)))
      fun s2' ⟨a1, a2, a3⟩ => ?_
    · rw [o1] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    step as ⟨i3, h3⟩
    refine div_bind (owed_div i3 last) fun rest ⟨hr, full⟩ => ?_
    subst hr
    refine bind_div (alloc.vec.Vec.index_mut_usize_spec left l (by scalar_tac)) ?_
    rintro ⟨_, back1⟩ ⟨-, b1⟩
    simp only [Std.uncurry_apply_pair]
    step as ⟨i4, h4⟩
    have up := s.due hl
    rw [if_neg (lt_irrefl _)] at up
    step as ⟨all', hall⟩
    have lo : o.val.length = tk.val := by scalar_tac
    have := s.step hl (k := tk.val) (by rw [if_neg (lt_irrefl _)]; omega) s5 s2'.val (a1.trans lo) a2 (fun j hj => ?_) rest
      (by rw [if_neg (lt_irrefl _)]; omega) (all' := all'.val) (by omega)
    · refine (dspec_ok _).2 ⟨_, rfl, fun y x hx => ?_, k1.trans hk.symm, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with g | rfl
        exacts [q y x g, by have := full y; omega]
      dsimp only
      rw [o3, b1, Slice.setSlice!_val, alloc.vec.Vec.set_val_eq, show fr.val = starts.val[l.val]!.val + c l.val by omega]
      rw [if_neg (lt_irrefl _)] at this
      refine this.congr fun x _ => ?_
      by_cases y : x = l.val
      · subst y; rw [Function.update_self, if_pos (Nat.lt_succ_self _)]; omega
      · rw [Function.update_of_ne y]; exact if_congr (by omega) rfl rfl
    · rw [if_neg (lt_irrefl _), a3, o1, e1', List.map_take, k4, c3 _ (by omega), eb,
        show starts.val[l.val]!.val + c l.val = fr.val by omega, getD_slice _ _ (by omega), getD_take_cast _ hj]
  · rintro it it' ⟨into, left, all, kp⟩ e ⟨q, k0, s⟩
    simp only [hash.draws_into_loop0_loop0.body, e, bind_tc_ok]
    exact (dspec_ok _).2 ⟨_, rfl, q, k0, s.congr fun l hl => (if_pos hl).symm⟩
end Refine.MoulinMajorityFull.Spent
