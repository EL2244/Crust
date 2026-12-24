import Refine.FrazilLarge.Proof.Coordinator.Ends
import Refine.Mldsa.Proof.Hash
/-! # A new list -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
open Board (without)
variable [W : Fact Words64] {c : Coordinator}

section
omit W
variable {α β : Type} (p : α → Bool)
/-- The place of each item that meets p, as it stands when the earlier ones have left. -/
def gaps : List α → List ℕ
  | [] => []
  | x :: l => if p x then 0 :: gaps l else (gaps l).map (· + 1)
theorem gaps_length (l : List α) : (gaps p l).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [gaps, h, ih]
theorem gaps_snoc (l : List α) (x : α) : gaps p (l ++ [x]) = gaps p l ++ if p x then [l.length - (gaps p l).length] else [] := by
  induction l with
  | nil => cases h : p x <;> simp [gaps, h]
  | cons y l ih =>
    have : (gaps p l).length ≤ l.length := gaps_length p l ▸ List.length_filter_le ..
    cases h : p y <;> cases k : p x <;> simp [gaps, h, k, ih]
    omega
theorem without_zero (l : List α) : without p 0 l = l := by cases l <;> rfl
theorem without_skip {x : α} (h : p x = false) (n : ℕ) (l : List α) : without p n (x :: l) = x :: without p n l := by
  cases n
  · rw [without_zero, without_zero]
  · simp [without, h]
theorem without_step (l : List α) {i : ℕ} (h : i < (gaps p l).length) : (without p i l)[(gaps p l)[i]]? = (l.filter p)[i]? ∧
    (without p i l).eraseIdx (gaps p l)[i] = without p (i + 1) l := by
  induction l generalizing i with
  | nil => simp [gaps] at h
  | cons x l ih =>
    cases k : p x
    · simp only [gaps, k, Bool.false_eq_true, if_false, List.length_map] at h
      simpa [gaps, k, without_skip p k] using ih h
    · cases i with
      | zero => simp [gaps, k, without, without_zero]
      | succ i =>
        simp only [gaps, k, if_true, List.length_cons, Nat.add_lt_add_iff_right] at h
        simpa [gaps, k, without] using ih h
theorem without_map (f : β → α) (n : ℕ) (l : List β) : without p n (l.map f) = (without (p ∘ f) n l).map f := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x l ih =>
    cases n
    · rw [without_zero, without_zero]
    · cases k : p (f x) <;> simp [without, k, ih]
theorem mem_without {n : ℕ} {l : List α} {x : α} (h : x ∈ without p n l) : x ∈ l := by
  induction l generalizing n with
  | nil => cases n <;> exact h
  | cons y l ih =>
    cases n
    · exact h
    · cases k : p y <;> simp only [without, k, if_true, Bool.false_eq_true, if_false, List.mem_cons] at h ⊢
      exacts [h.imp id ih, .inr (ih h)]
/-- A loop that keeps the first places. -/
theorem first_loop (l : List α) (n most : Usize) (hn : n.val = l.length)
    (body : Span × alloc.vec.Vec Usize → Result (ControlFlow (Span × alloc.vec.Vec Usize) (alloc.vec.Vec Usize)))
    (test : Usize → Result Bool) (ht : ∀ (i : Usize) (h : i.val < l.length), test i ⦃ r => r = p l[i.val] ⦄)
    (hb : ∀ it out, body (it, out) = do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (done out)
      | some i =>
        if out.len < most then
          let b ← test i
          if b then
            let k ← i - out.len
            let out' ← alloc.vec.Vec.push out k
            ok (cont (it', out'))
          else ok (cont (it', out))
        else ok (cont (it', out))) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new Usize) ⦃ r => nats r.val = (gaps p l).take most.val ⦄ := by
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (gaps p (l.take k)).take most.val) _ _ _ _ (by simp) (by simp [gaps, nats]) ?_ ?_
  · intro i it it' o hi e h
    have li : i.val < l.length := hn ▸ hi
    have le : (gaps p (l.take i.val)).length ≤ i.val := gaps_length p _ ▸ (List.length_filter_le ..).trans (by simp)
    have lo : o.val.length = min most.val (gaps p (l.take i.val)).length := by simpa using congrArg List.length h
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair]
    rw [take_succ _ li, gaps_snoc]
    split <;> rename_i k
    · have k : o.val.length < most.val := by scalar_tac
      refine spec_bind (ht i li) ?_
      rintro _ rfl
      rw [List.take_of_length_le (by omega)] at h
      split
      · step as ⟨j, hj⟩
        step as ⟨o', ho⟩
        refine ⟨_, rfl, ?_⟩
        rw [List.take_of_length_le (by simp; omega), ho, ← h]
        simp [nats, hj, li.le]
      · exact (spec_ok _).2 ⟨_, rfl, by rw [List.append_nil, List.take_of_length_le (by omega), h]⟩
    · have k : most.val ≤ o.val.length := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_append_of_le_length (by omega), h]⟩
  · intro it it' o e h
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_length] at h⟩
end

theorem serves_spec (h : FitDesk c) (γ : Digest) (S : Slice Usize) :
    Coordinator.serves c γ S ⦃ r => r = decide ((board c).Serving (nats S.val) (bytes γ.val)) ⦄ := by
  unfold Coordinator.serves Coordinator.serves_loop
  refine spec_mono (any_loop c.seats.val (fun x => bytes x.1.val = bytes γ.val ∧ ∀ j ∈ nats S.val, j ∈ membersOf x.2.profile) _ _ (by simp) _ ?_ ?_)
    fun r hr => ?_
  · intro i hi it it' x e
    have part := h.fit.parts.2.1 _ (List.mem_map_of_mem (List.getElem_mem hi))
    simp only [Coordinator.serves_loop.body, e, index_eq _ _ hi, digest_eq, bind_tc_ok, unpair, decide_eq_true_eq]
    split <;> rename_i k
    · exact spec_bind (Calls.Profile.holds_spec _ S (part.seated h.listed)) fun y hy => (spec_ok _).2 ⟨_, rfl, by simpa [k] using hy⟩
    · rw [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, by simp only [k]; simp⟩
  · intro it it' x e
    simp [Coordinator.serves_loop.body, e]
  · refine Bool.eq_iff_iff.2 (hr.trans (Iff.trans ?_ decide_eq_true_iff.symm))
    simp only [Bool.false_eq_true, false_or, Board.Serving, board, List.mem_map, exists_exists_and_eq_and]
theorem first_names_spec (h : FitDesk c) (l : Slice view.Name) (most : Usize) (S : Slice Usize) : Coordinator.first_names c l most S ⦃ r =>
    nats r.val = (gaps (fun x => (board c).Serving (nats S.val) (ident x).1) l.val).take most.val ⦄ := by
  unfold Coordinator.first_names Coordinator.first_names_loop
  refine first_loop _ l.val _ most (by simp) _ (fun i => do let n ← Slice.index_usize l i; Coordinator.serves c n.batch S) (fun i hi => ?_) fun it out => ?_
  · rw [slice_at l i hi, bind_tc_ok]; exact serves_spec h _ S
  · simp only [Coordinator.first_names_loop.body, bind_assoc]; rfl
theorem first_attempts_spec (h : FitDesk c) (S : Slice Usize) : Coordinator.first_attempts c S ⦃ r =>
    nats r.val = (gaps (fun x => (board c).Serving (nats S.val) (ident x.1).1) c.attempts.val).take c.schedule.1.val ⦄ := by
  unfold Coordinator.first_attempts Coordinator.first_attempts_loop
  refine first_loop _ c.attempts.val _ c.schedule.1 (by simp) _ (fun i => do
    let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) c.attempts i; Coordinator.serves c n.1.batch S) (fun i hi => ?_) fun it out => ?_
  · rw [index_eq _ i hi, bind_tc_ok]; exact serves_spec h _ S
  · simp only [Coordinator.first_attempts_loop.body, bind_assoc]; rfl
omit W in
theorem take_out {T : Type} (p : T → Bool) (l : List T) (v : alloc.vec.Vec T) (g : alloc.vec.Vec Usize) {m : ℕ} (hg : nats g.val = (gaps p l).take m)
    (i : Usize) (hi : i.val < g.val.length) (hv : v.val = without p i.val l) : ∃ j x w, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) g i = ok j ∧
      alloc.vec.Vec.remove Global v j = ok (x, w) ∧ (l.filter p)[i.val]? = some x ∧ w.val = without p (i.val + 1) l := by
  have lg := congrArg List.length hg
  have li : i.val < (gaps p l).length := by simp at lg; omega
  have e : g.val[i.val].val = (gaps p l)[i.val] := by simpa [nats] using List.getElem_of_eq hg (i := i.val) (by simpa using hi)
  obtain ⟨h1, h2⟩ := without_step p l li
  rw [← hv, ← e] at h1 h2
  rw [List.getElem?_eq_getElem (l := l.filter p) (gaps_length p l ▸ li)] at h1
  obtain ⟨lt, h1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨w, e', hw⟩ := remove_eq v _ lt
  exact ⟨_, _, w, index_eq _ _ hi, e', by rw [h1, List.getElem?_eq_getElem], hw.trans h2⟩
omit W in
theorem draw_loop (a : alloc.vec.Vec (view.Name × coordinator.Kept)) (k : alloc.vec.Vec view.Name) (p q) (g0 g1 g2 : alloc.vec.Vec Usize) {m m' : ℕ}
    (h0 : nats g0.val = (gaps p a.val).take m) (h1 : nats g1.val = (gaps q k.val).take m') (n : Usize) (l0 : n.val ≤ g0.val.length)
    (l1 : n.val ≤ g1.val.length) (hn : n.val ≤ 16) (v : alloc.vec.Vec U8) (hv : v.val.length ≤ 11) :
    Coordinator.resume_loop0 ⟨0#usize, n⟩ a k (Array.make 3#usize [g0, g1, g2]) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) v ⦃ a' k' x y v' =>
      a'.val = without p n.val a.val ∧ k'.val = without q n.val k.val ∧
      x.val = List.zipWith (fun x y => (x.1, x.2, y)) ((a.val.filter p).take n.val) ((k.val.filter q).take n.val) ∧
      y.val = x.val.map (fun x => (x.2.1.d, x.2.2)) ∧ v'.val.length ≤ 11 + 20 * n.val ∧
      bytes v'.val = bytes v.val ++ x.val.flatMap fun x => nameBytes 8 (ident x.1) ++ nameBytes 8 (ident x.2.2) ⦄ := by
  have big := usize_big
  unfold Coordinator.resume_loop0
  refine index_loop _ (fun i (s : alloc.vec.Vec (view.Name × coordinator.Kept) × alloc.vec.Vec view.Name ×
      alloc.vec.Vec (view.Name × coordinator.Kept × view.Name) × alloc.vec.Vec (Digest × view.Name) × alloc.vec.Vec U8) =>
    s.1.val = without p i a.val ∧ s.2.1.val = without q i k.val ∧
      s.2.2.1.val = List.zipWith (fun x y => (x.1, x.2, y)) ((a.val.filter p).take i) ((k.val.filter q).take i) ∧
      s.2.2.2.1.val = s.2.2.1.val.map (fun x => (x.2.1.d, x.2.2)) ∧ s.2.2.2.2.val.length ≤ 11 + 20 * i ∧
      bytes s.2.2.2.2.val = bytes v.val ++ s.2.2.1.val.flatMap fun x => nameBytes 8 (ident x.1) ++ nameBytes 8 (ident x.2.2))
    _ _ _ _ (by simp) ⟨(without_zero ..).symm, (without_zero ..).symm, by simp, by simp, by simpa using hv, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a', k', x, y, u⟩ hi e ⟨e1, e2, e3, e4, e5, e6⟩
    dsimp only at e1 e2 e3 e4 e5 e6
    obtain ⟨j, s, a'', s1, s2, s3, s4⟩ := take_out p a.val a' g0 h0 i (by omega) e1
    obtain ⟨j', t, k'', t1, t2, t3, t4⟩ := take_out q k.val k' g1 h1 i (by omega) e2
    obtain ⟨ls, es⟩ := List.getElem?_eq_some_iff.1 s3
    obtain ⟨lt, et⟩ := List.getElem?_eq_some_iff.1 t3
    have lx : x.val.length = i.val := by simp [e3]; omega
    have at0 : Array.index_usize (Array.make 3#usize [g0, g1, g2]) 0#usize = ok g0 := by simp [Array.index_usize, Array.make]
    have at1 : Array.index_usize (Array.make 3#usize [g0, g1, g2]) 1#usize = ok g1 := by simp [Array.index_usize, Array.make]
    obtain ⟨y', y1, y2⟩ := push_eq y (s.2.d, t) (by simp [e4]; omega)
    obtain ⟨x', x1, x2⟩ := push_eq x (s.1, s.2, t) (by omega)
    simp only [Coordinator.resume_loop0.body, e, bind_tc_ok, unpair, at0, at1, s1, s2, t1, t2, y1, x1]
    refine spec_bind (View.name_bytes_spec _ _ (by simp)) fun b1 ⟨b2, b3⟩ => spec_bind (extend_spec _ _ (by simp at b3 ⊢; omega)) fun u1 hu1 => ?_
    refine spec_bind (View.name_bytes_spec _ _ (by simp)) fun d1 ⟨d2, d3⟩ => spec_bind (extend_spec _ _ (by simp [hu1] at b3 d3 ⊢; omega)) fun u2 hu2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, s4, t4, ?_, by simp [y2, x2, e4], by simp [hu2, hu1] at b3 d3 ⊢; omega, ?_⟩
    · rw [x2, e3, take_succ _ ls, take_succ _ lt, List.zipWith_append (by simp; omega), es, et]; rfl
    · simp only [hu2, hu1, x2, bytes_append, deref_val, e6, b2, d2, List.flatMap_append, List.append_assoc, List.flatMap_singleton]; rfl
  · rintro it it' ⟨a', k', x, y, u⟩ e h
    simp only [Coordinator.resume_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem send_loop (h : FitDesk c) (S : alloc.vec.Vec Usize) (hS : Rising c.owed.val.length (nats S.val)) (v : alloc.vec.Vec U8)
    (hv : v.val.length ≤ 2 ^ 20) (room : ∀ o ∈ (board c).owed, o.length ≤ 2 ^ 38) :
    Coordinator.resume_loop1 ⟨0#usize, S.len⟩ c S v (alloc.vec.Vec.new _) ⦃ c' out => c' = { c with owed := c'.owed } ∧
      Moved c c' ((board c).pay (nats S.val)).2 ∧ owned out.val = ((board c).pay (nats S.val)).1.map (· ++ bytes v.val) ⦄ := by
  have big := LargeEngine.Calls.wide
  have := S.property
  unfold Coordinator.resume_loop1
  refine index_loop _ (fun k (s : Coordinator × alloc.vec.Vec (alloc.vec.Vec U8)) => s.1 = { c with owed := s.1.owed } ∧
    owned s.1.owed.val = ((board c).pay ((nats S.val).take k)).2.owed ∧ owned s.2.val = ((board c).pay ((nats S.val).take k)).1.map (· ++ bytes v.val))
    _ _ _ _ (by simp) ⟨rfl, by simp [Board.pay, mapIdx_same, board], by simp [Board.pay, owned]⟩ ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < S.val.length := by simpa using hi
    have li : i.val < (nats S.val).length := by simpa using hi
    have ej : S.val[i.val].val = (nats S.val)[i.val] := by simp [nats]
    have lo : o.val.length = i.val := by simpa [Board.pay, hi.le] using congrArg List.length h3
    simp only [Coordinator.resume_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    refine spec_bind (pay_next h (hS.1.imp Nat.ne_of_lt) li _ ej (hS.2 _ (ej ▸ List.getElem_mem li)) s h1 h2) ?_
    rintro ⟨x, s'⟩ ⟨k1, k2, k3, z, hz, k4⟩
    have := room z hz
    obtain ⟨w, e', hw⟩ := push_eq o x (by omega)
    simp only [uncurry_apply_pair, e', bind_tc_ok, (last_at hw lo).1]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, k1, k2, ?_⟩
    rw [(last_at hw lo).2, k3, List.map_append, ← h3]; simp [owned, hy]
  · rintro it it' ⟨s, o⟩ e ⟨h1, h2, h3⟩
    simp only [Coordinator.resume_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, paid h h1 h2, h3⟩
theorem opening_spec (p : Profile) (x : view.Name) :
    coordinator.opening p x ⦃ r => bytes r.val = (if p.chain then entry 0 (ident x) [] else le 1 0) ∧ r.val.length ≤ 11 ⦄ := by
  unfold coordinator.opening
  split <;> simp only [lift, bind_tc_ok]
  · refine spec_mono (bare_entry W.out _ _) fun r hr => ⟨by simpa [view.LIST] using hr, ?_⟩
    have := congrArg List.length hr
    rw [entry_length] at this; simp at this; omega
  · generalize hy : alloc.slice.Slice.into_vec _ = y
    have ey : y.val = [view.LIST] := by rw [← hy]; simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
    exact (spec_ok _).2 ⟨by rw [ey, one_byte]; simp [view.LIST], by simp [ey]⟩

end Refine.FrazilLarge.Desk
