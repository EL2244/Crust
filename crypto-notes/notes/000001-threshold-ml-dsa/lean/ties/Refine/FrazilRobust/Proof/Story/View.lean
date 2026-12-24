import Refine.FrazilRobust.Proof.Story.Tags
/-! The calls that read a story. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (index_eq vec_ext push_eq succ_eq)
open frazil_robust.story (Story)
open frazil.key (Group)
open frazil.profile (Profile)
open Common (Bytes)

theorem nats_inj {ty} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b := List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h
theorem pairIn_inj {a b} (h : pairIn a = pairIn b) : a = b :=
  Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst h)) (UScalar.eq_of_val_eq (congrArg Prod.snd h))
theorem tale_inj : Function.Injective tale := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ h
  simp only [tale, Tale.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [UScalar.eq_of_val_eq h1, vec_ext h2, pairIn_inj h3, array_inj h5, vec_ext (bytes_injective h6), vec_ext (nats_inj h9),
    vec_ext (List.map_injective_iff.2 (fun _ _ => array_inj) h8), vec_ext (List.map_injective_iff.2 ?_ h4), vec_ext (List.map_injective_iff.2 ?_ h7)]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Stride.mk.injEq] at h
    rw [array_inj h.1, UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2]
  · rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
    simp only [Seat.mk.injEq, toldIn, Prod.mk.injEq] at h
    rw [pairIn_inj h.1, pairIn_inj h.2.1, vec_ext (nats_inj h.2.2.1), UScalar.eq_of_val_eq h.2.2.2.1, UScalar.eq_of_val_eq h.2.2.2.2]
theorem zeros_eq (n : Usize) : bytes (Array.repeat n 0#u8).val = zeros n.val := by simp [bytes, zeros]; exact .inr rfl
theorem story_new (S : U32) : Story.new S ⦃ r => tale r = .empty S.val ⦄ := by
  simp only [Story.new, spec_ok, tale, zeros_eq]; rfl
def strideOf (x : story.Step) : Stride := ⟨bytes x.d.val, x.masked.val, x.released.val⟩
def seatOf (x : story.Position) : Seat := ⟨pairIn x.attempt, pairIn x.kit, nats x.shown.val, toldIn x.told⟩
theorem tale_eq (s : Story) : tale s = ⟨s.signers.val, s.sources.val, pairIn s.coin, s.positions.val.map seatOf, bytes s.first.val, bytes s.shown.val,
  s.steps.val.map strideOf, s.hashes.val.map (bytes ·.val), nats s.numbers.val⟩ := rfl
theorem steps_eq (s : Story) : (tale s).steps = s.steps.val.map strideOf := rfl
theorem story_d (s : Story) : Story.d s ⦃ r => bytes r.val = (tale s).d ⦄ := by
  unfold Story.d Tale.d
  rw [steps_eq]
  rcases List.eq_nil_or_concat s.steps.val with e | ⟨l, x, e⟩
  · simp [alloc.vec.Vec.is_empty, e, tale]
  · have hl : s.steps.val.length = l.length + 1 := by simp [e]
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    rw [if_neg (by simp [e])]
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    have : i.val = l.length := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi; omega
    simp [hy, e, this, strideOf]

theorem source_clone (x : items.Source) : items.Source.Insts.CoreCloneClone.clone x = ok x := by
  simp [items.Source.Insts.CoreCloneClone.clone, seed_engine.firm.tally.Birth.Insts.CoreCloneClone.clone, items.Order.Insts.CoreCloneClone.clone,
    array_clone, vec_clone, lift]
theorem story_source (W : Words64) (s : Story) (x : items.Source) (h : s.sources.val.length < 2 ^ 32) :
    Story.source s x ⦃ i r => (i.val, tale r) = (tale s).enter x ⦄ := by
  have := size_max W
  unfold Story.source Story.source_loop
  let k := s.sources.val.findIdx (·.rid = x.rid)
  refine spec_bind (Pₘ := fun r => ∃ i : Usize, i.val = k ∧
    r = (s.signers, s.sources, s.coin, s.positions, s.first, s.shown, s.steps, s.hashes, s.numbers, x, i)) ?_ ?_
  · refine loop.spec_decr_nat (fun i => k - i.val) (fun i => i.val ≤ k) _ _ _ ?_ (by simp)
    intro i hi
    have le : k ≤ s.sources.val.length := List.findIdx_le_length
    unfold Story.source_loop.body
    by_cases c : i.val < s.sources.val.length
    · obtain ⟨j, ej, hj⟩ := succ_eq i c s.sources.property
      simp only [if_pos (show i < s.sources.len by scalar_tac), index_eq _ _ c, bind_tc_ok, array_ne, ej, decide_eq_true_eq]
      split <;> rename_i d
      · have : i.val ≠ k := fun e => d (by have := List.findIdx_getElem (xs := s.sources.val) (p := (·.rid = x.rid)) (w := e.symm.trans_lt c); simpa [e] using this)
        exact (spec_ok _).2 ⟨by omega, by omega⟩
      · refine (spec_ok _).2 ⟨i, le_antisymm hi (not_lt.1 fun e => ?_), rfl⟩
        exact absurd (List.not_of_lt_findIdx e) (by simpa using d)
    · simp only [if_neg (show ¬ i < s.sources.len by scalar_tac)]
      exact (spec_ok _).2 ⟨i, by omega, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    have le : k ≤ s.sources.val.length := List.findIdx_le_length
    obtain ⟨w, ew, hw⟩ := push_eq s.sources x (by omega)
    simp only [uncurry_apply_pair, source_clone, bind_tc_ok, ew, Tale.enter]
    split <;> rename_i c
    · rw [if_neg (by change ¬ k < s.sources.val.length; scalar_tac)]
      simp only [spec_ok, uncurry'_pair, tale, hw, hi]; rfl
    · rw [if_pos (by change k < s.sources.val.length; scalar_tac)]
      exact (spec_ok _).2 (Prod.ext hi rfl)

namespace Tale
variable (y : Tale) {k : ℕ}
theorem maskedIn_succ (h : k < y.steps.length) : y.maskedIn (k + 1) = y.maskedIn k + y.steps[k].masked := by
  rw [Tale.maskedIn, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; rfl
theorem releasedIn_succ (h : k < y.steps.length) : y.releasedIn (k + 1) = y.releasedIn k + y.steps[k].released := by
  rw [Tale.releasedIn, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; rfl
theorem maskedIn_le (k : ℕ) : y.maskedIn k ≤ y.masked := by
  rw [Tale.masked, Tale.maskedIn, Tale.maskedIn, List.take_length]
  exact ((List.take_sublist ..).map _).sum_le_sum (by simp)
theorem releasedIn_le (k : ℕ) : y.releasedIn k ≤ y.released := by
  rw [Tale.released, Tale.releasedIn, Tale.releasedIn, List.take_length]
  exact ((List.take_sublist ..).map _).sum_le_sum (by simp)
end Tale

theorem sent_under (W : Words64) (s : Story) (h : (tale s).released < 2 ^ 32) (p : Usize) :
    Story.sent_under s p ⦃ r => r.map (bytes ·.val) = (tale s).sentUnder p.val ⦄ := by
  have := size_max W
  unfold Story.sent_under Story.sent_under_loop Tale.sentUnder
  generalize hy : tale s = y at *
  have es : y.steps = s.steps.val.map strideOf := hy ▸ rfl
  have ls : y.steps.length = s.steps.val.length := by simp [es]
  refine index_loop _ (fun k (x : Usize × Option Digest) => x.1.val = y.releasedIn k ∧
    x.2.map (bytes ·.val) = ((y.steps.zipIdx.take k).find? fun s => p.val < y.releasedIn (s.2 + 1)).map (·.1.d)) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, o⟩ hi e ⟨h1, h2⟩
    have hi : i.val < s.steps.val.length := by simpa using hi
    have r := Tale.releasedIn_succ y (ls ▸ hi)
    have le := Tale.releasedIn_le y (i.val + 1)
    have g : y.steps[i.val] = strideOf s.steps.val[i.val] := by simp [es]
    rw [g] at r
    dsimp only [strideOf] at h1 h2 r
    simp only [Story.sent_under_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    step as ⟨b, hb⟩
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.find?_append, Option.map_or, ← h2]
    cases o
    · by_cases c : p < b
      · simp only [Option.isNone_none, if_true, if_pos c, spec_ok]
        exact ⟨_, rfl, by dsimp only; omega, by simp [show p.val < y.releasedIn (i.val + 1) by scalar_tac, g, strideOf]⟩
      · simp only [Option.isNone_none, if_true, if_neg c, spec_ok]
        exact ⟨_, rfl, by dsimp only; omega, by simp [show ¬ p.val < y.releasedIn (i.val + 1) by scalar_tac]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, rfl⟩
  · rintro it it' ⟨a, o⟩ e ⟨-, h2⟩
    rw [List.take_of_length_le (by simp [ls])] at h2
    simpa [Story.sent_under_loop.body, e] using h2

/-- A loop on a..b that pushes one bunch for each position. -/
theorem bunch_loop (g : Usize → story.Bunch) (f : ℕ → Sheaf) (hf : ∀ i, sheaf (g i) = f i.val) (a b : Usize) (out : alloc.vec.Vec story.Bunch)
    (h : out.val.length + (b.val - a.val) ≤ Usize.max) (body) (hb : ∀ it out, body (it, out) = do
      let (o, it') ← nextOf it
      match o with
      | none => ok (done out)
      | some i => let out' ← alloc.vec.Vec.push out (g i); ok (cont (it', out'))) :
    loop body (⟨a, b⟩, out) ⦃ r => r.val.map sheaf = out.val.map sheaf ++ (List.range' a.val (b.val - a.val)).map f ⦄ := by
  refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec story.Bunch) => x.val.map sheaf = out.val.map sheaf ++ (List.range' a.val (k - a.val)).map f)
    _ _ _ _ (by simp) ?_ ?_
  · intro i it it' x h1 h2 e hx
    obtain ⟨w, ew, hw⟩ := push_eq x (g i) (by have := congrArg List.length hx; simp at this; omega)
    simp only [hb, nextOf, e, bind_tc_ok, uncurry_apply_pair, ew, spec_ok]
    refine .inl ⟨_, rfl, ?_⟩
    rw [hw, List.map_append, hx, show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat]
    simp [hf, h1]
  · intro it it' x e hx
    simp only [hb, nextOf, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [show max a.val b.val - a.val = b.val - a.val by omega] at hx⟩
/-- The open elements of one step, after m masked and a released positions. -/
def sheavesOf (p : Profile) (h m a : ℕ) (s : Stride) : List Sheaf := let b := a + s.released
  (if a = 0 ∧ 0 < b then [⟨s.d, 1, 0, 0, p.t.val⟩] else []) ++ (if a < b then [⟨s.d, 2, a, b, p.f.val + 1⟩] else []) ++
    (List.range' a (min b h - a)).map (⟨s.d, 3, ·, 0, p.t.val⟩) ++ (List.range' m s.masked).map (⟨s.d, 4, ·, 0, 1⟩)
theorem step_bunches (W : Words64) (s : story.Step) (p : Profile) (hp : p.f.val ≤ 8) (m a h : Usize) (out : alloc.vec.Vec story.Bunch)
    (h1 : out.val.length < 2 ^ 40) (h2 : m.val + s.masked.val < 2 ^ 32) (h3 : a.val + s.released.val < 2 ^ 32) :
    story.Step.bunches s p (m, a) h out ⦃ r => r.val.map sheaf = out.val.map sheaf ++ sheavesOf p h.val m.val a.val (strideOf s) ⦄ := by
  have := size_max W
  unfold story.Step.bunches
  simp only [uncurry_apply_pair]
  step as ⟨b, hb⟩
  simp only [sheavesOf, strideOf, ← hb]
  refine spec_bind (Pₘ := fun x => p = x.1 ∧ x.2.val.map sheaf = out.val.map sheaf ++
    if a.val = 0 ∧ 0 < b.val then [⟨bytes s.d.val, 1, 0, 0, p.t.val⟩] else []) ?_ ?_
  · split_ifs <;> step* <;> simp_all [sheaf, story.KEYS]
  rintro ⟨p1, o1⟩ ⟨e0, e1⟩
  obtain rfl : p = p1 := e0
  have l1 : o1.val.length ≤ out.val.length + 1 := by have := congrArg List.length e1; split_ifs at this <;> simp at this <;> omega
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun x => p = x.1 ∧ x.2.val.map sheaf = o1.val.map sheaf ++
    if a.val < b.val then [⟨bytes s.d.val, 2, a.val, b.val, p.f.val + 1⟩] else []) ?_ ?_
  · split_ifs <;> step* <;> simp_all [sheaf, story.KEEPERS]
  rintro ⟨p1, o2⟩ ⟨e0, e2⟩
  obtain rfl : p = p1 := e0
  have l2 : o2.val.length ≤ o1.val.length + 1 := by have := congrArg List.length e2; split_ifs at this <;> simp at this <;> omega
  simp only [uncurry_apply_pair]
  step as ⟨c, hc⟩
  have hc : c.val = min b.val h.val := by scalar_tac
  refine spec_bind (bunch_loop (⟨s.d, story.BODY, ·, 0#usize, p.t⟩) (⟨bytes s.d.val, 3, ·, 0, p.t.val⟩) (fun _ => by simp [sheaf, story.BODY]) a c o2
    (by omega) _ fun _ _ => rfl) fun o3 e3 => ?_
  have l3 : o3.val.length = o2.val.length + (c.val - a.val) := by simpa using congrArg List.length e3
  step as ⟨d, hd⟩
  refine spec_mono (bunch_loop (⟨s.d, story.MASK, ·, 0#usize, 1#usize⟩) (⟨bytes s.d.val, 4, ·, 0, 1⟩) (fun _ => by simp [sheaf, story.MASK]) m d o3
    (by omega) _ fun _ _ => rfl) fun o4 e4 => ?_
  dsimp only at e1 e2
  rw [e4, e3, e2, e1, hc, hd, Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
theorem sheavesOf_length (p : Profile) (h m a : ℕ) (s : Stride) : (sheavesOf p h m a s).length ≤ 2 + s.released + s.masked := by
  simp only [sheavesOf, List.length_append, List.length_map, List.length_range']
  split_ifs <;> simp <;> omega
theorem sheaves_eq (y : Tale) (p : Profile) (h : ℕ) : y.sheaves p h =
    ⟨y.first, 0, 0, 0, 2⟩ :: y.steps.zipIdx.flatMap fun s => sheavesOf p h (y.maskedIn s.2) (y.releasedIn s.2) s.1 := rfl
theorem story_bunches (W : Words64) (s : Story) (h : (tale s).masked + (tale s).released + (tale s).steps.length < 2 ^ 32) (i : Usize) (g : Group)
    (hp : Robust g.profile) : Story.bunches s g i ⦃ r => r.val.map sheaf = (tale s).sheaves g.profile i.val ⦄ := by
  have := size_max W
  unfold Story.bunches Story.bunches_loop
  rw [sheaves_eq]
  step as ⟨o, ho⟩
  have e0 : o.val.map sheaf = [⟨(tale s).first, 0, 0, 0, 2⟩] := by simp [ho, sheaf, story.COIN, tale]
  generalize hy : tale s = y at *
  have es : y.steps = s.steps.val.map strideOf := hy ▸ rfl
  have ls : y.steps.length = s.steps.val.length := by simp [es]
  refine append_loop' (fun x : Usize × Usize × alloc.vec.Vec story.Bunch => x.2.2.val.map sheaf) (fun k x => x.1.val = y.maskedIn k ∧ x.2.1.val = y.releasedIn k ∧
    x.2.2.val.length ≤ 1 + 2 * k + x.1.val + x.2.1.val) y.steps.zipIdx (fun s => sheavesOf g.profile i.val (y.maskedIn s.2) (y.releasedIn s.2) s.1) _
    (by simp [ls]) _ ⟨rfl, rfl, by simp [ho]⟩ _ _ ?_ ?_
  · rintro k it it' ⟨m, a, x⟩ hk e ⟨h1, h2, h3⟩ -
    have hk : k.val < s.steps.val.length := by simpa [ls] using hk
    have r := Tale.releasedIn_succ y (ls ▸ hk)
    have r' := Tale.maskedIn_succ y (ls ▸ hk)
    have le := Tale.releasedIn_le y (k.val + 1)
    have le' := Tale.maskedIn_le y (k.val + 1)
    have gk : y.steps[k.val] = strideOf s.steps.val[k.val] := by simp [es]
    rw [gk] at r r'
    dsimp only [strideOf] at h1 h2 h3 r r'
    simp only [Story.bunches_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hk]
    refine spec_bind (step_bunches W _ _ hp.f_le.2 m a i x (by omega) (by omega) (by omega)) fun w hw => ?_
    have lw := congrArg List.length hw
    have := sheavesOf_length g.profile i.val m.val a.val (strideOf s.steps.val[k.val])
    simp only [List.length_append, List.length_map, strideOf] at lw this
    step as ⟨m', hm⟩
    step as ⟨a', ha⟩
    exact ⟨_, rfl, by simp [hw, gk, h1, h2], by dsimp only; omega⟩
  · rintro it it' ⟨m, a, x⟩ e h -
    simp only [Story.bunches_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h, e0]; rfl⟩

end Refine.FrazilRobust.Proof
