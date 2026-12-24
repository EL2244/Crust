import Refine.FrazilRobust.Proof.List.Step
import Refine.FrazilRobust.Proof.Rows
import Refine.FrazilRobust.Proof.Case
/-! # The reading of a held list, and (Z1) and (Z2) -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

section
variable {α β γ σ : Type} {s : σ}
theorem andThen_ok {x : Calling α} {f : α → Move β σ} {y} (h : x.andThen s f = .ok y) :
    (∃ e, x.run = .ok (.error e) ∧ y = (.error e, s)) ∨ ∃ a, x.run = .ok (.ok a) ∧ f a = .ok y := by
  obtain ⟨e | a, ha, h⟩ := ok_of_bind h
  exacts [.inl ⟨e, ha, (ok_inj h).symm⟩, .inr ⟨a, ha, h⟩]
theorem andThen_bind (x : Calling α) (g : α → Calling γ) (f : γ → Move β σ) : (x >>= g).andThen s f = x.andThen s fun a => (g a).andThen s f := by
  show x.run >>= _ >>= _ = x.run >>= _
  rw [bind_assoc]; congr 1; funext y; cases y
  exacts [bind_tc_ok .., rfl]
theorem andThen_plainly (x : Except Abort α) (f : α → Move β σ) :
    (plainly x).andThen s f = match x with | .ok a => f a | .error e => .ok (.error e, s) := by cases x <;> exact bind_tc_ok ..
theorem andThen_pure (a : α) (f : α → Move β σ) : (pure a : Calling α).andThen s f = f a := bind_tc_ok ..
theorem andThen_test (c : Prop) (e) (f : Unit → Move β σ) : (test c e).andThen s f = if c then f () else .ok (.error e, s) := by
  rw [test, andThen_plainly, need]; split_ifs <;> rfl
theorem andThen_rich {x : Option α} {f : α → Move β σ} {y} (h : (rich x).andThen s f = .ok y) : ∃ a, x = some a ∧ f a = .ok y := by
  obtain ⟨e, u, -⟩ | ⟨a, u, v⟩ := andThen_ok h <;> obtain ⟨_, rfl, ⟨⟩⟩ := rich_ok u
  exact ⟨_, rfl, v⟩
end

/-- All fields as the code holds them, with no claim on those of an open list. -/
def kept (l : list.List) : Opened := { raw l with held := true }
theorem view_of {l o} (h : IsList l o) : ∃ s ch pt pk nm, o = { raw l with tale := { tale l.story with shown := s }, chain := ch, points := pt, picks := pk, numbers := nm } ∧
    ((tale l.story).steps ≠ [] → s = (tale l.story).shown) := by
  rw [← h.1, opened_eq]
  split <;> rename_i c
  · exact ⟨_, _, _, _, _, by simp only [Opened.shut, raw, c]; rfl, fun q => if_neg q⟩
  · exact ⟨_, _, _, _, _, rfl, fun _ => rfl⟩
theorem fit_kept {g j l o} (h : IsList l o) (f : FitList g j o) : FitList g j (kept l) := by
  obtain ⟨s, ch, pt, pk, nm, rfl, e⟩ := view_of h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3, a4, a5⟩, -, a7⟩, b1, b2, b3⟩, c, -, d, e', f⟩ := f
  have n (q : (tale l.story).steps ≠ []) : (tale l.story).shown.length = 64 := e q ▸ b3 q
  exact ⟨⟨⟨⟨⟨a1, a2⟩, a3, a4, a5⟩, fun q => n fun z => absurd (counts_nil z).2 (Nat.ne_of_gt q), a7⟩, b1, b2, n⟩, c, fun q => absurd rfl q, d, e', f⟩
theorem isList_with {l o} (h : IsList l o) (v : alloc.vec.Vec list.Body) (q : Option (story.Quarrel × story.Open)) (n : U64) (r : ∀ x ∈ q, RedSix x.2.p.val) :
    IsList { l with bodies := v, quarrel := q, signed := n }
      { o with bodies := v.val.map sealedOf, quarrel := q.map fun x => (feud x.1, both x.2), signed := n.val } := by
  refine ⟨?_, h.2.1, r⟩
  rw [← h.1, opened_eq, opened_eq]; dsimp only; split <;> rfl
theorem fields_eq {l o} (h : IsList l o) : o.quarrel = l.quarrel.map (fun x => (feud x.1, both x.2)) ∧ o.signed = l.signed.val ∧ o.tale.d = (tale l.story).d := by
  obtain ⟨s, ch, pt, pk, nm, rfl, -⟩ := view_of h
  exact ⟨rfl, rfl, rfl⟩
variable [X : Ext]
theorem isList_bodies {l o} (h : IsList l o) (i : Usize) (hi : i.val < l.bodies.val.length) (b : list.Body) (f : Sealed → Sealed)
    (e : sealedOf b = f (sealedOf l.bodies.val[i.val])) : IsList { l with bodies := l.bodies.set i b } { o with bodies := o.bodies.modify i.val f } := by
  have := isList_with h (l.bodies.set i b) l.quarrel l.signed h.2.2
  rwa [← (fields_eq h).1, ← (fields_eq h).2.1, show (l.bodies.set i b).val.map sealedOf = o.bodies.modify i.val f by
    rw [bodies_eq h, alloc.vec.Vec.set_val_eq, List.map_set, e, List.modify_eq_set_get _ (by simpa using hi)]; simp] at this
theorem fit_bodies {g j o} (h : FitList g j o) (i : ℕ) (f : Sealed → Sealed)
    (hf : ∀ b ∈ o.bodies[i]?, (f b).terms = b.terms ∧ (f b).places = b.places ∧ (f b).asked.length ≤ 2) : FitList g j { o with bodies := o.bodies.modify i f } := by
  refine ⟨h.tale, h.seats, h.work, ⟨by simpa using h.bodies.1, fun b hb => ?_⟩, h.sent, h.quarrel⟩
  obtain ⟨k, e⟩ := List.mem_iff_getElem?.1 hb
  rw [List.getElem?_modify] at e
  obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 e
  have := h.bodies.2 a (List.mem_of_getElem? ea)
  split
  · subst ‹i = k›; obtain ⟨u, v, w⟩ := hf a ea; exact ⟨u ▸ this.1, v ▸ this.2.1, w⟩
  · exact this
theorem body_at {l o} (h : IsList l o) {i : ℕ} (hi : i < l.bodies.val.length) : o.bodies[i]! = sealedOf l.bodies.val[i] := by simp [bodies_eq h, hi]
theorem places_sized {g j l o} (h : IsList l o) (f : FitList g j o) {i : ℕ} (hi : i < l.bodies.val.length) : Sized 1280 q l.bodies.val[i].places.val.val := by
  have := (f.bodies.2 (sealedOf l.bodies.val[i]) (bodies_eq h ▸ List.mem_map_of_mem (List.getElem_mem hi))).2.1
  exact ⟨(nats_length _).symm.trans this.1, fun x hx => this.2 _ (List.mem_map_of_mem hx)⟩

theorem sent_under_spec (W : Words64) {g j l o} (h : IsList l o) (f : FitList g j o) (i : Usize) :
    story.Story.sent_under l.story i ⦃ r => r.map (bytes ·.val) = o.tale.sentUnder i.val ⦄ := by
  have := small_counts (fit_kept h f).tale.1.toSized
  obtain ⟨s, ch, pt, pk, nm, rfl, -⟩ := view_of h
  exact (((tales_holds W).2.2 l.story).2.2.1 (by change (tale _).released ≤ (tale _).masked ∧ (tale _).masked ≤ _ ∧ (tale _).steps.length ≤ _ at this; omega) i).1
theorem sums_spec (W : Words64) {h : Holder} (hh : FitHolder h) {j l o} (hl : IsList l o) (f : FitList h.share.group j o) (d : Digest) (i : Usize) (v : Slice U8)
    (hi : i.val < l.bodies.val.length) {w} (e : o.sums h i.val (bytes d.val) (bytes v.val) = some w) :
    list.List.sums l h d i v ⦃ r => elsF r.val = w ∧ RedF r.val ∧ r.val.length ≤ 9 ⦄ := by
  obtain ⟨χ, ec, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a, b⟩ := (opens_holds W).2.2.2.2 _ hh.holds.share.group.row
  have lc : χ.length = bundles h.share.group.profile := by
    obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 ec
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 u
    simp
  unfold list.List.sums
  simp only [group_eq, bind_tc_ok, index_eq _ i hi, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ct.open_slice]
  refine spec_bind (a d i v χ ec) fun u ⟨u1, u2⟩ => spec_bind (b _ _ (by simpa using u2) (by simpa [← u1, elsF] using lc)
    (by simpa using places_sized hl f hi)) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨by rw [r1, body_at hl hi]; simp [u1, sealedOf], r2, ?_⟩
  have := congrArg List.length r1
  have := hh.sizes.lanes; have := hh.sizes.f
  simp [elsF, laneSums] at *; omega

theorem showings : Showings := by
  intro aes hX h hh l o i
  dsimp only
  intro hl hf hi
  have W := hX.words
  have := umax W
  have hi : i.val < l.bodies.val.length := by simpa [bodies_eq hl] using hi
  have sized := places_sized hl hf hi
  refine ⟨?_, fun v x hv e => ?_⟩
  · unfold list.List.places
    simp only [index_eq _ i hi, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ct.open_slice]
    refine spec_mono (SeedEngine.Proof.put_values_spec W _ _ 23#usize (by simp) (by simp [sized.1]) (by simp) fun x hx =>
      (sized.2 x (by simpa using hx)).trans (by decide)) fun r hr => ?_
    rw [hr, body_at hl hi]; simp [sealedOf]
  unfold list.List.lanes
  refine spec_bind (sent_under_spec W hl hf i) fun r hr => ?_
  rw [Opened.lanesOn, ← hr, body_at hl hi] at e
  rcases r with _ | d
  · cases try_inj.1 e; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have asked := (hf.bodies.2 (sealedOf l.bodies.val[i.val]) (bodies_eq hl ▸ List.mem_map_of_mem (List.getElem_mem hi))).2.2
  simp only [sealedOf, List.length_map] at asked e
  simp only [index_mut_eq _ i hi, bind_tc_ok, uncurry_apply_pair, list.Body.ask]
  split <;> rename_i c
  · erw [must_some, need_neg (by simpa [UScalar.eq_equiv] using c)] at e
    cases try_inj.1 e
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_eq]
    exact (spec_ok _).2 ⟨rfl, by rw [show l.bodies.set i l.bodies.val[i.val] = l.bodies from vec_ext (by simp)]⟩
  erw [must_some, need_pos (by simpa [UScalar.eq_equiv] using c), ok_bind] at e
  obtain ⟨w, ew, e⟩ := drawn_bind e
  cases pure_some.1 e
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair, bind_assoc]
  refine spec_bind (copy_into _ v (by simpa using hv)) fun s es => spec_bind (push_at W _ _ (by omega)) fun a ea => ?_
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
  have hl' := isList_bodies hl i hi { l.bodies.val[i.val] with asked := a, proved := false }
    (fun b => { b with asked := b.asked ++ [bytes v.val], proved := false }) (by simp [sealedOf, ea, es])
  have hf' := fit_bodies hf i.val (fun b => { b with asked := b.asked ++ [bytes v.val], proved := false }) fun b hb => ⟨rfl, rfl, by
    obtain rfl : sealedOf l.bodies.val[i.val] = b := by simpa [bodies_eq hl, hi] using hb
    have : l.bodies.val[i.val].asked.val.length ≠ 2 := by simpa [UScalar.eq_equiv] using c
    simp [sealedOf]; omega⟩
  refine spec_bind (sums_spec W hh hl' hf' d i v (by simpa using hi) (w := w) ?_) fun r ⟨r1, r2, r3⟩ => ?_
  · rw [← ew, Opened.sums, Opened.sums, body_at hl' (by simpa using hi), body_at hl hi]; simp [sealedOf]
  unfold list.List.lanes_loop
  refine spec_bind (index_loop _ (fun k (u : alloc.vec.Vec U8) => u.val.length = 32 * k ∧ bytes u.val = (elsF (r.val.take k)).flatMap fBytes)
    (fun u => bytes u.val = w.flatMap fBytes) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) fun u hu => (spec_ok _).2 ⟨⟨u, rfl, hu⟩, hl', hf'⟩
  · rintro k it it' u hk n ⟨u1, u2⟩
    have hk : k.val < r.val.length := by simpa using hk
    simp only [list.List.lanes_loop.body, n, bind_tc_ok, uncurry_apply_pair, index_eq _ k hk]
    refine spec_bind (SeedEngine.Proof.put_f_spec W u _ (by omega) (r2 _ (List.getElem_mem hk))) fun z ez => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [grown ez, fBytes, SeedEngine.Proof.fCoeffs_elF _ (r2 _ (List.getElem_mem hk)), Large.pack_length']; simp; omega
    · rw [ez, u2, List.take_succ_eq_append_getElem hk]; simp [elsF, -List.map_take, -List.take_append_getElem]
  · rintro it it' u n ⟨-, u2⟩
    simp only [list.List.lanes_loop.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [r1] using u2⟩

end Refine.FrazilRobust.Proof.Lists
