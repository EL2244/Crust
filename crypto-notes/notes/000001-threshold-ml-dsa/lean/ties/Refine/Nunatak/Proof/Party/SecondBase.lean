import Refine.Nunatak.Proof.Party.Ready
import Refine.Nunatak.Proof.ItemsSecond
import Refine.Nunatak.Proof.Steps
/-! # What an item of E₂ leaves, and the small steps toward it -/
noncomputable section
namespace Refine.Nunatak.Second
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

theorem vget {α : Type} (v : alloc.vec.Vec α) (i : Usize) {a : α} (h : v.val[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec v i l)
  rw [alloc.vec.Vec.index_slice_index, e, hr]
theorem vmut {α : Type} (v : alloc.vec.Vec α) (i : Usize) {a : α} (h : v.val[i.val]? = some a) : ∃ back,
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back) ∧
      ∀ f : α → α, (back (f a)).val = v.val.modify i.val f := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨⟨r, back⟩, e, rfl, hr⟩ := WP.spec_imp_exists (vec_change v i l)
  exact ⟨back, by rw [alloc.vec.Vec.index_mut_slice_index, e], hr⟩
theorem vpush {α : Type} (v : alloc.vec.Vec α) (a : α) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v a = ok w ∧ w.val = v.val ++ [a] := WP.spec_imp_exists (alloc.vec.Vec.push_spec v a h)
theorem wide (w : Words64) : Usize.max = 2 ^ 64 - 1 := by
  unfold Words64 at w
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, w]
theorem residual_eq (T : Type) (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem found_eq (n : Note) (p : Party) (id : Name) : found n p id = lastOf n p.val id := by
  unfold found lastOf; congr
theorem item_length (k : Fin 256) (pos : ℕ) (b : Bytes) : (item k pos b).length = b.length + 9 := by
  simp [item]; omega

/-- An approval as the notes hold it. -/
def noted (a : nunatak.party.Approval) : (Bytes × nunatak.Roles) × Bool := ((bytes a.formatted.val, a.roles), a.released)
/-- The approval a' is a, but for its flag. -/
def Kin (a a' : nunatak.party.Approval) : Prop := a' = { a with released := a'.released }
theorem Kin.refl (a : nunatak.party.Approval) : Kin a a := rfl
theorem Kin.trans {a a' a'' : nunatak.party.Approval} (h : Kin a a') (h' : Kin a' a'') : Kin a a'' := by
  unfold Kin at *; rw [h', h]
theorem Kin.noted {a a' : nunatak.party.Approval} (h : Kin a a') :
    noted a' = ((bytes a.formatted.val, a.roles), a'.released) := by rw [h]; rfl

variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {y y' : nunatak.party.Signing} {z : Session}
  {N N' : Notes} {st st' : MState} {k : ℕ} {a : nunatak.party.Approval}
/-- The marks move, and the session stays. -/
theorem _root_.Refine.Nunatak.Mid.marked (h : Mid O K p x y z N st) (l : Like x x') (m : Marks x' (N'.party p))
    (names : N'.names = N.names) (link : N'.link = N.link) (kp : Keeps st st' none) (note : (N'.party p).session = some z) :
    Mid O K p x' y z N' st' :=
  h.keep l m names link kp note rfl ⟨rfl, rfl, rfl⟩ h.session.notes.2.2.2.1
    (h.steps_keep l m names kp fun _ _ _ _ => by simp)
theorem released_eq (h : Mid O K p x y z N st) (ha : (N.approvals p)[k]? = some (noted a)) :
    isReleased N p k = (y.released || a.released) := by
  simp only [isReleased, h.note, ha, Option.elim, h.session.notes.2.2.2.1, noted]
theorem steps_in (h : Mid O K p x y z N st) (l : ∀ u ∈ z.steps, ∀ t ∈ u.attempt, t < x.attempts.val.length) :
    ∀ s ∈ y.steps.val, ∀ t ∈ Step.attempt s, t < x.attempts.val.length := by
  intro s hs t ht
  obtain ⟨c, lc, rfl⟩ := List.getElem_of_mem hs
  have f := h.session.steps
  have lz : c < z.steps.length := f.length_eq ▸ lc
  have := StepRel.attempt (x := x) ((List.forall₂_iff_get.1 f).2 c lc lz)
  exact l _ (List.getElem_mem lz) t (this ▸ ht)
theorem sound_in (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st) :
    ∀ u ∈ z.steps, ∀ t ∈ u.attempt, t < x.attempts.val.length := fun u hu t ht =>
  h.base.marks.length.1 ▸ ((s.session z h.note).2.2.2.2 u hu t ht).1

/-- The length and MAC of a start. -/
def startTest (L : Link) (log x : Bytes) : Except Abort Unit :=
  if x.length ≠ 832 then .error .Malformed else if ¬ L.Sealed "1" log x then .error .Mac else .ok ()
theorem check_start_note [nunatak.Ext] (R : Runs O) (h : Base O K p x N st) (t : Usize) {am}
    (ham : x.attempts.val[t.val]? = some am) (f b : Slice U8) (hf : f.val.length < 2 ^ 30) :
    nunatak.party.Party.check_start x t f b ⦃ r => Gives r (startTest (N.linkAt O.mac p t.val)
      (header ((N.party p).id t.val).1 ((N.party p).id t.val).2 (bytes f.val)) (bytes b.val)) fun _ _ => True ⦄ := by
  obtain ⟨u, hu, -⟩ := h.attempts _ am ham
  obtain ⟨B, -, i, H⟩ := h.batches u (List.mem_of_getElem? hu)
  obtain ⟨v, e₁, e₂, n₁, n₂⟩ := own_place h.number H.roles.1 H.roles.2
  obtain ⟨key, e, hk⟩ := WP.spec_imp_exists (R.link x.secret.pair.val[(B.roles 0).val]! u.sid)
  rw [(h.pieces _ n₂).2] at hk
  have id := (Marked.id h.marks.1 ham hu).1
  simp only [nunatak.party.Party.check_start, vget _ _ ham, vget _ _ hu, piece_keys_eq x _ v, e₂, e, wiped_new, wiped_read,
    bind_tc_ok, Std.uncurry_apply_pair, Notes.linkAt, id]
  simpa only [startTest, bytes_length] using check_start_spec (L := ⟨O.mac, _⟩) R.mac key _ _ f b (hk.trans H.link.symm) hf

variable (O K p k) in
/-- What an item leaves: o is the outcome in the notes and the model, from the notes N. -/
structure After (x : nunatak.party.Party) (a : nunatak.party.Approval) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (N : Notes)
    (o : (Except Abort (List Bytes) × Notes) × MState) (r : core.result.Result Unit Abort) (x' : nunatak.party.Party)
    (y' : nunatak.party.Signing) (a' : nunatak.party.Approval) (out' : alloc.vec.Vec (alloc.vec.Vec U8)) : Prop where
  names : o.1.2.names = N.names
  like : Like x x' ∧ x'.signing = x.signing
  approval : Kin a a' ∧ (o.1.2.approvals p)[k]? = some (noted a')
  mid : ∃ z', Mid O K p x' y' z' o.1.2 o.2 ∧ ∀ u ∈ z'.steps, ∀ t ∈ u.attempt, t < x'.attempts.val.length
  settled : Settled p N.names o
  gives : Gives r o.1.1 fun _ l => out'.val.map (bytes ·.val) = out.val.map (bytes ·.val) ++ l ∧ l.length ≤ 1 ∧
    ∀ b ∈ l, b.length ≤ 2 ^ 13
/-- An abort that changes nothing. -/
theorem After.refused {out e} (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st)
    (ha : (N.approvals p)[k]? = some (noted a)) :
    After O K p k x a out N ((.error e, N), st) (.Err e) x y a out :=
  ⟨rfl, ⟨.refl x, rfl⟩, ⟨rfl, ha⟩, ⟨z, h, sound_in h s⟩, s.ends, rfl⟩
/-- An abort that at most notes a forgery. -/
theorem After.noted {out e} (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st)
    (ha : (N.approvals p)[k]? = some (noted a)) (party : N'.party = N.party) (names : N'.names = N.names)
    (link : N'.link = N.link) (approvals : N'.approvals = N.approvals) :
    After O K p k x a out N ((.error e, N'), st) (.Err e) x y a out :=
  ⟨names, ⟨.refl x, rfl⟩, ⟨rfl, approvals ▸ ha⟩,
    ⟨z, h.marked (.refl x) (party ▸ h.base.marks) names link (.refl st none) (party ▸ h.note), sound_in h s⟩,
    show Ends p (N'.party p) N.names st from party ▸ s.ends, rfl⟩
/-- An abort that drops the nonce of attempt t. -/
theorem drop_after {x₀ : nunatak.party.Party} {N₀ : Notes} {out} {e : Abort} (t : Usize) (h : Mid O K p x y z N st)
    (like : Like x₀ x ∧ x.signing = x₀.signing) (rg : Ranges x) (ht : t.val < x.attempts.val.length)
    (l : ∀ u ∈ z.steps, ∀ t ∈ u.attempt, t < x.attempts.val.length)
    (ha : (N'.approvals p)[k]? = some (noted a)) (party : N'.party p = (N.party p).drop t.val)
    (names : N'.names = N.names ∧ N.names = N₀.names) (link : N'.link = N.link) (kp : Keeps st st' none)
    (E : Ends p (N'.party p) N₀.names st') :
    ∃ x', nunatak.party.Party.drop_nonce x t e = ok (e, x') ∧
      After O K p k x₀ a out N₀ ((.error e, N'), st') (.Err e) x' y a out := by
  obtain ⟨⟨e', x'⟩, d, rfl, d₁, d₂⟩ := WP.spec_imp_exists (drop_nonce_spec x t e rg ht)
  obtain ⟨m, lk⟩ := h.base.marks.drop ht d₁ d₂
  refine ⟨x', d, names.1.trans names.2, ⟨like.1.trans lk, ?_⟩, ⟨rfl, ha⟩,
    ⟨z, h.marked lk (party ▸ m) names.1 link kp (by rw [party]; exact h.note), fun u hu v hv => lk.length.1 ▸ l u hu v hv⟩,
    E, rfl⟩
  rw [← like.2, ← d₂]

end Refine.Nunatak.Second
