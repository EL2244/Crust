import Refine.MoulinUnaided.Proof.ToolsCode
import Refine.MoulinUnaided.Proof.Program.Layout
/-! # Facts that the calls of src/prep.rs share -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {ch : Chan} {L : channel.Landed} {l : Landed} {fs : List Field}
/-- The entries d have the lengths of the fields fs. -/
def Lengths (d : List Bytes) (fs : List Field) : Prop := d.map List.length = fs.map (len ·.entry)
omit X in
theorem Seated.old {σ} (h : Seated ch σ) : ¬ ch.parties.IsNew ch.place ∧ ch.place < ch.parties.signers.length ∧
    ch.parties.signers = σ.signers ∧ ch.parties.signers.Nodup ∧ ∀ i ∈ ch.parties.signers, i ≤ 128 := by
  obtain ⟨rfl, a, b, c⟩ := h
  exact ⟨not_le.2 a, a, rfl, (List.isChain_iff_pairwise.1 b).imp ne_of_lt, fun i hi => (c i hi).2⟩
omit X in
theorem sized_of (old : ¬ ch.parties.IsNew ch.place) {d} (h : Lengths d fs) (plain : ∀ f ∈ fs, f.route ≠ .handed) :
    List.Forall₂ (Sized ch) fs (withFirst fs d).data := by
  have n : d.length = fs.length := by simpa using congrArg List.length h
  simp only [withFirst, n, Nat.sub_self, List.replicate_zero, List.append_nil]
  induction fs generalizing d with
  | nil => rw [List.length_eq_zero_iff.1 n]; exact .nil
  | cons f fs ih =>
    obtain _ | ⟨x, d⟩ := d
    · cases n
    simp only [Lengths, List.map_cons, List.cons.injEq] at h
    refine .cons (fun _ c => ?_) (ih h.2 (fun g hg => plain g (by simp [hg])) (by simpa using n))
    have := plain f (by simp)
    rw [h.1]; unfold Field.sent Field.entryOf; rw [if_pos c, if_neg old]
    cases e : f.route <;> simp_all
theorem first_round (w : Wide) {v : alloc.vec.Vec wire.Field} {d : alloc.vec.Vec (alloc.vec.Vec U8)} {x} (hf : FieldsAre v.val ch.parties fs)
    (hd : owned d.val = x) (few : x.length ≤ fs.length) (hs : ch.party → List.Forall₂ (Sized ch) fs (withFirst fs x).data) :
    channel.Round.with_first v d ⦃ R => RoundIs R ch (withFirst fs x) ⦄ := by
  have e : v.val.length = fs.length := by rw [← hf.eq, List.length_map]
  have e' : d.val.length = x.length := by rw [← hd, owned, List.length_map]
  refine spec_mono (with_first_spec w v d) fun R ⟨h1, h2⟩ => ⟨h1 ▸ hf, by rw [h2, hd, e, e']; rfl, ?_⟩
  by_cases p : ch.party
  · exact hs p
  · exact List.forall₂_of_length_eq_of_get (by simp [withFirst]; omega) fun _ _ _ c => absurd c p
omit X in
theorem Ends.either {α β : Type} {R : α → β → Prop} {r m} (h : Ends R r m) :
    (∃ a b, r = .Ok a ∧ m = .ok b ∧ R a b) ∨ ∃ e, r = .Err e ∧ m = .error e := by
  cases r <;> cases m <;> simp only [Ends] at h
  exacts [.inl ⟨_, _, rfl, rfl, h⟩, .inr ⟨_, rfl, h ▸ rfl⟩]
omit X in
theorem came_of {σ more} {i : ℕ} (hs : Seated ch σ) (hl : Heard ch fs L l) (hf : more <+: fs.drop i) :
    Came L l σ.signers.length i more := by
  obtain ⟨h1, h2, rfl⟩ := hl
  refine ⟨h1, by rw [h2.1, hs.old.2.2.1], fun k f e => ?_⟩
  have e' : l.fields[i + k]? = some f := by
    rw [← List.getElem?_drop]; exact (List.prefix_iff_getElem?.1 hf k (List.getElem?_eq_some_iff.1 e).1).trans (by
      rw [(List.getElem?_eq_some_iff.1 e).2])
  exact ⟨e', h2.1 ▸ (h2.2 _ f e').1 fun _ => .inl hs.old.1⟩
omit X in
/-- A first entry, and then the entries of an engine's message. -/
theorem entries_spec (y : alloc.vec.Vec U8) (d : alloc.vec.Vec (alloc.vec.Vec U8)) (h : d.val.length ≤ 700) :
    alloc.vec.Vec.append Global (alloc.slice.Slice.into_vec (Array.make 1#usize [y]).to_slice) d ⦃ r =>
      owned r.1.val = bytes y.val :: owned d.val ⦄ := by
  have := usize_big
  unfold alloc.vec.Vec.append
  rw [dif_pos (by simp [alloc.slice.Slice.into_vec]; omega)]
  exact (spec_ok _).2 (by simp [owned, alloc.slice.Slice.into_vec])
omit X in
theorem Lengths.count {d} (h : Lengths d fs) : d.length = fs.length := by simpa using congrArg List.length h
variable {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {Ly} (B : Box I Ly En σ)
include B
theorem Box.public : ∃ p, program.Program.public Ly = ok p := by
  have := B.places.2.1
  have := usize_big
  have fresh : Ly.fresh ⦃ _ => True ⦄ := by
    have h := B.products
    unfold layout.Layout.products at h
    unfold layout.Layout.fresh
    cases e : layout.SLOTS * Ly.ciphertexts <;> simp_all
  refine (spec_imp_exists (P := fun _ => True) ?_).imp fun _ h => h.1
  unfold program.Program.public
  refine spec_bind B.products fun r hr => ?_
  step as ⟨_, _⟩
  refine spec_bind fresh fun _ _ => ?_
  step as ⟨_, _⟩
  step as ⟨_, _⟩
  simp [Prog.layout_clone, secret_new]
theorem Box.plain (s) : ∀ f ∈ En.fields s σ.signers.length, f.route ≠ .handed := fun f hf e => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
  have := ((B.shape s).2 i f hi).2.2
  split_ifs at this <;> simp [e] at this
/-- The first field of the products. -/
theorem Box.first : ∃ f b, (En.fields .multiply σ.signers.length)[0]? = some f ∧ f.src = .signers ∧ f.dst = .signers ∧
    f.route = .products En.shown.length ((List.range σ.signers.length).map fun j => (En.held j σ.signers.length).length) ∧
    f.entry = [⟨B.np, b, 2 ^ b⟩] := by
  obtain ⟨f, t, e⟩ := List.exists_cons_of_ne_nil B.places.2.2.1
  have e : (En.fields .multiply σ.signers.length)[0]? = some f := by simp [e]
  obtain ⟨a, b, c⟩ := (B.shape .multiply).2 0 f e
  rw [if_pos ⟨rfl, rfl⟩] at c
  obtain ⟨c, k, d⟩ := c
  exact ⟨f, k, e, a, b, c, d⟩

/-! ## Ranges of places -/
omit B X in
theorem Covers.step {r : List (core.ops.range.Range Usize)} {a l} (h : Covers r a l) {k} (hk : k < r.length) :
    ∃ m, ((r.take k).flatMap fun x => List.range' x.start.val (x.end.val - x.start.val)) = (l.take m).map (a + ·) ∧
      m + (r[k].end.val - r[k].start.val) ≤ l.length ∧ r[k].start.val ≤ r[k].end.val ∧
      m = ((r.take k).map fun x => x.end.val - x.start.val).sum ∧
      ∀ j < r[k].end.val - r[k].start.val, r[k].start.val + j = a + l.getD (m + j) 0 := by
  have e := h.2
  rw [← List.take_append_drop k r, List.flatMap_append, List.drop_eq_getElem_cons hk, List.flatMap_cons] at e
  set u := (r.take k).flatMap fun x => List.range' x.start.val (x.end.val - x.start.val) with hu
  have len := congrArg List.length e
  simp only [List.length_append, List.length_range', List.length_map] at len
  refine ⟨u.length, by rw [List.map_take, ← e, List.take_left], by omega, h.1 _ (List.getElem_mem hk), by
    simp [hu, List.length_flatMap], fun j hj => ?_⟩
  have := congrArg (·[u.length + j]?) e
  simp only [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_append_left (show j < (List.range' _ _).length by simpa using hj), List.getElem?_range' hj, Nat.one_mul] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at *
  simpa using this
omit B X in
theorem Covers.total {r : List (core.ops.range.Range Usize)} {a l} (h : Covers r a l) :
    (r.map fun x => x.end.val - x.start.val).sum = l.length := by
  simpa [List.length_flatMap] using congrArg List.length h.2
omit B X in
theorem Holding.set {v : List U64} {x : List Fp} (h : Holding v x) (i : ℕ) {w : U64} {a : Fp} (hw : Word w a) :
    Holding (v.set i w) (x.set i a) := by
  unfold Holding nats at *
  rw [List.map_set, List.map_set, h, show w.val = a.val from hw]
omit B X in
theorem sorted_filter {l : List ℕ} {n : ℕ} (h : l.IsChain (· < ·)) (lt : ∀ i ∈ l, i < n) : (List.range n).filter (· ∈ l) = l :=
  have p := List.isChain_iff_pairwise.1 h
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a b.not_gt) (List.pairwise_lt_range.filter _) p
    ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (p.imp ne_of_lt)).2 fun i => by simpa using lt i)
end Refine.MoulinUnaided.Wire
