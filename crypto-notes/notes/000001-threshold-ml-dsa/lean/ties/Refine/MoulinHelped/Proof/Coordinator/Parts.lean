import Refine.MoulinHelped.Proof.Coordinator.Reads
import Refine.MoulinHelped.Proof.Wire.Landed
import Refine.MoulinHelped.Statement.CoordinatorRounds
open Common MoulinHelped MoulinHelped.ByteBlame
/-! # Messages cut into fields -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
variable {G : Setup} {l l' : Link G} {j : Party G} {p : ByteBlame.Parts G} {c : wire.Cut} {f : MoulinHelped.Field G} {n : ℕ}

theorem pieces_fit {L : List (Form × ℕ)} {q : List Bytes} (h : List.Forall₂ FitsPiece L q) :
    pieces (L.map fun x => x.1.size + x.2) q.flatten = q := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.flatten_cons, pieces, ← a.length, List.take_left', List.drop_left', ih] <;> rfl
theorem cutBy_iff {L : List (Form × ℕ)} {d : Bytes} {q : List Bytes} : cutBy L d = some q ↔ q.flatten = d ∧ List.Forall₂ FitsPiece L q := by
  constructor
  · intro e
    have hs : (cutBy L d).isSome := by simp [e]
    obtain ⟨q', rfl, h⟩ := (cut_isSome_iff L d).1 hs
    rw [cutBy_eq hs, pieces_fit h] at e
    cases e; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    rw [cutBy_eq ((cut_isSome_iff L _).2 ⟨q, rfl, h⟩), pieces_fit h]
theorem fits_size {L : List (Form × ℕ)} {q : List Bytes} (h : List.Forall₂ FitsPiece L q) : q.flatten.length = sizeOf' L := cut_sizes h
/-- The pieces q dealt out to the fields. -/
def dealOut (φ : MoulinHelped.Field G → List (Form × ℕ)) : List (MoulinHelped.Field G) → List Bytes → ByteBlame.Parts G
  | [], _ => [] | f :: fs, q => (f, q.take (φ f).length) :: dealOut φ fs (q.drop (φ f).length)
theorem foldl_dealOut (φ : MoulinHelped.Field G → List (Form × ℕ)) : ∀ (fs : List (MoulinHelped.Field G)) (o : ByteBlame.Parts G) (q : List Bytes),
    (fs.foldl (fun (x : ByteBlame.Parts G × List Bytes) f => (x.1 ++ [(f, x.2.take (φ f).length)], x.2.drop (φ f).length)) (o, q)).1 = o ++ dealOut φ fs q
  | [], o, q => by simp [dealOut]
  | f :: fs, o, q => by rw [List.foldl_cons, foldl_dealOut φ fs, dealOut, List.append_assoc]; rfl
def PartedBy (φ : MoulinHelped.Field G → List (Form × ℕ)) (p : ByteBlame.Parts G) (fs : List (MoulinHelped.Field G)) : Prop :=
  List.Forall₂ (fun (x : MoulinHelped.Field G × List Bytes) f => x.1 = f ∧ List.Forall₂ FitsPiece (φ f) x.2) p fs
theorem dealOut_parted {φ : MoulinHelped.Field G → List (Form × ℕ)} : ∀ {fs : List (MoulinHelped.Field G)} {q : List Bytes}, List.Forall₂ FitsPiece (fs.flatMap φ) q →
    PartedBy φ (dealOut φ fs q) fs ∧ (dealOut φ fs q).flatMap (·.2) = q
  | [], q, h => by cases h; exact ⟨.nil, rfl⟩
  | f :: fs, q, h => by
    rw [List.flatMap_cons] at h
    have a : List.Forall₂ FitsPiece (φ f) (q.take (φ f).length) ∧ List.Forall₂ FitsPiece (fs.flatMap φ) (q.drop (φ f).length) :=
      ⟨by simpa using List.forall₂_take (φ f).length h, by simpa using List.forall₂_drop (φ f).length h⟩
    obtain ⟨i1, i2⟩ := dealOut_parted a.2
    exact ⟨.cons ⟨rfl, a.1⟩ i1, by rw [dealOut, List.flatMap_cons, i2, List.take_append_drop]⟩
theorem parted_dealOut {φ : MoulinHelped.Field G → List (Form × ℕ)} {fs : List (MoulinHelped.Field G)} (h : PartedBy φ p fs) :
    List.Forall₂ FitsPiece (fs.flatMap φ) (p.flatMap (·.2)) ∧ dealOut φ fs (p.flatMap (·.2)) = p := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x f p fs a _ ih =>
    obtain ⟨g, y⟩ := x
    obtain ⟨rfl, a⟩ := a
    refine ⟨List.rel_append a ih.1, ?_⟩
    rw [List.flatMap_cons, dealOut, List.take_left' a.length_eq.symm, List.drop_left' a.length_eq.symm, ih.2]
theorem whole_eq (p : ByteBlame.Parts G) : whole p = (p.flatMap (·.2)).flatten := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [whole, List.flatMap_cons, List.flatten_append] at ih ⊢; rw [ih]
theorem partsH_dealOut (d : Bytes) : partsH l j d = (cutBy (l.fields.flatMap (formH l j)) d).map (dealOut (formH l j) l.fields) :=
  congrArg (Option.map · _) (funext fun q => foldl_dealOut (formH l j) l.fields [] q)
/-- A message is cut just when it is a row of pieces of the due forms. -/
theorem partsH_iff {d : Bytes} : partsH l j d = some p ↔ Parted l j p ∧ d = whole p := by
  rw [partsH_dealOut, Option.map_eq_some_iff, whole_eq]
  constructor
  · rintro ⟨q, e, rfl⟩
    obtain ⟨rfl, h⟩ := cutBy_iff.1 e
    exact ⟨(dealOut_parted h).1, by rw [(dealOut_parted h).2]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, cutBy_iff.2 ⟨rfl, (parted_dealOut h).1⟩, (parted_dealOut h).2⟩
theorem partsH_isSome {d : Bytes} : (partsH l j d).isSome = (cutBy (l.fields.flatMap (formH l j)) d).isSome := by simp [partsH]
theorem formH_eq (h : ∀ s t, f ≠ .ciphertexts s t) : formH l j f = sentForm l j f := by
  cases f <;> first | rfl | exact absurd rfl (h _ _)
/-- With no ciphertexts in the round, the forms are those of the game. -/
theorem partsH_eq (h : ∀ s t, Field.ciphertexts s t ∉ l.fields) : partsH l j = ByteBlame.parts l j := by
  funext d
  have e : ∀ f ∈ l.fields, formH l j f = sentForm l j f := fun f hf => formH_eq fun s t x => h s t (x ▸ hf)
  unfold partsH ByteBlame.parts
  rw [List.flatMap_congr e]
  refine congrArg (Option.map · _) (funext fun q => congrArg _ ?_)
  exact List.foldl_ext _ _ _ fun a f hf => by simp only [e f hf]
/-- Outside the split round the statement's forms are these. -/
theorem formK_eq (h : ∀ s x, f = .sum s x → l.task.receivers = ∅) : formK l j f = formH l j f := by
  cases f <;> first | rfl | simp [formK, formH, h _ _ rfl]
theorem partsK_eq (ok : RoundOk l) : partsK l j = partsH l j := by
  funext d
  have e : ∀ f ∈ l.fields, formK l j f = formH l j f := fun f hf => formK_eq fun s x c => ok.sums s x (c ▸ hf)
  unfold partsK partsH
  rw [List.flatMap_congr e]
  refine congrArg (Option.map · _) (funext fun q => congrArg _ ?_)
  exact List.foldl_ext _ _ _ fun a f hf => by simp only [e f hf]
theorem formedK_eq (ok : RoundOk l) (m) : formedK l m = formedH l m := by
  unfold formedK formedH handView
  split
  · split
    · rename_i s x e; rw [if_neg (not_not.2 (ok.sums s x (by simp [e])))]
    · rfl
  · rfl
theorem Alike.formH (h : Alike l l') : Coordinator.formH l' j = Coordinator.formH l j := by
  funext f; cases f <;> simp only [Coordinator.formH, sentForm, h.t, h.n]
theorem Alike.parted (h : Alike l l') : Parted l' j p ↔ Parted l j p := by rw [Parted, Parted, h.formH, h.fields]
theorem Alike.cuts (h : Alike l l') {cuts m} : CutsAre l' cuts m ↔ CutsAre l cuts m := by
  simp only [CutsAre, MsgIs, messageSizes, h.parted, h.formH, h.fields, h.t]
theorem forall₂_congr_right {α β : Type} {R S : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (e : ∀ x, ∀ y ∈ b, R x y → S x y) : List.Forall₂ S a b := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (e _ _ (by simp) r) (ih fun x y hy => e x y (by simp [hy]))
theorem CutsAre.congr {cuts m m'} (h : CutsAre l cuts m) (e : ∀ j ∈ partyList l.task, m' j = m j) : CutsAre l cuts m' :=
  forall₂_congr_right h fun _ j hj r => (e j hj).symm ▸ r
theorem CutsAre.length {cuts m} (h : CutsAre l cuts m) : cuts.length = (partyList l.task).length := List.Forall₂.length_eq h
theorem forall₂_place {α : Type} {R : α → Party G → Prop} {a : List α} {t : MoulinHelped.Task G} (h : List.Forall₂ R a (partyList t)) (hj : j ∈ partyList t) :
    ∃ hp : placeOf t j < a.length, R a[placeOf t j] j := by
  have hp := placeOf_lt hj
  refine ⟨h.length_eq ▸ hp, ?_⟩
  have := (List.forall₂_iff_get.1 h).2 _ (h.length_eq ▸ hp) hp
  rwa [List.get_eq_getElem, List.get_eq_getElem, show (partyList t)[placeOf t j] = j from List.getElem_idxOf hp] at this
theorem CutsAre.at {cuts m} (h : CutsAre l cuts m) (hj : j ∈ partyList l.task) :
    ∃ hp : placeOf l.task j < cuts.length, MsgIs l j cuts[placeOf l.task j] (m j) := forall₂_place h hj
theorem forall₂_at {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {n : ℕ} {y : β} (e : b[n]? = some y) :
    ∃ hn : n < a.length, R a[n] y := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact ⟨h.length_eq ▸ hn, (List.forall₂_iff_get.1 h).2 _ (h.length_eq ▸ hn) hn⟩
theorem Parted.at (h : Parted l j p) (hf : l.fields[n]? = some f) : ∃ y, p[n]? = some (f, y) ∧ List.Forall₂ FitsPiece (formH l j f) y := by
  obtain ⟨hn, e, a⟩ := forall₂_at h hf
  exact ⟨_, by rw [List.getElem?_eq_getElem hn, ← e], a⟩
theorem Parted.length (h : Parted l j p) : p.length = l.fields.length := List.Forall₂.length_eq h
theorem take_one_flatten (y : List Bytes) : (y.take 1).flatten = y.headD [] := by cases y <;> simp
theorem flatMap_range {α β : Type} (p : List α) (g : α → List β) : p.flatMap g = (List.range p.length).flatMap fun n => p[n]?.elim [] g := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p x ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, List.range_succ, List.flatMap_append]
    congr 1
    · exact List.flatMap_congr fun n hn => by rw [List.getElem?_append_left (List.mem_range.1 hn)]
    · simp
theorem untagged_eq (h : Parted l j p) : untagged p = (List.range l.fields.length).flatMap (entryOf p) := by
  rw [untagged, flatMap_range, h.length]
  refine List.flatMap_congr fun n _ => congrArg _ (funext fun x => ?_)
  obtain ⟨f, y⟩ := x
  cases f <;> simp only [entryPart, isTagged, if_true, Bool.false_eq_true, if_false, take_one_flatten]
theorem part_append {α : Type} (f : MoulinHelped.Field G) (y : List α) : entryPart f y ++ tagPart f y = y := by
  unfold entryPart tagPart; split
  exacts [List.take_append_drop 1 y, List.append_nil y]
theorem Forall₂.entryPart {L : List (Form × ℕ)} {y : List Bytes} (h : List.Forall₂ FitsPiece L y) :
    List.Forall₂ FitsPiece (Coordinator.entryPart f L) (Coordinator.entryPart f y) ∧ List.Forall₂ FitsPiece (tagPart f L) (tagPart f y) := by
  unfold Coordinator.entryPart tagPart; split
  exacts [⟨List.forall₂_take 1 h, List.forall₂_drop 1 h⟩, ⟨h, .nil⟩]
theorem sliceAt_flatten : ∀ (q : List Bytes) (n : ℕ), sliceAt (q.map List.length) n q.flatten = q.getD n []
  | [], n => by simp [sliceAt]
  | a :: q, 0 => by simp [sliceAt]
  | a :: q, n + 1 => by
    have := sliceAt_flatten q n
    simp only [sliceAt, List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons, List.getD_cons_succ] at this ⊢
    rw [← List.drop_drop, List.drop_left' rfl, this]
/-- The entry and the tags of each field, in a row. -/
def halves (p : ByteBlame.Parts G) : List Bytes := p.flatMap fun x => [(entryPart x.1 x.2).flatten, (tagPart x.1 x.2).flatten]
theorem halves_flatten (p : ByteBlame.Parts G) : (halves p).flatten = whole p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [halves, whole, List.flatMap_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
                   rw [ih, ← List.flatten_append, part_append]
theorem halves_sizes (h : Parted l j p) : (halves p).map List.length = messageSizes l j := by
  unfold messageSizes Parted at *
  generalize l.fields = fs at h
  induction h with
  | nil => rfl
  | @cons x f p fs a _ ih =>
    obtain ⟨rfl, a⟩ := a
    simp only [halves, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih, fits_size (Forall₂.entryPart a).1, fits_size (Forall₂.entryPart a).2]
theorem halves_at : ∀ (p : ByteBlame.Parts G) (n : ℕ), (halves p).getD (2 * n) [] = entryOf p n ∧ (halves p).getD (2 * n + 1) [] = tagsOf p n
  | [], n => by simp [halves, entryOf, tagsOf]
  | x :: p, 0 => ⟨rfl, rfl⟩
  | x :: p, n + 1 => halves_at p n
theorem messageSizes_length : (messageSizes l j).length = 2 * l.fields.length := by
  rw [messageSizes, List.length_flatMap]; simp [Nat.mul_comm]
/-- Pieces 2 n and 2 n + 1 of a cut message are the entry and the tags of field n. -/
theorem MsgIs.entry_spec (h : MsgIs l j c p) {i : Usize} (hn : n < l.fields.length) (e : i.val = 2 * n) :
    c.at i ⦃ r => bytes r.val = entryOf p n ⦄ :=
  spec_mono (h.2.at_spec (by rw [messageSizes_length]; omega)) fun r hr => by
    rw [hr, ← halves_sizes h.1, ← halves_flatten, sliceAt_flatten, e, (halves_at p n).1]
theorem MsgIs.tags_spec (h : MsgIs l j c p) {i : Usize} (hn : n < l.fields.length) (e : i.val = 2 * n + 1) :
    c.at i ⦃ r => bytes r.val = tagsOf p n ⦄ :=
  spec_mono (h.2.at_spec (by rw [messageSizes_length]; omega)) fun r hr => by
    rw [hr, ← halves_sizes h.1, ← halves_flatten, sliceAt_flatten, e, (halves_at p n).2]
theorem Parted.entry_size (h : Parted l j p) (hf : l.fields[n]? = some f) :
    (entryOf p n).length = sizeOf' (entryPart f (formH l j f)) ∧ (tagsOf p n).length = sizeOf' (tagPart f (formH l j f)) := by
  obtain ⟨y, e, a⟩ := h.at hf
  simp only [entryOf, tagsOf, e, Option.elim]
  exact ⟨fits_size (Forall₂.entryPart a).1, fits_size (Forall₂.entryPart a).2⟩
/-- Fields whose entry is one row of values. -/
def isValued : MoulinHelped.Field G → Bool | .sum .. | .toCoordinator .. | .list _ | .echo .. | .batched .. => true | _ => false
def valueForm (t : MoulinHelped.Task G) (j : Party G) : MoulinHelped.Field G → Form
  | .sum _ F | .toCoordinator _ F => F | .batched _ x => [x] | f => f.entry t j
theorem entryPart_valued (hv : isValued f) (hj : j ∈ f.senders l.task) : entryPart f (formH l j f) = [(valueForm l.task j f, 0)] := by
  cases f <;> first | (simp [isValued] at hv; done) | simp [entryPart, isTagged, formH, sentForm, hj, valueForm, Field.targets]
theorem shape_valued (hv : isValued f) : entryShape l.task l.n j f = (valueForm l.task j f).map .inl := by
  cases f <;> first | (simp [isValued] at hv; done) | rfl
/-- An entry of values is their packing, and it is the first piece. -/
theorem Parted.entry_values (h : Parted l j p) (hf : l.fields[n]? = some f) (hj : j ∈ f.senders l.task) (hv : isValued f) :
    (∃ v, entryOf p n = MoulinHelped.pack (valueForm l.task j f) v) ∧ (p[n]?.elim [] (·.2)).headD [] = entryOf p n := by
  obtain ⟨y, e, a⟩ := h.at hf
  have b := (Forall₂.entryPart (f := f) a).1
  rw [entryPart_valued hv hj] at b
  simp only [entryOf, e, Option.elim]
  obtain ⟨z, hz, ⟨v, x, rfl, hx⟩⟩ : ∃ z, entryPart f y = [z] ∧ FitsPiece (valueForm l.task j f, 0) z := by
    generalize entryPart f y = q at b
    cases b with | cons b r => cases r; exact ⟨_, rfl, b⟩
  rw [List.length_eq_zero_iff.1 hx, List.append_nil] at hz
  have : y.headD [] = MoulinHelped.pack (valueForm l.task j f) v := by rw [← part_append f y, hz]; rfl
  rw [hz, this]; exact ⟨⟨v, by simp⟩, by simp⟩
theorem formH_none (hj : j ∉ f.senders l.task) : formH l j f = [] := by
  cases f <;> simp only [formH, sentForm, hj, not_false_eq_true, if_true, if_false]
theorem Parted.entry_none (h : Parted l j p) (hf : l.fields[n]? = some f) (hj : j ∉ f.senders l.task) : p[n]? = some (f, []) := by
  obtain ⟨y, e, a⟩ := h.at hf
  rw [formH_none hj] at a; cases a; exact e
end Refine.Helped.Coordinator
