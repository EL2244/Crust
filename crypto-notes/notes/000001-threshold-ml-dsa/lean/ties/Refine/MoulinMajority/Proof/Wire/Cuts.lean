import Refine.MoulinMajority.Proof.Reads
import MoulinMajority.Proof.Packed.SizeForms
open Common MoulinMajority
/-! # The pieces of a reply, field by field -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {x : Cut G} {common private' : Bytes} {f : MoulinMajority.Field G} {n : ℕ} {j : Party G}

/-- Piece n of y, where the pieces have these lengths. -/
def sliceAt (sizes : List ℕ) (n : ℕ) (y : Bytes) : Bytes := (y.drop (sizes.take n).sum).take (sizes.getD n 0)
def commonSizes (l : Link G) : List ℕ := l.fields.map fun f => sizeOf' (f.common l.task)
def privateSizes (l : Link G) : List ℕ := l.fields.map fun f => sizeOf' ((f.sources l.task l.party).map (f.pieceAt l.task ·))
/-- The piece that the private part lists for the field f under party j. -/
def _root_.MoulinMajority.Cut.pieceOf (x : Cut G) (f : MoulinMajority.Field G) (j : Party G) : Bytes := ((x.ps.find? (·.1 = (f, j))).map (·.2)).getD []
/-- y holds the values of the form x.1 and then x.2 bytes. -/
def FitsPiece (x : Form × ℕ) (y : Bytes) : Prop := ∃ v e, y = MoulinMajority.pack x.1 v ++ e ∧ e.length = x.2
theorem FitsPiece.length {x : Form × ℕ} {y : Bytes} (h : FitsPiece x y) : y.length = x.1.size + x.2 := by
  obtain ⟨v, e, rfl, he⟩ := h; rw [List.length_append, Byte.pack_length, he]

theorem FitsPiece.pack {F : Form} {y : Bytes} (h : FitsPiece (F, 0) y) : ∃ v, y = MoulinMajority.pack F v := by
  obtain ⟨v, e, rfl, he⟩ := h; exact ⟨v, by rw [List.length_eq_zero_iff.1 he, List.append_nil]⟩
/-- The keys under which the cut lists the pieces of a field in the common part. -/
def keysOf (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : List (MoulinMajority.Field G × Option (Party G)) :=
  (((f.senders t).map some ++ [none]).zip (f.common t)).map fun y : Option (Party G) × Form × ℕ => (f, y.1)
theorem common_le (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : (f.common t).length ≤ ((f.senders t).map some ++ [none]).length := by
  cases f <;> simp [Field.common, Field.senders]
theorem keysOf_length (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : (keysOf t f).length = (f.common t).length := by
  have := common_le t f; simp only [keysOf, List.length_map, List.length_zip]; omega
theorem cut_eq (l : Link G) (common private' : Bytes) : l.cut common private' =
    (cutBy (l.fields.flatMap (·.common l.task)) common).bind fun c =>
      (cutBy (l.fields.flatMap fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·)) private').map fun p =>
        ⟨(l.fields.flatMap (keysOf l.task)).zip c, (l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)).zip p⟩ := by
  have a : ((l.fields.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map (f, ·)).map (·.2.2)) =
      l.fields.flatMap (·.common l.task) := by
    rw [List.map_flatMap]; refine List.flatMap_congr fun f _ => ?_
    rw [List.map_map]; exact List.map_snd_zip (common_le l.task f)
  have b : ((l.fields.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map (f, ·)).map fun x => (x.1, x.2.1)) =
      l.fields.flatMap (keysOf l.task) := by
    rw [List.map_flatMap]; exact List.flatMap_congr fun f _ => by rw [List.map_map]; rfl
  have c : ((l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)).map fun x => x.1.pieceAt l.task x.2) =
      l.fields.flatMap fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·) := by
    rw [List.map_flatMap]; exact List.flatMap_congr fun f _ => by rw [List.map_map]; rfl
  unfold Link.cut
  dsimp only
  rw [a, b, c]
  cases cutBy (l.fields.flatMap (·.common l.task)) common <;>
    cases cutBy (l.fields.flatMap fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·)) private' <;> rfl
/-- Pieces that fit the forms of distinct fields in a row, field by field. -/
theorem by_field {α : Type} (φ : α → List (Form × ℕ)) : ∀ (fs : List α), fs.Nodup → ∀ p : List Bytes,
    List.Forall₂ FitsPiece (fs.flatMap φ) p → ∃ Q : α → List Bytes, p = fs.flatMap Q ∧ ∀ f ∈ fs, List.Forall₂ FitsPiece (φ f) (Q f)
  | [], _, _, h => ⟨fun _ => [], by cases h; rfl, by simp⟩
  | a :: fs, hn, p, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨Q, e, hQ⟩ := by_field φ fs hn.of_cons _ (List.forall₂_drop_append _ _ _ h.flip).flip
    refine ⟨Function.update Q a (p.take (φ a).length), ?_, fun f hf => ?_⟩
    · rw [List.flatMap_cons, Function.update_self, List.flatMap_congr (g := Q) fun f hf =>
        Function.update_of_ne (fun c : f = a => hn.notMem (c ▸ hf)) .., ← e]
      have := h.length_eq
      exact (List.take_append_drop _ _).symm
    · rcases List.mem_cons.1 hf with rfl | hf
      · rw [Function.update_self]; exact (List.forall₂_take_append _ _ _ h.flip).flip
      · rw [Function.update_of_ne fun c : f = a => hn.notMem (c ▸ hf)]; exact hQ f hf
theorem zip_flatMap {α β γ : Type} {A : α → List β} {B : α → List γ} : ∀ fs : List α, (∀ f ∈ fs, (A f).length = (B f).length) →
    (fs.flatMap A).zip (fs.flatMap B) = fs.flatMap fun f => (A f).zip (B f)
  | [], _ => rfl
  | a :: fs, h => by
    simp only [List.flatMap_cons]
    rw [List.zip_append (h a (by simp)), zip_flatMap fs fun f hf => h f (by simp [hf])]
theorem slice_flatMap {α : Type} {B : α → Bytes} : ∀ (fs : List α) (n : ℕ) {f : α}, fs[n]? = some f →
    sliceAt (fs.map fun f => (B f).length) n (fs.flatMap B) = B f
  | a :: fs, 0, f, h => by cases h; simp [sliceAt]
  | a :: fs, n + 1, f, h => by
    have := slice_flatMap (B := B) fs n (f := f) h
    simpa [sliceAt, List.drop_append] using this
theorem findSome_only {α β : Type} {g : α → Option β} {a : α} : ∀ {l : List α}, a ∈ l → (∀ b ∈ l, b ≠ a → g b = none) → l.findSome? g = g a
  | b :: l, ha, h => by
    rw [List.findSome?_cons]
    by_cases c : b = a
    · subst c
      cases e : g b
      · exact List.findSome?_eq_none_iff.2 fun x hx => by by_cases c : x = b; exacts [c ▸ e, h x (by simp [hx]) c]
      · rfl
    · rw [h b (by simp) c]; exact findSome_only ((List.mem_cons.1 ha).resolve_left (Ne.symm c)) fun x hx => h x (by simp [hx])
theorem only_one {α : Type} {p : α → Bool} {l : List α} (h : (l.filter p).length ≤ 1) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (pa : p a) (pb : p b) :
    a = b := by
  have ma : a ∈ l.filter p := List.mem_filter.2 ⟨ha, pa⟩
  have mb : b ∈ l.filter p := List.mem_filter.2 ⟨hb, pb⟩
  rcases e : l.filter p with _ | ⟨c, _ | _⟩ <;> simp_all
theorem findSome_flatMap {α β γ : Type} (A : α → List β) (g : β → Option γ) : ∀ l : List α,
    (l.flatMap A).findSome? g = l.findSome? fun a => (A a).findSome? g
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.findSome?_append, List.findSome?_cons, findSome_flatMap A g l]; cases (A a).findSome? g <;> rfl
theorem find_zip {α β : Type} [DecidableEq α] {k : α → β} {p : β × Bytes → Bool} {j : α} : ∀ {s : List α} {Q : List Bytes}, s.Nodup → s.length = Q.length → j ∈ s →
    (∀ i ∈ s, ∀ y, p (k i, y) = decide (i = j)) → ((s.map k).zip Q).find? p = some (k j, Q.getD (s.idxOf j) [])
  | a :: s, y :: Q, hn, hl, hj, hp => by
    rw [List.map_cons, List.zip_cons_cons, List.find?_cons, hp a (by simp)]
    by_cases c : a = j
    · simp [c]
    · simp only [c, decide_false]
      rw [find_zip hn.of_cons (by simpa using hl) ((List.mem_cons.1 hj).resolve_left (Ne.symm c)) fun i hi => hp i (by simp [hi])]
      simp [List.idxOf_cons_ne _ c]
theorem map_getD_idxOf {α : Type} [DecidableEq α] {s : List α} {Q : List Bytes} (hn : s.Nodup) (hl : s.length = Q.length) :
    (s.map fun j => Q.getD (s.idxOf j) []) = Q :=
  List.ext_getElem (by simpa using hl) fun i h1 h2 => by
    rw [List.getElem_map, hn.idxOf_getElem, List.getD_eq_getElem _ _ h2]
theorem keysOf_listed (t : MoulinMajority.Task G) {f : MoulinMajority.Field G} (hl : isListed f) : keysOf t f = (f.senders t).map fun j => (f, some j) := by
  have e : (f.common t).length = ((f.senders t).map some).length := by cases f <;> simp_all [isListed, Field.common, Field.senders]
  rw [keysOf, ← List.append_nil (f.common t), List.zip_append e.symm, List.zip_nil_right, List.append_nil,
    show (fun y : Option (Party G) × Form × ℕ => (f, y.1)) = (f, ·) ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip e.ge, List.map_map]
  rfl
theorem mem_keysOf {t : MoulinMajority.Task G} {f : MoulinMajority.Field G} {y} (h : y ∈ keysOf t f) : y.1 = f := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl
theorem keysOf_some {t : MoulinMajority.Task G} {f : MoulinMajority.Field G} {y j} (h : y ∈ keysOf t f) (e : y.2 = some j) (hs : ¬ y.1 matches .sum ..) :
    isListed f ∧ j ∈ f.senders t := by
  have a := mem_keysOf h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
  have b : j ∈ f.senders t := by have := (List.of_mem_zip hz).1; simp_all
  refine ⟨?_, b⟩
  cases f <;> simp_all [isListed, Field.common, Field.senders]
/-- The cut, field by field. -/
theorem split_cut (ok : RoundOk l) (hc : l.cut common private' = some x) : ∃ C P : MoulinMajority.Field G → List Bytes,
    x.cs = l.fields.flatMap (fun f => (keysOf l.task f).zip (C f)) ∧
    x.ps = l.fields.flatMap (fun f => ((f.sources l.task l.party).map (f, ·)).zip (P f)) ∧
    common = l.fields.flatMap (fun f => (C f).flatten) ∧ private' = l.fields.flatMap (fun f => (P f).flatten) ∧
    ∀ f ∈ l.fields, List.Forall₂ FitsPiece (f.common l.task) (C f) ∧
      List.Forall₂ FitsPiece ((f.sources l.task l.party).map (f.pieceAt l.task ·)) (P f) := by
  rw [cut_eq, Option.bind_eq_some_iff] at hc
  obtain ⟨c, e1, hc⟩ := hc
  obtain ⟨p, e2, rfl⟩ := Option.map_eq_some_iff.1 hc
  have fit {L d p} (e : cutBy L d = some p) : p.flatten = d ∧ List.Forall₂ FitsPiece L p :=
    ⟨(Byte.cut_sound _ _ _ e).1, (Byte.cut_sound _ _ _ e).2.imp fun x y h => ⟨_, _, h.2, by rw [List.length_drop, h.1]; omega⟩⟩
  obtain ⟨rfl, f1⟩ := fit e1
  obtain ⟨rfl, f2⟩ := fit e2
  obtain ⟨C, rfl, hC⟩ := by_field _ _ ok.nodup _ f1
  obtain ⟨P, rfl, hP⟩ := by_field _ _ ok.nodup _ f2
  refine ⟨C, P, zip_flatMap _ fun f hf => (keysOf_length _ f).trans (hC f hf).length_eq,
    zip_flatMap _ fun f hf => by simpa using (hP f hf).length_eq, ?_, ?_, fun f hf => ⟨hC f hf, hP f hf⟩⟩ <;>
  simp [List.flatMap_def, List.flatten_flatten, Function.comp_def]
theorem sources_nodup (ok : RoundOk l) (hf : f ∈ l.fields) (i : Party G) : (f.sources l.task i).Nodup := by
  unfold Field.sources; split
  · simp
  · exact (ok.senders f hf).1.filter _
theorem size_flatten {L : List (Form × ℕ)} {p : List Bytes} (h : List.Forall₂ FitsPiece L p) : p.flatten.length = sizeOf' L := cut_sizes h

/-- A reply is cut just when both parts fit their forms. -/
theorem cut_isSome (l : Link G) (common private' : Bytes) : (l.cut common private').isSome ↔
    (cutBy (l.fields.flatMap (·.common l.task)) common).isSome ∧
    (cutBy (l.fields.flatMap fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·)) private').isSome := by
  rw [cut_eq]; cases cutBy (l.fields.flatMap (·.common l.task)) common <;> simp
/-- Some private part fits. -/
theorem exists_private (l : Link G) : ∃ p, (cutBy (l.fields.flatMap fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·)) p).isSome := by
  generalize (l.fields.flatMap fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·)) = L
  refine ⟨_, (cut_isSome_iff L _).2 ⟨L.map fun x => MoulinMajority.pack x.1 0 ++ .replicate x.2 0, rfl, ?_⟩⟩
  rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun x _ => ⟨_, _, rfl, by simp⟩

section
variable (ok : RoundOk l) {C P : MoulinMajority.Field G → List Bytes}
include ok
theorem piece_of (e : x.ps = l.fields.flatMap fun f => ((f.sources l.task l.party).map (f, ·)).zip (P f))
    (hP : ∀ f ∈ l.fields, (f.sources l.task l.party).length = (P f).length) (hf : f ∈ l.fields) (hj : j ∈ f.sources l.task l.party)
    {p : (MoulinMajority.Field G × Party G) × Bytes → Bool} (h1 : ∀ f' ∈ l.fields, f' ≠ f → ∀ i ∈ f'.sources l.task l.party, ∀ y, p ((f', i), y) = false)
    (h2 : ∀ i y, p ((f, i), y) = decide (i = j)) : x.ps.find? p = some ((f, j), (P f).getD ((f.sources l.task l.party).idxOf j) []) := by
  rw [e, List.find?_flatMap, findSome_only hf fun f' hf' c => List.find?_eq_none.2 fun y hy => ?_,
    find_zip (sources_nodup ok hf _) (hP f hf) hj fun i _ => h2 i]
  obtain ⟨i, hi, ei⟩ := List.mem_map.1 (List.of_mem_zip hy).1
  rw [show y = ((f', i), y.2) from Prod.ext ei.symm rfl, h1 f' hf' c i hi]; simp
theorem listed_of (e : x.cs = l.fields.flatMap fun f => (keysOf l.task f).zip (C f)) (hC : ∀ f ∈ l.fields, (f.common l.task).length = (C f).length)
    (hf : f ∈ l.fields) (hl : isListed f) (hj : j ∈ f.senders l.task) : x.listed j = some (f, (C f).getD ((f.senders l.task).idxOf j) []) := by
  have n : (f.senders l.task).length = (C f).length := by rw [← hC f hf, ← keysOf_length, keysOf_listed _ hl, List.length_map]
  rw [Cut.listed, e, List.find?_flatMap, findSome_only hf fun f' hf' c => List.find?_eq_none.2 fun y hy h => ?_, keysOf_listed _ hl,
    find_zip (ok.senders f hf).1 n hj fun i _ y => by cases f <;> simp_all [isListed]]
  · rfl
  · have h := of_decide_eq_true h
    exact c (only_one (ok.once isListed (by simp)) hf' hf (keysOf_some (List.of_mem_zip hy).1 h.1 h.2).1 hl)
omit ok in
theorem find_of {β : Type} (e : x.cs = l.fields.flatMap fun f => (keysOf l.task f).zip (C f)) (hf : f ∈ l.fields) {p : MoulinMajority.Field G → Option β} {b y k}
    (hp : p f = some b) (h1 : ∀ f' ∈ l.fields, (p f').isSome → f' = f) (hk : keysOf l.task f = [k]) (hy : C f = [y]) : x.find p = some (b, y) := by
  have k1 : k.1 = f := mem_keysOf (hk ▸ List.mem_singleton_self _)
  rw [Cut.find, e, findSome_flatMap, findSome_only hf fun f' hf' c => List.findSome?_eq_none_iff.2 fun z hz => ?_, hk, hy]
  · simp [k1, hp]
  · rw [mem_keysOf (List.of_mem_zip hz).1, Option.not_isSome_iff_eq_none.1 fun h => c (h1 f' hf' h)]; rfl
end
variable (ok : RoundOk l) (hc : l.cut common private' = some x)
include ok hc
/-- A field with one piece in the common part. -/
theorem single_slice {β : Type} (hf : l.fields[n]? = some f) {p : MoulinMajority.Field G → Option β} {b F} (hp : p f = some b)
    (h1 : ∀ f' ∈ l.fields, (p f').isSome → f' = f) (hF : f.common l.task = [F]) :
    x.find p = some (b, sliceAt (commonSizes l) n common) ∧ FitsPiece F (sliceAt (commonSizes l) n common) := by
  obtain ⟨C, P, e1, -, rfl, -, h⟩ := split_cut ok hc
  have m := List.mem_of_getElem? hf
  obtain ⟨y, hy, fy⟩ : ∃ y, C f = [y] ∧ FitsPiece F y := by
    have := (h f m).1; rw [hF] at this; cases e : C f <;> rw [e] at this <;> cases this; rename_i a b; cases b; exact ⟨_, rfl, a⟩
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.1 ((keysOf_length l.task f).trans (by rw [hF]; rfl))
  rw [commonSizes, ← List.map_congr_left fun f hf => size_flatten (h f hf).1, slice_flatMap _ _ hf, hy]
  exact ⟨by simpa using find_of e1 m hp h1 hk hy, by simpa using fy⟩
theorem pieceOf_eq : ∃ P : MoulinMajority.Field G → List Bytes, x.ps = l.fields.flatMap (fun f => ((f.sources l.task l.party).map (f, ·)).zip (P f)) ∧
    private' = l.fields.flatMap (fun f => (P f).flatten) ∧
    (∀ f ∈ l.fields, List.Forall₂ FitsPiece ((f.sources l.task l.party).map (f.pieceAt l.task ·)) (P f)) ∧
    ∀ f ∈ l.fields, P f = (f.sources l.task l.party).map (x.pieceOf f) := by
  obtain ⟨C, P, -, e2, -, e, h⟩ := split_cut ok hc
  have n (f) (hf : f ∈ l.fields) : (f.sources l.task l.party).length = (P f).length := by simpa using (h f hf).2.length_eq
  refine ⟨P, e2, e, fun f hf => (h f hf).2, fun f hf => ?_⟩
  rw [← map_getD_idxOf (sources_nodup ok hf _) (n f hf)]
  refine List.map_congr_left fun j hj => ?_
  rw [Cut.pieceOf, piece_of ok e2 n hf hj (fun f' _ c i _ y => by simp [c]) fun i y => by simp]; rfl
theorem find_piece (hf : f ∈ l.fields) (hj : j ∈ f.sources l.task l.party) {p : (MoulinMajority.Field G × Party G) × Bytes → Bool}
    (h1 : ∀ f' ∈ l.fields, f' ≠ f → ∀ i ∈ f'.sources l.task l.party, ∀ y, p ((f', i), y) = false) (h2 : ∀ i y, p ((f, i), y) = decide (i = j)) :
    x.ps.find? p = some ((f, j), x.pieceOf f j) := by
  obtain ⟨P, e, -, h, -⟩ := pieceOf_eq ok hc
  have n (f) (hf : f ∈ l.fields) : (f.sources l.task l.party).length = (P f).length := by simpa using (h f hf).length_eq
  rw [Cut.pieceOf, piece_of ok e n hf hj h1 h2, piece_of ok e n hf hj (fun f' _ c i _ y => by simp [c]) fun i y => by simp]; rfl
theorem bytes_eq : ∃ C : MoulinMajority.Field G → List Bytes, common = l.fields.flatMap (fun f => (C f).flatten) ∧
    (∀ f ∈ l.fields, List.Forall₂ FitsPiece (f.common l.task) (C f)) ∧ ∀ f ∈ l.fields, isListed f →
      C f = (f.senders l.task).map x.bytes ∧ ∀ j ∈ f.senders l.task, x.listed j = some (f, x.bytes j) := by
  obtain ⟨C, P, e1, -, e, -, h⟩ := split_cut ok hc
  have n (f) (hf : f ∈ l.fields) := (h f hf).1.length_eq
  refine ⟨C, e, fun f hf => (h f hf).1, fun f hf hl => ⟨?_, fun j hj => by rw [Cut.bytes, listed_of ok e1 n hf hl hj]; rfl⟩⟩
  rw [← map_getD_idxOf (Q := C f) (ok.senders f hf).1 (by rw [← n f hf, ← keysOf_length, keysOf_listed _ hl, List.length_map])]
  exact List.map_congr_left fun j hj => by rw [Cut.bytes, listed_of ok e1 n hf hl hj]; rfl
theorem bytes_fit (hf : f ∈ l.fields) (hl : isListed f) (hj : j ∈ f.senders l.task) :
    FitsPiece (if f = .nonces then ([], 64) else (f.entry l.task j, 0)) (x.bytes j) := by
  obtain ⟨C, -, h, e⟩ := bytes_eq ok hc
  have := h f hf
  rw [(e f hf hl).1, show f.common l.task = (f.senders l.task).map fun j => if f = .nonces then ([], 64) else (f.entry l.task j, 0) by
    cases f <;> simp_all [isListed, Field.common, Field.senders], List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at this
  exact this j hj
theorem cut_ps : x.ps = l.fields.flatMap fun f => (f.sources l.task l.party).map fun j => ((f, j), x.pieceOf f j) := by
  obtain ⟨P, e, -, -, h⟩ := pieceOf_eq ok hc
  refine e.trans (List.flatMap_congr fun f hf => ?_)
  rw [h f hf, List.zip_map']
theorem piece_fits (hf : f ∈ l.fields) (hj : j ∈ f.sources l.task l.party) : FitsPiece (f.pieceAt l.task j) (x.pieceOf f j) := by
  obtain ⟨P, -, -, h, e⟩ := pieceOf_eq ok hc
  have := h f hf
  rw [e f hf, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at this
  exact this j hj
/-- The private bytes of field n are the pieces of its sources in a row. -/
theorem private_slice (hf : l.fields[n]? = some f) :
    sliceAt (privateSizes l) n private' = (f.sources l.task l.party).flatMap (x.pieceOf f) := by
  obtain ⟨P, -, e, h, e'⟩ := pieceOf_eq ok hc
  rw [privateSizes, ← List.map_congr_left fun f hf => size_flatten (h f hf), e, slice_flatMap _ _ hf, e' f (List.mem_of_getElem? hf),
    List.flatMap_def]
/-- The common bytes of a listed field are the entries of its senders in a row. -/
theorem listed_slice (hf : l.fields[n]? = some f) (hl : isListed f) :
    sliceAt (commonSizes l) n common = (f.senders l.task).flatMap x.bytes := by
  obtain ⟨C, e, h, e'⟩ := bytes_eq ok hc
  rw [commonSizes, ← List.map_congr_left fun f hf => size_flatten (h f hf), e, slice_flatMap _ _ hf,
    (e' f (List.mem_of_getElem? hf) hl).1, List.flatMap_def]
theorem listed_eq (hf : f ∈ l.fields) (hl : isListed f) (hj : j ∈ f.senders l.task) : x.listed j = some (f, x.bytes j) :=
  let ⟨_, _, _, e⟩ := bytes_eq ok hc; (e f hf hl).2 j hj
theorem listed_mem' {y : MoulinMajority.Field G × Bytes} (h : x.listed j = some y) : y.1 ∈ l.fields ∧ isListed y.1 ∧ j ∈ y.1.senders l.task := by
  obtain ⟨C, P, e1, -⟩ := split_cut ok hc
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  have p := List.find?_some hz
  replace p := of_decide_eq_true p
  obtain ⟨f, hf, m⟩ := List.mem_flatMap.1 (e1 ▸ List.mem_of_find?_eq_some hz)
  have k := (List.of_mem_zip m).1
  exact (mem_keysOf k).symm ▸ ⟨hf, keysOf_some k p.1 p.2⟩
theorem listed_none (h : ∀ f ∈ l.fields, isListed f → j ∉ f.senders l.task) : x.listed j = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => let m := listed_mem' ok hc e; h _ m.1 m.2.1 m.2.2
theorem listed_mem {y : MoulinMajority.Field G × Bytes} (h : x.listed j = some y) : y.1 ∈ l.fields ∧ isListed y.1 ∧ j ∈ y.1.senders l.task := listed_mem' ok hc h
theorem bytes_size (hf : f ∈ l.fields) (hl : isListed f) (hj : j ∈ f.senders l.task) :
    (x.bytes j).length = shapeSize (entryShape l.task l.n j f) := by
  rw [(bytes_fit ok hc hf hl hj).length]
  cases f <;> simp_all [isListed, shapeSize, entryShape, Form.size, Function.comp_def]
theorem bytes_pack (hf : f ∈ l.fields) (hl : isListed f) (hn : f ≠ .nonces) (hj : j ∈ f.senders l.task) :
    ∃ v, x.bytes j = MoulinMajority.pack (f.entry l.task j) v := (if_neg hn ▸ bytes_fit ok hc hf hl hj).pack
theorem word_slice {m : ℕ} (hf : l.fields[n]? = some (.word m)) : sliceAt (commonSizes l) n common = x.word ∧ x.word.length = m := by
  obtain ⟨a, b⟩ := single_slice ok hc hf (p := fun | .word n => some n | _ => none) rfl (fun f' h' p => only_one
    (ok.once _ (List.getElem_mem (n := 2) (by simp))) h' (List.mem_of_getElem? hf) (by cases f' <;> first | rfl | cases p) rfl) rfl
  rw [Cut.word]; erw [a]; exact ⟨rfl, by simpa [Form.size] using b.length⟩
/-- The values that the steps read, for any link l' on the same task. -/
theorem list_eq {l' : Link G} (ht : l'.task = l.task) (s a c) (hf : f ∈ l.fields) (hl : isListed f) (hj : j ∈ f.senders l.task) :
    (l'.common x s a c).list j = MoulinMajority.unpack (f.entry l.task j) (x.bytes j) := by
  simp only [Link.common, listed_eq ok hc hf hl hj, ht, Option.elim]
theorem list_zero {l' : Link G} (s a c) (h : ∀ f ∈ l.fields, isListed f → j ∉ f.senders l.task) : (l'.common x s a c).list j = 0 := by
  simp only [Link.common, listed_none ok hc h, Option.elim]
theorem sum_eq (l' : Link G) (s a c) {by' F} (hf : l.fields[n]? = some (.sum by' F)) :
    (l'.common x s a c).sum = MoulinMajority.unpack F (sliceAt (commonSizes l) n common) ∧ ∃ v, sliceAt (commonSizes l) n common = MoulinMajority.pack F v := by
  obtain ⟨a, b⟩ := single_slice ok hc hf (p := fun | .sum _ f => some f | _ => none) rfl (fun f' h' p => only_one
    (ok.once _ (List.getElem_mem (n := 1) (by simp))) h' (List.mem_of_getElem? hf) (by cases f' <;> first | rfl | cases p) rfl) rfl
  exact ⟨by simp only [Link.common]; erw [a]; rfl, b.pack⟩
theorem image_eq (l' : Link G) (s a c) {m} (hf : l.fields[n]? = some (.image m)) :
    (l'.common x s a c).word = MoulinMajority.unpack [(true, m)] (sliceAt (commonSizes l) n common) ∧
      ∃ v, sliceAt (commonSizes l) n common = MoulinMajority.pack [(true, m)] v := by
  obtain ⟨a, b⟩ := single_slice ok hc hf (p := fun | .image n => some (true, n) | .clear n => some (false, n) | _ => none) rfl
    (fun f' h' p => only_one (ok.once _ (List.getElem_mem (n := 3) (by simp))) h' (List.mem_of_getElem? hf) (by cases f' <;> first | rfl | cases p) rfl) rfl
  exact ⟨by simp only [Link.common]; erw [a]; rfl, b.pack⟩
theorem clear_eq (l' : Link G) (s a c) {m} (hf : l.fields[n]? = some (.clear m)) :
    (l'.common x s a c).word = MoulinMajority.unpack [(false, m)] (sliceAt (commonSizes l) n common) ∧
      ∃ v, sliceAt (commonSizes l) n common = MoulinMajority.pack [(false, m)] v := by
  obtain ⟨a, b⟩ := single_slice ok hc hf (p := fun | .image n => some (true, n) | .clear n => some (false, n) | _ => none) rfl
    (fun f' h' p => only_one (ok.once _ (List.getElem_mem (n := 3) (by simp))) h' (List.mem_of_getElem? hf) (by cases f' <;> first | rfl | cases p) rfl) rfl
  exact ⟨by simp only [Link.common]; erw [a]; rfl, b.pack⟩
/-- The points that a deal or a spread hands on, for any link l' on the same task at the same party. -/
theorem handed_deal {l' : Link G} (ht : l'.task = l.task) (hs : l'.party = l.party) (hk : l.task.slots = 0) {b} (hf : .deal b ∈ l.fields)
    (hj : j ∈ (Field.deal b).sources l.task l.party) : l'.received x b j = MoulinMajority.unpack (dealForm l.task b) (x.pieceOf (.deal b) j) := by
  have ne : j ≠ l.party := fun c => (ok.targets _ hf j).2.2 (by have := (List.mem_filter.1 hj).2; simpa [c] using this)
  rw [Link.received, ht, hs, if_neg (not_not.2 hk), if_neg ne, find_piece ok hc hf hj (fun f' h' c i _ y => ?_) fun i y => by simp]
  · rfl
  · refine decide_eq_false fun h => c ?_
    cases b
    · refine only_one (ok.once _ (List.getElem_mem (n := 5) (by simp))) h' hf ?_ rfl
      rcases h.2 with h | h
      · cases f' <;> first | rfl | cases h
      · cases h; rfl
    · refine only_one (ok.once _ (List.getElem_mem (n := 6) (by simp))) h' hf ?_ rfl
      rcases h.2 with h | h
      · cases f' <;> first | rfl | cases h
      · cases h; rfl
theorem handed_spread {l' : Link G} (ht : l'.task = l.task) (hs : l'.party = l.party) {w y b} (hf : .batched w y ∈ l.fields)
    (hj : j ∈ (Field.batched w y).sources l.task l.party) :
    l'.received x b j = MoulinMajority.unpack [(y.1, l.task.groups y.2)] (x.pieceOf (.batched w y) j) := by
  have ne : j ≠ l.party := fun c => (ok.targets _ hf j).2.2 (by have := (List.mem_filter.1 hj).2; simpa [c] using this)
  obtain ⟨v, e, he, -⟩ := piece_fits ok hc hf hj
  rw [Link.received, ht, hs, if_neg (not_not.2 (ok.spread _ _ hf).2), if_neg ne,
    find_piece ok hc hf hj (fun f' h' c i _ y => ?_) fun i y => by simp]
  · rfl
  · refine decide_eq_false fun h => c ?_
    cases b
    · refine only_one (ok.once _ (List.getElem_mem (n := 5) (by simp))) h' hf ?_ rfl
      rcases h.2 with h | h
      · cases f' <;> first | rfl | cases h
      · cases h; rfl
    · refine only_one (ok.once _ (List.getElem_mem (n := 6) (by simp))) h' hf ?_ rfl
      rcases h.2 with h | h
      · cases f' <;> first | rfl | cases h
      · cases h; rfl
theorem handed_packed {l' : Link G} (ht : l'.task = l.task) (hs : l'.party = l.party) (hk : l.task.slots ≠ 0) {m} (hf : .packed m ∈ l.fields) (b j) :
    l'.received x b j = placed l.task l.party m (x.pieceOf (.packed m) l.party) b := by
  rw [Link.received, ht, hs, if_pos hk, cut_ps ok hc, findSome_flatMap, findSome_only hf fun f' h' c => ?_]
  · rfl
  · refine List.findSome?_eq_none_iff.2 fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    cases f' <;> first | rfl | exact absurd (only_one (ok.once _ (List.getElem_mem (n := 4) (by simp))) h' hf rfl rfl) c
omit ok hc in
theorem handed_own {l' : Link G} (hk : l'.task.slots = 0) (b) : l'.received x b l'.party = l'.last.entry l'.party := by
  rw [Link.received, if_neg (not_not.2 hk), if_pos rfl]
omit hc in
/-- Each ciphertext that the first reply hands on has its length. -/
theorem first_sized (K : Kem) (hK : ∀ y, K.ct y ↔ y.length = 1568) (h0 : l.n = 0) (hz : l.attempts = 0) :
    ∀ x, l.cut common private' = some x → ∀ p ∈ x.ps, K.ct p.2 := by
  intro x hc p hp
  rw [cut_ps ok hc] at hp
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  rw [hK, (piece_fits ok hc hf hj).length]
  rw [Link.fields, if_pos hz, h0] at hf
  rcases e : l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp only [e, Task.rounds] at hf hj <;>
    simp only [List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl | rfl <;> first | rfl | simp [Field.sources, Field.targets] at hj
end Refine.Moulin
