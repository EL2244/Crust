import SeedEngine.Specified.Proof.HopsBookTools
/-! What a run has fixed so far, and the three steps that fix more: the pages of a point, its keys, and the pages under a key. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Book
open Finset Function Classical Common
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {P K No Page : Type} {r : P → Reach No}

variable (r K Page) in
/-- The points whose keys were asked, those whose pages alone were read, the keys under which all pages are fixed, and the values. -/
structure St where
  asked : Finset P
  hid : Finset P
  seen : Finset K
  e : (i : P) → Fin (r i).keys → K
  w : (i : P) → (r i).Pages Page
  b : K × No → Page

variable (r) in
/-- A page of a point. -/
abbrev Slot := Σ i : P, Σ k : Fin (r i).keys, Fin ((r i).count k)

/-- Its place under the keys d. -/
def loc (d : (i : P) → Fin (r i).keys → K) (x : Slot r) : K × No := (d x.1 x.2.1, (r x.1).number x.2.1 x.2.2)

namespace St
variable (s : St K Page r)

def keys (d : (i : P) → Fin (r i).keys → K) : (i : P) → Fin (r i).keys → K := fun i => if i ∈ s.asked then s.e i else d i
def tails (t : (i : P) → (r i).Pages Page) : (i : P) → (r i).Pages Page := fun i => if i ∈ s.asked ∨ i ∈ s.hid then s.w i else t i
def book (g : K × No → Page) : K × No → Page := mix s.seen s.b g
/-- All pages, where those of points with hidden keys stand under these keys. -/
def pages (d : (i : P) → Fin (r i).keys → K) (g : K × No → Page) : K × No → Page :=
  s.book (place (loc d) (·.1 ∈ s.hid) (fun x => s.w x.1 x.2.1 x.2.2) g)

/-- Hidden keys differ from each other and from the keys under which pages are fixed. -/
def Good (d : (i : P) → Fin (r i).keys → K) : Prop :=
  (∀ i ∈ s.hid, ∀ i' ∈ s.hid, ∀ k k', d i k = d i' k' → (⟨i, k⟩ : Σ i, Fin (r i).keys) = ⟨i', k'⟩) ∧ ∀ i ∈ s.hid, ∀ k, d i k ∉ s.seen

/-- The pages of points whose keys were asked stand under these keys. -/
def Ok : Prop := ∀ i ∈ s.asked, i ∉ s.hid ∧ (∀ k, s.e i k ∈ s.seen) ∧ ∀ k p, s.b (s.e i k, (r i).number k p) = s.w i k p

def size : ℕ := ∑ i ∈ s.hid, (r i).keys + #s.seen

def touch (i : P) (v : (r i).Pages Page) : St K Page r := { s with hid := insert i s.hid, w := update s.w i v }
def ask (i : P) (κ : Fin (r i).keys → K) (g : K × No → Page) : St K Page r :=
  ⟨insert i s.asked, s.hid.erase i, s.seen ∪ univ.image κ, update s.e i κ, s.w, bookLay (r i) κ (s.w i) (s.book g)⟩
def see (κ : K) (g : K × No → Page) : St K Page r := { s with seen := insert κ s.seen, b := s.book g }

variable {s} {d : (i : P) → Fin (r i).keys → K}

theorem Good.inj (h : s.Good d) (x x' : Slot r) (a : x.1 ∈ s.hid) (a' : x'.1 ∈ s.hid) (e : loc d x = loc d x') : x = x' := by
  obtain ⟨i, k, p⟩ := x
  obtain ⟨i', k', p'⟩ := x'
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  cases h.1 i a i' a' k k' e₁
  obtain rfl := ((r i).number k).injective e₂
  rfl

theorem Good.one (h : s.Good d) {i : P} (a : i ∈ s.hid) : Injective (d i) := fun k k' e => by
  cases h.1 i a i a k k' e
  rfl

theorem pages_hid (h : s.Good d) {i : P} (a : i ∈ s.hid) (g) (k p) : s.pages d g (d i k, (r i).number k p) = s.w i k p :=
  (mix_not (h.2 i a k)).trans (place_at h.inj (x := ⟨i, k, p⟩) a)

theorem pages_seen {y : K × No} (a : y.1 ∈ s.seen) (g) : s.pages d g y = s.b y := mix_mem a
theorem book_seen {y : K × No} (a : y.1 ∈ s.seen) (g) : s.book g y = s.b y := mix_mem a

theorem pages_off {y : K × No} (a : ∀ x : Slot r, x.1 ∈ s.hid → loc d x ≠ y) (g) : s.pages d g y = s.book g y := by
  unfold pages book mix
  rw [place_off a]

/-! ## The pages of a new point -/

theorem keys_asked {i : P} (a : i ∈ s.asked) : s.keys d i = s.e i := if_pos a
theorem keys_free {i : P} (a : i ∉ s.asked) : s.keys d i = d i := if_neg a

theorem ok_touch (h : s.Ok) {i : P} (a : i ∉ s.asked) (v) : (s.touch i v).Ok := fun j hj => by
  have n : j ≠ i := fun c => a (c ▸ hj)
  refine ⟨fun c => ?_, (h j hj).2.1, fun k p => ?_⟩
  · rcases mem_insert.1 c with c | c
    exacts [n c, (h j hj).1 c]
  · show _ = update s.w i v j k p
    rw [update_of_ne n]
    exact (h j hj).2.2 k p

theorem size_touch {i : P} (a : i ∉ s.hid) (v) : (s.touch i v).size = s.size + (r i).keys := by
  simp only [size, touch, sum_insert a]
  omega

theorem tails_touch {i : P} (a : i ∉ s.asked) (a' : i ∉ s.hid) (v t) : s.tails (update t i v) = (s.touch i v).tails t := by
  funext j
  by_cases c : j = i
  · subst c; simp [tails, touch, a, a']
  · simp [tails, touch, c]

/-- The keys that a new point must avoid. -/
def taken (s : St K Page r) (d : (i : P) → Fin (r i).keys → K) : Finset K := s.seen ∪ s.hid.biUnion fun j => univ.image (d j)

theorem card_taken : #(s.taken d) ≤ s.size := by
  refine (card_union_le _ _).trans ?_
  rw [add_comm, size]
  exact Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le.trans (by simp))) _

theorem good_touch (h : s.Good d) {i : P} (new : Injective (d i) ∧ ∀ k, d i k ∉ s.taken d) (v) : (s.touch i v).Good d := by
  have old (j) (hj : j ∈ s.hid) (k k') : d i k ≠ d j k' := fun c =>
    new.2 k (mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_image.2 ⟨k', mem_univ _, c.symm⟩⟩))
  refine ⟨fun j hj j' hj' k k' e => ?_, fun j hj k => ?_⟩
  · rcases mem_insert.1 hj with rfl | c <;> rcases mem_insert.1 hj' with rfl | c'
    exacts [by rw [new.1 e], absurd e (old _ c' _ _), absurd e.symm (old _ c _ _), h.1 _ c _ c' _ _ e]
  · rcases mem_insert.1 hj with rfl | c
    exacts [fun a => new.2 k (mem_union_left _ a), h.2 j c k]

theorem pages_touch (h : s.Good d) {i : P} (a : i ∉ s.hid) (new : Injective (d i) ∧ ∀ k, d i k ∉ s.taken d) (v g) :
    s.pages d (bookLay (r i) (d i) v g) = (s.touch i v).pages d g := by
  have h' := good_touch h new v
  funext y
  by_cases c : y.1 ∈ s.seen
  · exact (pages_seen c _).trans (pages_seen (s := s.touch i v) c _).symm
  by_cases ex : ∃ x : Slot r, x.1 ∈ (s.touch i v).hid ∧ loc d x = y
  · obtain ⟨⟨j, k, p⟩, hj, rfl⟩ := ex
    refine Eq.trans ?_ (pages_hid h' hj g k p).symm
    by_cases e : j = i
    · subst e
      rw [pages_off fun x hx c => a (by
        have : x.1 = j := congrArg Sigma.fst (h'.inj x ⟨j, k, p⟩ (mem_insert_of_mem hx) hj c)
        exact this ▸ hx)]
      exact (mix_not c).trans ((lay_at new.1 k p).trans (by simp [touch]))
    · exact (pages_hid h ((mem_insert.1 hj).resolve_left e) _ k p).trans (by simp [touch, e])
  · rw [pages_off fun x hx c => ex ⟨x, mem_insert_of_mem hx, c⟩, pages_off fun x hx c => ex ⟨x, hx, c⟩]
    exact (mix_not c).trans ((lay_off fun k p e => ex ⟨⟨i, k, p⟩, mem_insert_self .., e.symm⟩).trans (mix_not c).symm)

/-! ## The pages under a new key -/

theorem ok_see (h : s.Ok) (κ g) : (s.see κ g).Ok := fun j hj =>
  ⟨(h j hj).1, fun k => mem_insert_of_mem ((h j hj).2.1 k), fun k p => (book_seen ((h j hj).2.1 k) g).trans ((h j hj).2.2 k p)⟩

theorem size_see (κ g) : (s.see κ g).size ≤ s.size + 1 := by
  have := card_insert_le κ s.seen
  simp only [size, see]
  omega

theorem book_see (κ g g') : s.book (mix {κ} g g') = (s.see κ g).book g' := by
  funext y
  by_cases c : y.1 ∈ s.seen <;> by_cases c' : y.1 = κ <;> simp [book, see, mix, c, c']

theorem good_see (h : s.Good d) {κ : K} (new : ∀ i ∈ s.hid, ∀ k, d i k ≠ κ) (g) : (s.see κ g).Good d :=
  ⟨h.1, fun i a k c => (mem_insert.1 c).elim (new i a k) (h.2 i a k)⟩

theorem pages_see {κ : K} (new : ∀ i ∈ s.hid, ∀ k, d i k ≠ κ) (g g') : s.pages d (mix {κ} g g') = (s.see κ g).pages d g' := by
  funext y
  by_cases c' : y.1 = κ
  · have off (x : Slot r) (hx : x.1 ∈ s.hid) : loc d x ≠ y := fun e => new _ hx _ ((congrArg Prod.fst e).trans c')
    rw [pages_off off, pages_off (s := s.see κ g) off, book_see]
  by_cases c : y.1 ∈ s.seen
  · rw [pages_seen c, pages_seen (s := s.see κ g) (mem_insert_of_mem c)]
    exact (book_seen c g).symm
  · exact (mix_not c).trans ((place_congr (mix_not (by simpa using c'))).trans
      (mix_not (E := insert κ s.seen) (by simp [c, c'])).symm)

/-! ## The keys of a point -/
variable {i : P} {κ : Fin (r i).keys → K}

theorem keys_ask (a : i ∉ s.asked) (g) : s.keys (update d i κ) = (s.ask i κ g).keys d := by
  funext j
  by_cases c : j = i
  · subst c; simp [keys, ask, a]
  · simp [keys, ask, c]

theorem tails_ask (a : i ∈ s.hid) (g t) : s.tails t = (s.ask i κ g).tails t := by
  funext j
  by_cases c : j = i
  · subst c; simp [tails, ask, a]
  · simp [tails, ask, c]

theorem seen_ask (g k) : κ k ∈ (s.ask i κ g).seen := mem_union_right _ (mem_image.2 ⟨k, mem_univ _, rfl⟩)

theorem ok_ask (h : s.Ok) (new : Injective κ ∧ ∀ k, κ k ∉ s.seen) (g) : (s.ask i κ g).Ok := fun j hj => by
  by_cases c : j = i
  · subst c
    refine ⟨notMem_erase _ _, fun k => ?_, fun k p => ?_⟩ <;> simp only [ask, update_self]
    exacts [seen_ask g k, lay_at new.1 k p]
  · have o := h j ((mem_insert.1 hj).resolve_left c)
    refine ⟨fun a => o.1 (mem_of_mem_erase a), fun k => ?_, fun k p => ?_⟩ <;> simp only [ask, update_of_ne c]
    · exact mem_union_left _ (o.2.1 k)
    · refine (lay_off fun k' p' e => new.2 k' ?_).trans ((book_seen (y := (s.e j k, _)) (o.2.1 k) g).trans (o.2.2 k p))
      have : s.e j k = κ k' := congrArg Prod.fst e
      exact this ▸ o.2.1 k

theorem size_ask (a : i ∈ s.hid) (g) : (s.ask i κ g).size ≤ s.size := by
  have h₁ := card_union_le s.seen (univ.image κ)
  have h₂ : #(univ.image κ) ≤ (r i).keys := card_image_le.trans (by simp)
  have h₃ := add_sum_erase s.hid (fun j => (r j).keys) a
  simp only [size, ask]
  omega

theorem book_ask (g g') : bookLay (r i) κ (s.w i) (s.book (mix (univ.image κ) g g')) = (s.ask i κ g).book g' := by
  funext y
  by_cases ex : ∃ k p, y = (κ k, (r i).number k p)
  · rw [lay_on ex (s.book g)]
    obtain ⟨k, p, rfl⟩ := ex
    exact (book_seen (s := s.ask i κ g) (y := (κ k, _)) (seen_ask g k) g').symm
  · have off (k p) : y ≠ (κ k, (r i).number k p) := fun e => ex ⟨k, p, e⟩
    rw [lay_off off]
    by_cases c : y.1 ∈ (s.ask i κ g).seen
    · rw [book_seen c]
      refine Eq.trans ?_ (lay_off off).symm
      by_cases c' : y.1 ∈ s.seen
      · rw [book_seen c', book_seen c']
      · exact (mix_not c').trans ((mix_mem ((mem_union.1 c).resolve_left c')).trans (mix_not c').symm)
    · exact (mix_not fun a => c (mem_union_left _ a)).trans ((mix_not fun a => c (mem_union_right _ a)).trans (mix_not c).symm)

theorem good_ask (h : s.Good d) (a : i ∈ s.hid) (g) : (s.ask i (d i) g).Good d :=
  ⟨fun j hj j' hj' => h.1 j (mem_of_mem_erase hj) j' (mem_of_mem_erase hj'), fun j hj k c => by
    rcases mem_union.1 c with c | c
    · exact h.2 j (mem_of_mem_erase hj) k c
    · obtain ⟨k', -, e⟩ := mem_image.1 c
      exact ne_of_mem_erase hj (congrArg Sigma.fst (h.1 j (mem_of_mem_erase hj) i a k k' e.symm))⟩

theorem pages_ask (h : s.Good d) (a : i ∈ s.hid) (g g') :
    s.pages d (mix (univ.image (d i)) g g') = (s.ask i (d i) g).pages d g' := by
  funext y
  by_cases ex : ∃ x : Slot r, x.1 ∈ s.hid ∧ loc d x = y
  · obtain ⟨⟨j, k, p⟩, hj, rfl⟩ := ex
    refine (pages_hid h hj _ k p).trans ?_
    by_cases e : j = i
    · subst e
      exact ((pages_seen (seen_ask g k) g').trans (lay_at (h.one a) k p)).symm
    · exact (pages_hid (good_ask h a g) (mem_erase.2 ⟨e, hj⟩) g' k p).symm
  · rw [pages_off fun x hx c => ex ⟨x, hx, c⟩, pages_off fun x hx c => ex ⟨x, mem_of_mem_erase hx, c⟩, ← book_ask]
    exact (lay_off fun k p e => ex ⟨⟨i, k, p⟩, a, e.symm⟩).symm

theorem lay_asked (h : s.Ok) (a : i ∈ s.asked) (g) : bookLay (r i) (s.e i) (s.w i) (s.book g) = s.book g :=
  lay_self fun k p => (book_seen ((h i a).2.1 k) g).trans ((h i a).2.2 k p)
end St

end SeedEngine.Specified.Proof.Book
