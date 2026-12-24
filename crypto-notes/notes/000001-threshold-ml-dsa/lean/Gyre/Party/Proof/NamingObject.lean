import Gyre.Party.Proof.NamingFirm
/-! # Objections keep the form of the specification's coordinator -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
variable {O : Oracles} {d : Lead}

def keyOf (r : Bytes) : ℕ := codeOf (pairOf r)
theorem take_two_lt {x y : Bytes} (hx : 2 ≤ x.length) (hy : 2 ≤ y.length) : x.take 2 < y.take 2 ↔ keyOf x < keyOf y := by
  obtain _ | ⟨a, _ | ⟨b, x⟩⟩ := x <;> simp at hx
  obtain _ | ⟨c, _ | ⟨e, y⟩⟩ := y <;> simp at hy
  simp only [List.take_succ_cons, List.take_zero, List.cons_lt_cons_iff, List.not_lt_nil, keyOf, codeOf, pairOf, List.getD_cons_zero,
    List.getD_cons_succ, Fin.lt_def, Fin.ext_iff, and_false, or_false]
  have := b.2; have := e.2
  omega
theorem take_two_eq {x y : Bytes} (hx : 2 ≤ x.length) (hy : 2 ≤ y.length) : x.take 2 = y.take 2 ↔ keyOf x = keyOf y := by
  obtain _ | ⟨a, _ | ⟨b, x⟩⟩ := x <;> simp at hx
  obtain _ | ⟨c, _ | ⟨e, y⟩⟩ := y <;> simp at hy
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, keyOf, codeOf, pairOf, List.getD_cons_zero,
    List.getD_cons_succ, Fin.ext_iff, and_true]
  have := b.2; have := e.2
  omega
theorem keyOf_lt (r : Bytes) : keyOf r < 65536 := by
  have := (r.getD 0 0).2; have := (r.getD 1 0).2
  simp only [keyOf, codeOf, pairOf]; omega
theorem keyOf_inj {x y : Bytes} (h : keyOf x = keyOf y) : pairOf x = pairOf y := by
  have := (x.getD 1 0).2; have := (y.getD 1 0).2
  simp only [keyOf, codeOf, pairOf, Prod.mk.injEq] at *; omega
/-- Records of objections in rising order. -/
def Rising (l : List Bytes) : Prop := (∀ r ∈ l, r.length = 2 + sigBytes) ∧ l.Pairwise fun x y => keyOf x < keyOf y
theorem rising_iff {l : List Bytes} : Rising l ↔ (∀ r ∈ l, r.length = 2 + sigBytes) ∧ l.Pairwise fun x y => x.take 2 < y.take 2 :=
  and_congr_right fun h => List.Pairwise.iff_of_mem fun hx hy => (take_two_lt (by rw [h _ hx]; omega) (by rw [h _ hy]; omega)).symm
theorem Rising.length {l : List Bytes} (h : Rising l) : l.length ≤ 65536 := by
  have := (List.Nodup.subperm (l₁ := l.map keyOf) ((List.pairwise_map.2 h.2).imp Nat.ne_of_lt) fun i hi =>
    (List.mem_range.2 (by obtain ⟨r, -, rfl⟩ := List.mem_map.1 hi; exact keyOf_lt r) : i ∈ List.range 65536)).length_le
  simpa using this
theorem Firm.rising (h : Firm O d) : Rising d.book.objections := rising_iff.2 h.fits.2.2.2
abbrev file (s : List Bytes) (r : Bytes) : List Bytes := s.orderedInsert (fun x y : Bytes => x.take 2 < y.take 2) r
theorem Rising.file {l : List Bytes} (h : Rising l) {r : Bytes} (hr : r.length = 2 + sigBytes) (hn : ∀ x ∈ l, keyOf x ≠ keyOf r) :
    Rising (file l r) := by
  refine ⟨fun x hx => ((List.mem_orderedInsert _).1 hx).elim (· ▸ hr) (h.1 x), ?_⟩
  induction l with
  | nil => simp [Gyre.Party.Naming.file]
  | cons a l ih =>
    have ha := h.1 a (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h.2
    have e := take_two_lt (x := r) (y := a) (by omega) (by omega)
    unfold Gyre.Party.Naming.file
    rw [List.orderedInsert_cons]
    split
    · rename_i c
      exact List.pairwise_cons.2 ⟨fun x hx => (List.mem_cons.1 hx).elim (· ▸ e.1 c) fun m => (e.1 c).trans (h1 x m), h.2⟩
    · rename_i c
      have := hn a (List.mem_cons_self ..)
      refine List.pairwise_cons.2 ⟨fun x hx => ((List.mem_orderedInsert _).1 hx).elim (fun q => ?_) (h1 x),
        ih ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), h2⟩ fun x hx => hn x (List.mem_cons_of_mem _ hx)⟩
      rw [e] at c; rw [q]; omega
theorem Rising.files {rs : List Bytes} (hr : Rising rs) : ∀ {l : List Bytes}, Rising l → (∀ x ∈ l, ∀ r ∈ rs, keyOf x ≠ keyOf r) →
    Rising (rs.foldl Gyre.Party.Naming.file l) ∧ ∀ x, x ∈ rs.foldl Gyre.Party.Naming.file l ↔ x ∈ l ∨ x ∈ rs := by
  induction rs with
  | nil => exact fun h _ => ⟨h, by simp⟩
  | cons r rs ih =>
    intro l h hn
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hr.2
    obtain ⟨a, b⟩ := ih ⟨fun x hx => hr.1 x (List.mem_cons_of_mem _ hx), h2⟩
      (h.file (hr.1 r (List.mem_cons_self ..)) fun x hx => hn x hx r (List.mem_cons_self ..)) fun x hx y hy =>
        ((List.mem_orderedInsert _).1 hx).elim (fun q => q ▸ (h1 y hy).ne) fun m => hn x m y (List.mem_cons_of_mem _ hy)
    refine ⟨a, fun x => (b x).trans ?_⟩
    rw [List.mem_orderedInsert, List.mem_cons]; tauto
/-- The filings of an answer with objections. -/
def filings (b : Bytes) (n : ℕ) : List Bytes := (List.range n).map fun k => cut b (1 + k * (2 + sigBytes)) (2 + sigBytes)
theorem objections_records {c : Committee} {w : List ℕ} {b : Bytes} {l} (h : objections O c w b 1 = some l) :
    l = (filings b l.length).map pairOf ∧ Rising (filings b l.length) ∧ 1 + l.length * 4629 ≤ b.length ∧ ∀ y ∈ l, y.1 ∈ w ∧ y.2 ∈ w := by
  unfold objections at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  simp only [List.length_map, List.length_range]
  have := Nat.div_mul_le_self (b.length - 1) (2 + sigBytes)
  refine ⟨rfl, ⟨fun r hr => ?_, List.pairwise_map.1 hc.2.2.1⟩, by have := hc.1; simp only [sigBytes] at *; omega, fun y hy => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    have := Nat.mul_le_mul_right (2 + sigBytes) (List.mem_range.1 hk)
    have := hc.1
    rw [cut, List.length_take, List.length_drop]
    simp only [sigBytes, Nat.succ_eq_add_one] at *
    omega
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact ⟨(hc.2.2.2 r hr).2.1, (hc.2.2.2 r hr).2.2.1⟩

/-- The records that the book lacks. -/
def unheld (k : Book) (b : Bytes) (n : ℕ) : List Bytes := (filings b n).filter fun r => ¬ k.Holds (pairOf r)
theorem holds_iff_key {k : Book} {r : Bytes} : k.Holds (pairOf r) ↔ ∃ x ∈ k.objections, keyOf x = keyOf r :=
  exists_congr fun _ => and_congr_right fun _ => ⟨congrArg codeOf, keyOf_inj⟩
def objectStep (O : Oracles) (c : Lead) (x : ℕ × Bytes) : Lead :=
  match Party.objections O c.task.who c.members x.2 1 with
  | some l => if l ≠ [] ∧ (∀ y ∈ l, y.1 = x.1 ∧ y ∉ c.batch.objections) ∧
        c.book.objections.countP (·.head? = some (byte x.1)) + (l.filter (¬ c.book.Holds ·)).length ≤ c.batch.f then
      { c with
        objections := c.objections ++ l, log := c.log.modify 1 fun e => { e with replies := e.replies.set (c.place x.1) none }
        book := { c.book with objections := (unheld c.book x.2 l.length).foldl file c.book.objections } }
    else c.name [x.1]
  | none => c.name [x.1]
theorem object_eq (d : Lead) (a : Party.Answers) :
    d.object O a = if d.log.length ≠ 2 then d else (a.filter (·.2.head? = some 11)).foldl (objectStep O) d := by
  unfold Lead.object
  congr 2; funext c x
  unfold objectStep
  dsimp only
  cases e : Party.objections O c.task.who c.members x.2 1 with
  | none => rfl
  | some l =>
    dsimp only
    have k : (List.range l.length).filter (fun k => ¬ c.book.Holds (l.getD k (0, 0))) = (List.range l.length).filter
        ((fun r => ¬ c.book.Holds (pairOf r)) ∘ fun k => cut x.2 (1 + k * (2 + sigBytes)) (2 + sigBytes)) := List.filter_congr fun k hk => by
      have := congrArg (·.getD k (0, 0)) (objections_records e).1
      simp only [filings, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.1 hk), Option.map_some,
        Option.getD_some] at this
      simp only [Function.comp, List.getD_eq_getElem?_getD, this]
    rw [unheld, filings, List.filter_map, List.foldl_map, k]
theorem Rising.unheld {k : Book} {b n} (h : Rising (filings b n)) (hk : Rising k.objections) :
    Rising ((unheld k b n).foldl Gyre.Party.Naming.file k.objections) ∧
      ∀ x, x ∈ (unheld k b n).foldl Gyre.Party.Naming.file k.objections ↔ x ∈ k.objections ∨ x ∈ unheld k b n :=
  Rising.files ⟨fun x hx => h.1 x (List.mem_filter.1 hx).1, h.2.sublist List.filter_sublist⟩ hk fun x hx r hr q =>
    (of_decide_eq_true (List.mem_filter.1 hr).2 : ¬ k.Holds (pairOf r)) (holds_iff_key.2 ⟨x, hx, q⟩)
theorem lacks_one {C : List ℕ} (hC : C.Nodup) {K : List ℕ} {x : ℕ} (hx : x ∉ K) :
    (C.filter (· ∉ K ++ [x])).length + (if x ∈ C then 1 else 0) = (C.filter (· ∉ K)).length := by
  induction C with
  | nil => rfl
  | cons y C ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hC
    have := ih h2
    by_cases e : y = x
    · subst e; simp_all
    · by_cases m : y ∈ K <;> simp_all [Ne.symm e] <;> omega
/-- Only the book's names and objections, the batch's objections and the digests of replies have changed. -/
structure Filed (d d' : Lead) : Prop where
  (rest : d' = { d with book := { d.book with lied := d'.book.lied, objections := d'.book.objections }, log := d'.log, objections := d'.objections })
  (log : d'.log.map (fun e => (e.common, e.own, e.replies.length)) = d.log.map fun e => (e.common, e.own, e.replies.length))
theorem Filed.trans {a b c : Lead} (h : Filed a b) (h' : Filed b c) : Filed a c := ⟨by rw [h'.rest, h.rest], h'.log.trans h.log⟩
theorem Filed.length {d' : Lead} (h : Filed d d') : d'.log.length = d.log.length := by simpa using congrArg List.length h.log
theorem Firm.objectStep (h : Firm O d) {x : ℕ × Bytes} (hx : ∀ y ∈ d.objections, y.1 < x.1) : Firm O (objectStep O d x) ∧
    Filed d (objectStep O d x) ∧ ∀ y ∈ (objectStep O d x).objections, y.1 ≤ x.1 := by
  have no : Firm O (d.name [x.1]) ∧ Filed d (d.name [x.1]) ∧ ∀ y ∈ (d.name [x.1]).objections, y.1 ≤ x.1 :=
    ⟨h.name _, ⟨rfl, rfl⟩, fun y hy => (hx y hy).le⟩
  unfold Gyre.Party.Naming.objectStep
  split
  swap; · exact no
  rename_i l e
  split_ifs with c
  swap; · exact no
  obtain ⟨e1, r1, -, m1⟩ := objections_records e
  have n : Noted d { d with log := d.log.modify 1 fun e => { e with replies := e.replies.set (d.place x.1) none } } :=
    ⟨rfl, modify_map _ _ _ _ fun _ => by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨{ h.noted n h.lacking with
    fits := ⟨h.fits.1, h.fits.2.1, h.fits.2.2.1, rising_iff.1 (r1.unheld h.rising).1⟩
    objections := ⟨?_, fun y hy => (List.mem_append.1 hy).elim (h.objections.2 y) (m1 y)⟩ }, ⟨rfl, n.log⟩,
    fun y hy => (List.mem_append.1 hy).elim (fun m => (hx y m).le) fun m => (c.2.1 y m).1.le⟩
  refine List.map_append ▸ List.pairwise_append.2 ⟨h.objections.1, ?_, fun a ha b hb => ?_⟩
  · rw [e1, List.map_map]; exact List.pairwise_map.2 r1.2
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
    have := hx y hy; have := (c.2.1 z hz).1; have := (h.entry (h.members.2 _ (h.objections.2 y hy).2)).2.2
    unfold codeOf; omega
theorem Firm.objects (h : Firm O d) {a : Party.Answers} (ha : (a.map (·.1)).Pairwise (· < ·)) (hx : ∀ y ∈ d.objections, ∀ x ∈ a, y.1 < x.1) :
    Firm O (a.foldl (Gyre.Party.Naming.objectStep O) d) ∧ Filed d (a.foldl (Gyre.Party.Naming.objectStep O) d) ∧
      ∀ y ∈ (a.foldl (Gyre.Party.Naming.objectStep O) d).objections, y ∈ d.objections ∨ ∃ x ∈ a, y.1 ≤ x.1 := by
  induction a generalizing d with
  | nil => exact ⟨h, ⟨rfl, rfl⟩, fun _ => .inl⟩
  | cons x a ih =>
    obtain ⟨h1, h2, h3⟩ := h.objectStep fun y hy => hx y hy x (List.mem_cons_self ..)
    rw [List.map_cons, List.pairwise_cons] at ha
    obtain ⟨i1, i2, i3⟩ := ih h1 ha.2 fun y hy z hz => (h3 y hy).trans_lt (ha.1 _ (List.mem_map_of_mem hz))
    exact ⟨i1, h2.trans i2, fun y hy => .inr ((i3 y hy).elim (fun m => ⟨x, List.mem_cons_self .., h3 y m⟩)
      fun ⟨z, hz, e⟩ => ⟨z, List.mem_cons_of_mem _ hz, e⟩)⟩
theorem Firm.object (h : Firm O d) {a : Party.Answers} (ha : Ans d a) (h0 : d.log.length ≤ 2 → d.objections = []) :
    Firm O (d.object O a) ∧ Filed d (d.object O a) := by
  rw [object_eq]
  split
  · exact ⟨h, rfl, rfl⟩
  · exact (h.objects (ha.1.1.sublist (List.filter_sublist.map _)) (by rw [h0 (by omega)]; nofun)).imp id (·.1)
theorem Filed.noted {d' : Lead} (f : Filed d d') : Noted d { d with log := d'.log } := ⟨rfl, f.log, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Open.object (h : Open O d) {a : Party.Answers} (ha : Ans d a) (h0 : d.log.length ≤ 2 → d.objections = []) :
    Open O (d.object O a) := by
  obtain ⟨h1, f⟩ := h.toFirm.object ha h0
  have l := f.length
  refine ⟨h1, by rw [f.rest]; exact h.side, by rw [f.rest]; exact h.noGifts, by rw [f.rest]; exact (h.tagged.noted f.noted :), ?_⟩
  have := h.stage
  rw [f.rest]
  unfold Undealt Tested' at *
  dsimp only
  rwa [l]
end Gyre.Party.Naming
