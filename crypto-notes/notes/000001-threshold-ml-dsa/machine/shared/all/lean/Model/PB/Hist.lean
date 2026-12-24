import Model.PB.Inv
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel

variable {E : Env} {cap : Caps} {h h' : VH} {q : VQ} {a : VA} {x : VQ × VA}

theorem passed_cons {n i cs} : VH.Passed ((q, a) :: h) n i cs ↔
    (∃ y o first, q = .reply n i y ∧ a = .out (.pass o cs first)) ∨ VH.Passed h n i cs := by
  constructor
  · rintro ⟨y, o, f, hm⟩
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact .inl ⟨y, o, f, rfl, rfl⟩
    · exact .inr ⟨y, o, f, e⟩
  · rintro (⟨y, o, f, rfl, rfl⟩ | ⟨y, o, f, e⟩)
    · exact ⟨y, o, f, List.mem_cons_self⟩
    · exact ⟨y, o, f, List.mem_cons_of_mem _ e⟩
theorem joined_cons {n i src} : VH.Joined ((q, a) :: h) n i src ↔ (∃ l k, q = .join n i l k src) ∨ VH.Joined h n i src := by
  constructor
  · rintro ⟨l, k, b, hm⟩
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact .inl ⟨l, k, rfl⟩
    · exact .inr ⟨l, k, b, e⟩
  · rintro (⟨l, k, rfl⟩ | ⟨l, k, b, e⟩)
    · exact ⟨l, k, a, List.mem_cons_self⟩
    · exact ⟨l, k, b, List.mem_cons_of_mem _ e⟩
theorem stored_cons {n i p k d} : VH.Stored ((q, a) :: h) n i p k d ↔ q = .store n i p k d ∨ VH.Stored h n i p k d := by
  constructor
  · rintro ⟨b, hm⟩
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact .inl rfl
    · exact .inr ⟨b, e⟩
  · rintro (rfl | ⟨b, e⟩)
    · exact ⟨a, List.mem_cons_self⟩
    · exact ⟨b, List.mem_cons_of_mem _ e⟩
theorem formed_cons {n i w v} : VH.Formed ((q, a) :: h) n i w v ↔ (q = .form n i w ∧ a = .vec v) ∨ VH.Formed h n i w v := by
  constructor
  · intro hm
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact .inl ⟨rfl, rfl⟩
    · exact .inr e
  · rintro (⟨rfl, rfl⟩ | e)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ e
theorem pars_cons_new (R : Par) : VH.pars ((.new R, a) :: h) = h.pars ++ [R] := by
  simp [VH.pars, List.filterMap_append]
theorem pars_cons_of (hq : ∀ R, q ≠ .new R) : VH.pars ((q, a) :: h) = h.pars := by
  cases q <;> first | exact absurd rfl (hq _) | simp [VH.pars, List.filterMap_append]
theorem pars_prefix (x : VQ × VA) (h : VH) : h.pars <+: VH.pars (x :: h) := by
  obtain ⟨q, a⟩ := x
  by_cases c : ∃ R, q = .new R
  · obtain ⟨R, rfl⟩ := c; rw [pars_cons_new]; exact List.prefix_append _ _
  · rw [pars_cons_of fun R e => c ⟨R, e⟩]; exact List.prefix_refl _
theorem prefix_get {α : Type} {l l' : List α} (hp : l <+: l') {n : Nat} {y : α} (e : l[n]? = some y) : l'[n]? = some y := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
theorem prefix_get_lt {α : Type} {l l' : List α} (hp : l <+: l') {n : Nat} (e : n < l.length) : l'[n]? = l[n]? := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getElem?_append_left e]

theorem pars_suffix (hs : h' <:+ h) : h'.pars <+: h.pars := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | nil => exact List.prefix_refl _
  | cons y t ih => exact ih.trans (pars_prefix y _)
theorem pars_mono (hs : h' <:+ h) {n : Nat} {R} (e : h'.pars[n]? = some R) : h.pars[n]? = some R := prefix_get (pars_suffix hs) e
theorem passed_mono (hs : h' <:+ h) {n i cs} : h'.Passed n i cs → h.Passed n i cs :=
  fun ⟨y, o, f, e⟩ => ⟨y, o, f, hs.subset e⟩
theorem joined_mono (hs : h' <:+ h) {n i s} : h'.Joined n i s → h.Joined n i s := fun ⟨y, o, f, e⟩ => ⟨y, o, f, hs.subset e⟩
theorem stored_mono (hs : h' <:+ h) {n i p k d} : h'.Stored n i p k d → h.Stored n i p k d := fun ⟨y, e⟩ => ⟨y, hs.subset e⟩
theorem formed_mono (hs : h' <:+ h) {n i w v} : h'.Formed n i w v → h.Formed n i w v := fun e => hs.subset e
theorem all_mono (hs : h' <:+ h) {R n w e} : h'.All R n w e → h.All R n w e := fun c j hj => formed_mono hs (c j hj)
theorem parent_mono (hs : h' <:+ h) {n m k d} : h'.Parent n m k d → h.Parent n m k d :=
  fun ⟨i, p, j, c1, c2⟩ => ⟨i, p, j, joined_mono hs c1, stored_mono hs c2⟩
theorem root_mono (hs : h' <:+ h) {n r} (c : h'.Root n r) : h.Root n r := by
  induction c with
  | self e k => exact .self (pars_mono hs e) k
  | step p _ ih => exact .step (parent_mono hs p) ih
theorem legalStore_mono (hs : h' <:+ h) {R n cs k d} (c : LegalStore E h' R n cs k d) : LegalStore E h R n cs k d := by
  unfold LegalStore at c ⊢
  split
  · rename_i e; rw [if_pos e] at c
    obtain ⟨e, e', tt, V, c1, c2, c3, c4⟩ := c
    exact ⟨e, e', tt, V, all_mono hs c1, c2, all_mono hs c3, c4⟩
  · rename_i e; rw [if_neg e] at c
    obtain ⟨c1, c2, m, d', c3⟩ := c
    exact ⟨c1, c2, m, d', parent_mono hs c3⟩
theorem tbl_mem {b y} (e : look h.tbl b = some y) : (.hash b, .y y) ∈ h := by
  induction h with
  | nil => simp [VH.tbl, look] at e
  | cons z h ih =>
    obtain ⟨q, a⟩ := z
    by_cases c : ∃ b' y', q = .hash b' ∧ a = .y y'
    · obtain ⟨b', y', rfl, rfl⟩ := c
      have : VH.tbl ((.hash b', .y y') :: h) = (b', y') :: VH.tbl h := rfl
      rw [this, look] at e
      split at e
      · rename_i eb; cases e; subst eb; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e)
    · have : VH.tbl ((q, a) :: h) = VH.tbl h := by
        cases q <;> cases a <;> first | rfl | exact absurd ⟨_, _, rfl, rfl⟩ c
      exact List.mem_cons_of_mem _ (ih (this ▸ e))

theorem AllLegal.suffix (hl : AllLegal E cap h) (hs : h' <:+ h) : AllLegal E cap h' := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | nil => exact hl
  | cons y t ih => exact ih hl.2
theorem AllLegal.at (hl : AllLegal E cap h) (hm : (q, a) ∈ h) : ∃ h', ((q, a) :: h') <:+ h ∧ h' <:+ h ∧ Legal E h' cap q := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
  have : ((q, a) :: t) <:+ s ++ (q, a) :: t := List.suffix_append _ _
  exact ⟨t, this, (List.suffix_cons _ _).trans this, (hl.suffix this).1⟩
theorem AllLegal.two (hl : AllLegal E cap h) {q' a'} (hm : (q, a) ∈ h) (hm' : (q', a') ∈ h) : (q, a) = (q', a') ∨
    (∃ h', h' <:+ h ∧ Legal E h' cap q ∧ (q', a') ∈ h') ∨ ∃ h', h' <:+ h ∧ Legal E h' cap q' ∧ (q, a) ∈ h' := by
  induction h with
  | nil => cases hm
  | cons z h ih =>
    rcases List.mem_cons.1 hm with e | e <;> rcases List.mem_cons.1 hm' with e' | e'
    · exact .inl (e.trans e'.symm)
    · subst e; exact .inr (.inl ⟨h, List.suffix_cons _ _, hl.1, e'⟩)
    · subst e'; exact .inr (.inr ⟨h, List.suffix_cons _ _, hl.1, e⟩)
    · rcases ih hl.2 e e' with c | ⟨t, c1, c2⟩ | ⟨t, c1, c2⟩
      · exact .inl c
      · exact .inr (.inl ⟨t, c1.trans (List.suffix_cons _ _), c2⟩)
      · exact .inr (.inr ⟨t, c1.trans (List.suffix_cons _ _), c2⟩)
theorem stored_unique (hl : AllLegal E cap h) {m i p k d m' i' k' d'} (c : h.Stored m i p k d) (c' : h.Stored m' i' p k' d') :
    m = m' ∧ i = i' ∧ k = k' ∧ d = d' := by
  obtain ⟨a, c⟩ := c; obtain ⟨a', c'⟩ := c'
  rcases hl.two c c' with e | ⟨t, _, l, e⟩ | ⟨t, _, l, e⟩
  · cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨R, cs, _, _, no, _⟩ := l.2.2.2; exact absurd ⟨_, e⟩ (no _ _ _ _)
  · obtain ⟨R, cs, _, _, no, _⟩ := l.2.2.2; exact absurd ⟨_, e⟩ (no _ _ _ _)
theorem joined_facts (hl : AllLegal E cap h) {n i src} (c : h.Joined n i src) :
    ∃ R, h.pars[n]? = some R ∧ i ∈ R.places ∧ R.C i = false ∧ if R.kind = .keygen ∨ i ∉ R.S then src = none else
      ∃ p m j k d R', src = some p ∧ h.Stored m j p k d ∧ h.pars[m]? = some R' ∧ Follows R R' ∧ down R' j = i := by
  obtain ⟨l, kn, a, c⟩ := c
  obtain ⟨t, _, hs, g⟩ := hl.at c
  obtain ⟨R, c1, c2, c3, _, c5⟩ := g.2.2.2
  refine ⟨R, pars_mono hs c1, c2, c3, ?_⟩
  split
  · rename_i e; rw [if_pos e] at c5; exact c5
  · rename_i e; rw [if_neg e] at c5
    obtain ⟨p, m, j, k, d, R', d1, d2, d3, d4, d5, _⟩ := c5
    exact ⟨p, m, j, k, d, R', d1, stored_mono hs d2, pars_mono hs d3, d4, d5⟩
theorem joined_src (hl : AllLegal E cap h) {n i p} (c : h.Joined n i (some p)) :
    ∃ R m j k d R', h.pars[n]? = some R ∧ R.kind ≠ .keygen ∧ i ∈ R.S ∧ R.C i = false ∧ h.Stored m j p k d ∧
      h.pars[m]? = some R' ∧ Follows R R' ∧ down R' j = i := by
  obtain ⟨R, c1, _, c3, c4⟩ := joined_facts hl c
  split at c4
  · cases c4
  · rename_i e
    obtain ⟨p', m, j, k, d, R', d1, d2, d3⟩ := c4
    cases d1
    exact ⟨R, m, j, k, d, R', c1, fun z => e (.inl z), Classical.byContradiction fun z => e (.inr z), c3, d2, d3⟩
theorem stored_facts (hl : AllLegal E cap h) {n i p k d} (c : h.Stored n i p k d) :
    ∃ R cs, h.pars[n]? = some R ∧ h.Passed n i cs ∧ LegalStore E h R n cs k d := by
  obtain ⟨a, c⟩ := c
  obtain ⟨t, _, hs, g⟩ := hl.at c
  obtain ⟨R, cs, c1, c2, _, c4⟩ := g.2.2.2
  exact ⟨R, cs, pars_mono hs c1, passed_mono hs c2, legalStore_mono hs c4⟩
theorem formed_facts (hl : AllLegal E cap h) {n i w v} (c : h.Formed n i w v) :
    ∃ (h' : VH) (R : Par) (cs : List Common), h' <:+ h ∧ h'.pars[n]? = some R ∧ h'.Passed n i cs ∧ LegalForm E h' R n i cs w := by
  obtain ⟨t, _, hs, g⟩ := hl.at c
  obtain ⟨R, cs, c1, c2, c3⟩ := g.2.2.2
  exact ⟨t, R, cs, hs, c1, c2, c3⟩
theorem passed_lt (hl : AllLegal E cap h) {n i cs} (c : h.Passed n i cs) : n < h.pars.length := by
  obtain ⟨y, o, f, c⟩ := c
  obtain ⟨t, _, hs, g⟩ := hl.at c
  exact Nat.lt_of_lt_of_le g.2.2.2 (pars_suffix hs).length_le
theorem parent_unique (hl : AllLegal E cap h) {n m k d m' k' d'} (c : h.Parent n m k d) (c' : h.Parent n m' k' d') :
    m = m' ∧ k = k' ∧ d = d' := by
  have key : ∀ {i p j m k d i' p' j' m' k' d' l kn t l' kn' a'}, t <:+ h → Legal E t cap (.join n i l kn (some p)) →
      h.Stored m j p k d → (VQ.join n i' l' kn' (some p'), a') ∈ t → h.Stored m' j' p' k' d' → m = m' ∧ k = k' ∧ d = d' := by
    intro i p j m k d i' p' j' m' k' d' l kn t l' kn' a' hs g s1 e s2
    obtain ⟨R, _, _, _, _, c5⟩ := g.2.2.2
    split at c5
    · cases c5
    · obtain ⟨p0, m0, j0, k0, d0, R', d1, d2, _, _, _, d6⟩ := c5
      cases d1
      obtain ⟨_, m1, j1, k1, d1, _, _, _, _, _, s3, _⟩ := joined_src (hl.suffix hs) ⟨_, _, _, e⟩
      have u1 := stored_unique hl s1 (stored_mono hs d2)
      have u2 := stored_unique hl s2 (stored_mono hs s3)
      have u3 := d6 m1 k1 d1 ⟨_, _, _, ⟨_, _, _, e⟩, s3⟩
      exact ⟨u1.1.trans (u3.1.symm.trans u2.1.symm), u1.2.2.1.trans (u3.2.1.symm.trans u2.2.2.1.symm),
        u1.2.2.2.trans (u3.2.2.symm.trans u2.2.2.2.symm)⟩
  obtain ⟨i, p, j, ⟨l, kn, a, c⟩, s1⟩ := c; obtain ⟨i', p', j', ⟨l', kn', a', c'⟩, s2⟩ := c'
  rcases hl.two c c' with e | ⟨t, hs, g, e⟩ | ⟨t, hs, g, e⟩
  · cases e; have := stored_unique hl s1 s2; exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  · exact key hs g s1 e s2
  · have := key hs g s2 e s1; exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
theorem parent_not_keygen (hl : AllLegal E cap h) {n m k d R} (c : h.Parent n m k d) (e : h.pars[n]? = some R) :
    R.kind ≠ .keygen := by
  obtain ⟨i, p, j, c, _⟩ := c
  obtain ⟨R', _, _, _, _, _, c1, c2, _⟩ := joined_src hl c
  rw [e] at c1; cases c1; exact c2

theorem root_of_keygen (hl : AllLegal E cap h) {n r R} (c : h.Root n r) (e : h.pars[n]? = some R) (k : R.kind = .keygen) :
    n = r := by
  cases c with
  | self _ _ => rfl
  | step p _ => exact absurd k (parent_not_keygen hl p e)
theorem root_parent (hl : AllLegal E cap h) {n m k d r} (c : h.Root n r) (p : h.Parent n m k d) : h.Root m r := by
  cases c with
  | self e k => exact absurd k (parent_not_keygen hl p e)
  | step p' c => rw [(parent_unique hl p p').1]; exact c
theorem root_stored {n r} (c : h.Root n r) : n = r ∨ ∃ i p k d, h.Stored r i p k d := by
  induction c with
  | self _ _ => exact .inl rfl
  | step p _ ih =>
    rcases ih with rfl | ih
    · obtain ⟨_, p, j, _, s⟩ := p; exact .inr ⟨j, p, _, _, s⟩
    · exact .inr ih
theorem parent_cons_of (hl : AllLegal E cap ((q, a) :: h)) (hq : ∀ n i l k s, q ≠ .join n i l k s) {n m k d}
    (c : VH.Parent ((q, a) :: h) n m k d) : h.Parent n m k d := by
  obtain ⟨i, p, j, c1, c2⟩ := c
  rcases joined_cons.1 c1 with ⟨l, kn, e⟩ | b1
  · exact absurd e (hq _ _ _ _ _)
  · rcases stored_cons.1 c2 with rfl | b2
    · obtain ⟨_, m', j', k', d', _, _, _, _, _, s, _⟩ := joined_src hl.2 b1
      obtain ⟨R, cs, _, _, no, _⟩ := hl.1.2.2.2
      exact absurd s (no _ _ _ _)
    · exact ⟨i, p, j, b1, b2⟩
theorem root_cons_of (hl : AllLegal E cap ((q, a) :: h)) (hq : ∀ n i l k s, q ≠ .join n i l k s) {n r}
    (hr : r < h.pars.length) (c : VH.Root ((q, a) :: h) n r) : h.Root n r := by
  induction c with
  | self e k => exact .self ((prefix_get_lt (pars_prefix _ h) hr).symm.trans e) k
  | step p _ ih => exact .step (parent_cons_of hl hq p) (ih hr)
theorem root_cons_join {n' i l kn src n r} (no : ∀ i p k d, ¬ h.Stored n' i p k d)
    (c : VH.Root ((.join n' i l kn src, a) :: h) n r) :
    h.Root n r ∨ (n = n' ∧ ∃ p m j k d, src = some p ∧ h.Stored m j p k d ∧ h.Root m r) := by
  induction c with
  | self e k => rw [pars_cons_of (fun _ z => by cases z)] at e; exact .inl (.self e k)
  | step p _ ih =>
    obtain ⟨i0, p, j, c1, c2⟩ := p
    rcases stored_cons.1 c2 with z | b2
    · cases z
    rcases ih with ih | ⟨rfl, _⟩
    · rcases joined_cons.1 c1 with ⟨l', k', z⟩ | b1
      · cases z; exact .inr ⟨rfl, p, _, j, _, _, rfl, b2, ih⟩
      · exact .inl (.step ⟨i0, p, j, b1, b2⟩ ih)
    · exact absurd b2 (no _ _ _ _)

end E2E.PB
