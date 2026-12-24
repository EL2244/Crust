import ExactSeeds.Robust.Proof.RulesItems
/-! # One batch for a fresh part, and one owner for a kept part -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

theorem Move.joined_cases {p b} (mv : Move C E T st st' j p) (hb : p.joined b ≠ none) : (st.party j).joined b ≠ none ∨
    ∃ r, reqOf st b = some r ∧ MayJoin st j b r ∧ p = joinAt (st.party j) b r := by
  rcases mv.coarse with f | ⟨c, r, hr, m, e⟩ | ⟨c, r, pass, hr, m, -, e⟩ | e
  · exact .inl (f.1 ▸ hb)
  · by_cases k : b = c
    · exact .inr ⟨r, k ▸ hr, k ▸ m, k ▸ e⟩
    · exact .inl (by simpa [e, joinAt, k] using hb)
  · rw [e] at hb; simp only [Local.verdict] at hb; grind
  · exact .inl (by simpa [e, restartAt] using hb)
theorem MayJoin.free {b r k x} (m : MayJoin st j b r) (hx : x ∈ partsOf r k) (e : x.1 ≠ b) :
    (st.party j).hold k x = .free := by
  have := (m.2.2.2 k).2 x hx
  rw [if_neg e] at this; exact this.1
/-- A part that a joined batch carries is locked to it or gone, until the batch goes on. -/
theorem Items.pending (I : Items st j) {b k x} (h : (st.party j).joined b ≠ none) (g : ¬ Going st b) (n : Names st b k x)
    (e : x.1 ≠ b) : (st.party j).hold k x = .locked b ∨ (st.party j).hold k x = .gone := by
  rcases h' : (st.party j).joined b with _ | _ | _
  exacts [(h h').elim, .inr (I.failed h' g n e), .inl (I.waits h' n e)]
/-- The batches that party `j` has joined name each part once. -/
structure Parts (st : State Γ τ) (j : Fin Γ.N) : Prop where
  taken : ∀ {b x}, (st.party j).joined b ≠ none → Names st b .fresh x → (st.party j).hold .fresh x ≠ .free
  fresh : ∀ {b b' x}, (st.party j).joined b ≠ none → (st.party j).joined b' ≠ none → Names st b .fresh x →
    Names st b' .fresh x → b = b'
  kept : ∀ {b b' x}, (st.party j).joined b ≠ none → (st.party j).joined b' ≠ none → ¬ Going st b → ¬ Going st b' →
    Names st b .kept x → Names st b' .kept x → b = b'
theorem Parts.step (K : Parts st j) (B : Batches C st) (I : Items st j) (h : Next C cap E T st st') : Parts st' j := by
  have g := h.keeps
  have mv := h.move j
  have twice {b b' r r'} (m : MayJoin st j b r) (e : joinAt (st.party j) b r = joinAt (st.party j) b' r') : b = b' := by
    have := congrArg (·.joined b) e; have := m.2.2.1; simp only [joinAt] at *; grind
  refine ⟨fun {b x} hb n => ?_, fun {b b' x} hb hb' n n' => ?_, fun {b b' x} hb hb' ng ng' n n' => ?_⟩
  · rcases mv.joined_cases hb with o | ⟨r, hr, m, e⟩
    · have n := I.names_back g o n
      have := K.taken o n
      rcases mv.coarse with f | ⟨c, r, hr, m, e⟩ | ⟨c, r, pass, hr, m, ps, e⟩ | e
      · have := f.2 .fresh x; grind
      · rw [e]; simp only [joinAt]; grind
      · rw [e]; simp only [Local.verdict]
        have := fun k => (names_of hr).1 (I.locked (k := .fresh) (x := x) (b := c) (by simp) k).2.1
        have := fun k => (I.carried o n k).1
        have := (names_of (b := c) (k := .fresh) (x := x) hr).1
        grind
      · simp [e, restartAt]
    · have := (names_of (g.req hr)).1 n; have := m.2.2.1; have := fun k => (I.held (k := .fresh) (x := x) k).1
      rw [e]; simp only [joinAt]; grind
  · have one {b b' r} (hr : reqOf st b = some r) (m : MayJoin st j b r) (o : (st.party j).joined b' ≠ none)
        (n : Names st' b .fresh x) (n' : Names st' b' .fresh x) : b = b' := by
      have n' := I.names_back g o n'
      have := K.taken o n'; have := MayJoin.free m ((names_of (g.req hr)).1 n); have := fun k => (I.carried o n' k).1
      have := m.2.2.1; grind
    rcases mv.joined_cases hb with o | ⟨r, hr, m, e⟩ <;> rcases mv.joined_cases hb' with o' | ⟨r', hr', m', e'⟩
    · exact K.fresh o o' (I.names_back g o n) (I.names_back g o' n')
    · exact (one hr' m' o n' n).symm
    · exact one hr m o' n n'
    · exact twice m (e.symm.trans e')
  · have one {b b' r} (hr : reqOf st b = some r) (m : MayJoin st j b r) (o : (st.party j).joined b' ≠ none)
        (ng : ¬ Going st' b') (n : Names st' b .kept x) (n' : Names st' b' .kept x) : b = b' := by
      have n' := I.names_back g o n'
      have ng : ¬ Going st b' := fun k => ng (g.going k)
      have := I.pending o ng n'; have := MayJoin.free m ((names_of (g.req hr)).1 n); have := fun k => (I.carried o n' k).1
      have := fun k => B.passed (I.held (k := .kept) (x := x) k).2.1
      have := m.2.2.1; grind
    rcases mv.joined_cases hb with o | ⟨r, hr, m, e⟩ <;> rcases mv.joined_cases hb' with o' | ⟨r', hr', m', e'⟩
    · exact K.kept o o' (fun k => ng (g.going k)) (fun k => ng' (g.going k)) (I.names_back g o n) (I.names_back g o' n')
    · exact (one hr' m' o ng n' n).symm
    · exact one hr m o' ng' n n'
    · exact twice m (e.symm.trans e')
theorem Reach.parts (h : Reach C cap E T st) (j : Fin Γ.N) : Parts st j := by
  induction h with
  | start x => constructor <;> simp [State.start]
  | step r n _ ih => exact ih.step r.batches (r.items j) n

/-! ## Batches that all honest preparers have joined -/

theorem exists_honest (hC : #C ≤ Γ.f) {P : Finset (Fin Γ.N)} (h : Γ.f < #P) : ∃ j ∈ P, j ∉ C :=
  exists_mem_notMem_of_card_lt_card (hC.trans_lt h)
variable (C) in
def Joined (st : State Γ τ) (b : ℕ) : Prop :=
  ∃ r, reqOf st b = some r ∧ 2 * Γ.f + 1 ≤ #r.prep ∧ ∀ j ∈ r.prep, j ∉ C → (st.party j).joined b ≠ none
theorem MayGo.joined {b B} (h : MayGo C cap st b B) : Joined C st b := ⟨_, reqOf_eq h.1, h.2.2.1, h.2.2.2.1⟩
theorem MayGo.not_going {b B} (h : MayGo C cap st b B) : ¬ Going st b := fun ⟨B', e, k⟩ => by
  obtain rfl : B = B' := by simpa [h.1] using e
  simp [h.2.1] at k
section Valid
variable (V : Γ.Valid) (hC : #C ≤ Γ.f) (I : ∀ j, Items st j)
include V hC I
theorem Joined.fits {b r} (h : Joined C st b) (hr : reqOf st b = some r) :
    ∃ i, i ∉ C ∧ (st.party i).joined b ≠ none ∧ Fits st i b r := by
  obtain ⟨r', hr', m, a⟩ := h
  rw [hr] at hr'; cases hr'
  obtain ⟨i, hi, hc⟩ := exists_honest hC (P := r.prep) (by omega)
  exact ⟨i, hc, a i hi hc, (I i).fits' (a i hi hc) hr⟩
theorem Joined.passed {b k x} (h : Joined C st b) (n : Names st b k x) (e : x.1 ≠ b) : Passed st x.1 :=
  let ⟨_, hr, hx⟩ := n; let ⟨_, _, _, f⟩ := h.fits V hC I hr; (f.old k x hx e).2.2.1
/-- A batch and the batch that made one of its parts have the same preparers. -/
theorem Joined.same {b k x r} (h : Joined C st b) (hr : reqOf st b = some r) (n : x ∈ partsOf r k) :
    st.preparers x = some r.prep := by
  by_cases e : x.1 = b
  · exact preparers_iff.2 ⟨r, e ▸ hr, rfl⟩
  · exact let ⟨_, _, _, f⟩ := h.fits V hC I hr; (f.old k x n e).1
theorem Joined.join {b k x} (h : Joined C st b) (n : Names st b k x) (hj : j ∉ C) (o : (st.party j).joined x.1 ≠ none) :
    (st.party j).joined b ≠ none := by
  obtain ⟨r, hr, hx⟩ := n
  obtain ⟨r', hr', e⟩ := preparers_iff.1 (h.same V hC I hr hx)
  obtain ⟨r'', hr'', -, a⟩ := h
  rw [hr] at hr''; cases hr''
  exact a j (e ▸ ((I j).fits' o hr').mem) hj
end Valid

/-! ## The owner of a kept part -/

theorem PartOf.names {k a x} : PartOf st k a x → Names st a.1 k x := fun ⟨r, h, e⟩ => ⟨r, h, List.mem_of_getElem? e⟩
theorem PartOf.unique {k a x y} : PartOf st k a x → PartOf st k a y → x = y := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => by
  rw [h] at h'; cases h'; simpa [e] using e'
variable (C) in
/-- The newest attempt on a kept part, against what honest parties hold. -/
structure Owners (st : State Γ τ) : Prop where
  part : ∀ {y a}, st.owner y = some a → Going st a.1 ∧ PartOf st .kept a y
  bound : ∀ {j y a}, j ∉ C → (st.party j).hold .kept y = .bound a → st.owner y = some a
  waits : ∀ {j y a}, j ∉ C → (st.party j).joined a.1 = some true → Going st a.1 → PartOf st .kept a y → st.owner y = some a
  freed : ∀ {j y a}, j ∉ C → st.owner y = some a → ((st.party j).hold .kept y = .free ∨
    ∃ b, (st.party j).joined b ≠ none ∧ ¬ Going st b ∧ Names st b .kept y) → Γ.carry = true ∧ Passed st a.1
theorem Owners.step (O : Owners C st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (B : Batches C st) (I : ∀ j, Items st j)
    (K : ∀ j, Parts st j) (h : Next C cap E T st st') : Owners C st' := by
  have g := h.keeps
  rcases h.go_cases with ⟨ow, gb⟩ | ⟨b, D, G⟩
  · refine ⟨fun {y a} e => ?_, fun {j y a} hj e => ?_, fun {j y a} hj e ga pa => ?_, fun {j y a} hj e k => ?_⟩
    · exact let ⟨x, z⟩ := O.part (ow ▸ e); ⟨g.going x, g.partOf z⟩
    · rw [ow]
      by_cases o : (st.party j).hold .kept y = .bound a
      · exact O.bound hj o
      rcases (h.move j).coarse with f | ⟨c, r, hr, m, k⟩ | ⟨c, r, pass, hr, m, ps, k⟩ | k
      · have := f.2 .kept y; grind
      · rw [k] at e; simp only [joinAt] at e; grind
      · rw [k] at e; simp only [Local.verdict] at e
        obtain ⟨p, n, rfl⟩ : pass = true ∧ y ∈ partsOf r .kept ∧ a = (c, (partsOf r .kept).idxOf y) := by grind
        exact O.waits hj m (ps p).1 ⟨r, hr, List.getElem?_idxOf n⟩
      · simp [k, restartAt] at e
    · rw [ow]
      have ga := gb _ ga
      obtain ⟨r, hr, -, al⟩ := B.going ga
      refine O.waits hj ?_ ga (g.partOf_back hr pa)
      rcases (h.move j).coarse with f | ⟨c, r', hr', m, k⟩ | ⟨c, r', pass, hr', m, ps, k⟩ | k
      · exact f.1 ▸ e
      · have := m.1; have := m.2.2.1; have := al j
        rw [k] at e; simp only [joinAt] at e; grind
      · rw [k] at e; simp only [Local.verdict] at e; grind
      · simp [k, restartAt] at e
    · rw [ow] at e
      obtain ⟨ga, pa⟩ := O.part e
      suffices Γ.carry = true ∧ Passed st a.1 from ⟨this.1, g.passed this.2⟩
      rcases k with k | ⟨b, hb, ng, n⟩
      · by_cases o : (st.party j).hold .kept y = .free
        · exact O.freed hj e (.inl o)
        rcases (h.move j).coarse with f | ⟨c, r, hr, m, k'⟩ | ⟨c, r, pass, hr, m, ps, k'⟩ | k'
        · obtain ⟨c, a', bd⟩ : Γ.carry = true ∧ ∃ a', (st.party j).hold .kept y = .bound a' := by have := f.2 .kept y; grind
          obtain rfl : a = a' := by simpa [e] using O.bound hj bd
          exact ⟨c, ((I j).bound bd).2.2⟩
        · rw [k'] at k; simp only [joinAt] at k; grind
        · rw [k'] at k; simp only [Local.verdict] at k
          have := fun k => (names_of hr).1 ((I j).locked (k := .kept) (x := y) (b := c) (by simp) k).2.1
          obtain ⟨rfl, n⟩ : y.1 = c ∧ y ∉ partsOf r .kept := by grind
          have ne : y.1 ≠ a.1 := fun e => n ((names_of hr).1 (e ▸ pa.names))
          have := ((I j).carried (Joined.join V hC I (B.going ga) pa.names hj (by simp [m])) pa.names ne).1
          simp [m] at this
        · simp [k', restartAt] at k
      · have ng : ¬ Going st b := fun k => ng (g.going k)
        rcases (h.move j).joined_cases hb with o | ⟨r, hr, m, -⟩
        · exact O.freed hj e (.inr ⟨b, o, ng, (I j).names_back g o n⟩)
        · by_cases yb : y.1 = b
          · exact (ng (yb ▸ B.passed (Joined.passed V hC I (B.going ga) pa.names fun e => ng (yb ▸ e ▸ ga)))).elim
          · exact O.freed hj e (.inl (MayJoin.free m ((names_of (g.req hr)).1 n) yb))
  · have hr := reqOf_eq G.may.1
    have ng := G.may.not_going
    have jb := G.may.joined
    have pend {j y} (hj : j ∉ C) (n : y ∈ partsOf D.req .kept) (k : (st.party j).hold .kept y ≠ .gone) :
        (st.party j).hold .kept y = .locked b := by
      obtain ⟨d, p, -⟩ := (I j).held k
      exact ((I j).pending (jb.join V hC I ⟨_, hr, n⟩ hj (by simp [d])) ng ⟨_, hr, n⟩
        fun e => ng (e ▸ B.passed p)).resolve_right k
    refine ⟨fun {y a} e => ?_, fun {j y a} hj e => ?_, fun {j y a} hj e ga pa => ?_, fun {j y a} hj e k => ?_⟩
    · rw [G.owner] at e; simp only at e
      split_ifs at e with n
      · cases e; exact ⟨(G.going _).2 (.inr rfl), _, g.req hr, List.getElem?_idxOf n⟩
      · exact let ⟨x, z⟩ := O.part e; ⟨g.going x, g.partOf z⟩
    · rw [G.party] at e; rw [G.owner]; simp only
      split_ifs with n
      · have := pend hj n (by simp [e]); simp [e] at this
      · exact O.bound hj e
    · rw [G.party] at e; rw [G.owner]; simp only
      obtain ⟨r, hr', f⟩ := (I j).fits (b := a.1) (by simp [e])
      have pa := g.partOf_back hr' pa
      rcases (G.going _).1 ga with ga | ab
      · split_ifs with n
        · have ab : a.1 ≠ b := fun k => ng (k ▸ ga)
          by_cases ya : y.1 = a.1
          · have := ((I j).carried (jb.join V hC I ⟨_, hr, n⟩ hj (by simp [ya, e])) ⟨_, hr, n⟩ (ya ▸ ab)).1
            simp [ya, e] at this
          · have w := (I j).waits e pa.names ya
            have := pend hj n (by simp [w]); simp [w, ab] at this
        · exact O.waits hj e ga pa
      · obtain ⟨b, i⟩ := a
        subst ab
        obtain ⟨r', hr'', pa⟩ := pa
        rw [hr] at hr' hr''; cases hr'; cases hr''
        obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 pa
        rw [if_pos (List.getElem_mem l), (f.nodup .kept).idxOf_getElem]
    · rw [G.party] at k; rw [G.owner] at e; simp only at e
      split_ifs at e with n
      · rcases k with k | ⟨c, hc, ngc, nc⟩
        · have := pend hj n (by simp [k]); simp [k] at this
        · have nc := (I j).names_back g hc nc
          have o : (st.party j).joined y.1 ≠ none := by
            by_cases yc : y.1 = c
            · exact yc ▸ hc
            · simp [((I j).carried hc nc yc).1]
          obtain rfl := (K j).kept (jb.join V hC I ⟨_, hr, n⟩ hj o) hc ng (fun k => ngc (g.going k)) ⟨_, hr, n⟩ nc
          exact (ngc ((G.going _).2 (.inr rfl))).elim
      · have := O.freed hj e (k.imp_right fun ⟨c, hc, ngc, nc⟩ => ⟨c, hc, fun k => ngc (g.going k), (I j).names_back g hc nc⟩)
        exact ⟨this.1, g.passed this.2⟩
theorem Reach.owners (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach C cap E T st) : Owners C st := by
  induction h with
  | start x => constructor <;> simp [State.start]
  | step r n _ ih => exact ih.step V hC r.batches r.items r.parts n
end ExactSeeds.Robust.Proof
