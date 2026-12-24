import ExactSeeds.Robust.Proof.Join.RunPoints
/-! # The relation after an act of a run or an audit -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
  {u : Left J h a} {v : Right J h a} (R : Rel H s u v) (i : G.H)

/-- The state of the parties after an act of party `i`. -/
abbrev after (st : (J a.2).State) (y : G.Answer noRule × G.Mem noRule × Local Γ × G.tallies.State) : (J a.2).State :=
  { st.put i { st.party i with mind := y.2.2.1, notes := (st.party i).notes.after i y.2.1 } with tally := y.2.2.2 }
theorem after_self (st : (J a.2).State) (y) :
    (after i st y).party i = { st.party i with mind := y.2.2.1, notes := (st.party i).notes.after i y.2.1 } := update_self ..
theorem after_other (st : (J a.2).State) (y) {j} (n : j ≠ i) : (after i st y).party j = st.party j := update_of_ne n ..
theorem after_books (st : (J a.2).State) (y j) : ((after i st y).party j).books = (st.party j).books := by
  by_cases c : j = i
  · rw [c, after_self]
  · rw [after_other i st y c]
/-- An act keeps books, requests of runs and closed runs. -/
theorem after_grows {st : (J a.2).State} {y} (k : KeepsRuns (st.party i).mind y.2.2.1) : Grows st (after i st y) := by
  refine ⟨fun _ => rfl, fun j n B e => ⟨B, by rw [after_books]; exact e, rfl, rfl, fun _ => rfl⟩, fun j x hx => ?_⟩
  by_cases c : j = i
  · subst c
    rw [after_self]
    exact k x hx
  · rw [after_other i st y c]
    exact ⟨x, hx, rfl, fun _ => rfl⟩
/-- Views read the requests and digests of a memory only. -/
theorem seens_notes {J : Setup Γ G} {φ} {books : List J.Book} {n n' : Notes (G := G)} {r x y y'} (k : Seens φ (mem books n) r x y y') :
    Seens φ (mem books n') r x y y' := { k with }
theorem sights_notes {J : Setup Γ G} {φ} {books : List J.Book} {n n' : Notes (G := G)} {y y'} (k : Sights φ (mem books n) y y') :
    Sights φ (mem books n') y y' :=
  ⟨k.task, k.same, k.seen, fun r l q b x e => seens_notes (k.run r l q b x e), fun l q b x e => seens_notes (k.audit l q b x e)⟩

include R
theorem rel_base {y y'} (D : Did H a s (v.1.number i) i u.1.st v.2.1.1 v.2.1.2.1 y y') (U : ∀ j, Usable ((after i u.1.st y).party j))
    {t : G.tallies.State} (S : Seats y.2.2.2 t) {T : Tapes (J a.2)} (e : (fun z => T (.inr z)) = fun z => u.2.1 (.inr z))
    (z : Robust.State Γ (Held (rule J h)))
    (k : z.party = y'.2.2.1.party ∧ z.values = y'.2.2.1.values ∧ z.count = y'.2.2.1.count ∧ z.batches = y'.2.2.1.batches)
    (sg : ∀ m ∈ z.signed, (after i u.1.st y).Signed m) (gv : ∀ x ∈ z.given, (after i u.1.st y).Given H a s x.1 x.2) :
    Rel H s ({ u.1 with st := after i u.1.st y }, T, u.2.2)
      ({ v.1 with notes := update v.1.notes i ((v.1.notes i).after i y.2.1), tally := t }, (y'.2.1, z, y'.2.2.2), fun z => T (.inl z), ()) := by
  obtain ⟨o', m', x', t'⟩ := y'
  obtain ⟨-, ⟨same, others⟩, vw, r, tl⟩ := D
  dsimp only at same others vw r tl k ⊢
  generalize m'.tasks = tk, m'.ended = en, m'.trail = tr at same
  subst same
  dsimp only at others
  obtain ⟨_, _, _, pt, _, _, _, _, _, _⟩ := z
  obtain ⟨rfl, rfl, rfl, rfl⟩ : pt = x'.party ∧ _ = v.2.1.2.1.values ∧ _ = v.2.1.2.1.count ∧ _ = v.2.1.2.1.batches :=
    ⟨k.1, k.2.1.trans r.rest.1, k.2.2.1.trans r.rest.2.1, k.2.2.2.trans r.rest.2.2⟩
  refine ⟨⟨rfl, R.tape.2.trans e.symm⟩, R.tidy, { R.desks with }, R.known, R.said, ⟨tl, S⟩, fun j => ?_, R.key, R.named, fun j => ?_,
    fun j au => ?_, sg, gv, fun j => ?_⟩
  · have b := R.party j
    have U := U j
    by_cases c : j = i
    · subst c
      dsimp only
      rw [after_self] at U ⊢
      have jn : y.2.2.1.joined = _ := r.joined
      refine ⟨b.salts, by simpa only [jn] using b.waits, b.books, by simp only [update_self, b.notes], by simp only [jn]; exact b.record,
        b.joined, (List.length_map (as := (u.1.st.party j).books) (·.req)) ▸ r.ready.minds, fun au => (vw.tasks au).imp ?_,
        vw.ended.imp fun _ _ t => ⟨t.1, t.2.1, seens_notes t.2.2⟩, U⟩
      rintro _ _ (t | _)
      exacts [sights_notes t, trivial]
    · dsimp only
      rw [after_other i _ y c] at U ⊢
      exact ⟨b.salts, b.waits, b.books, (update_of_ne c ..).trans b.notes, b.record, b.joined, r.others j c ▸ b.minds,
        fun au => by dsimp only; rw [(others j c).1 au]; exact b.tasks au, by dsimp only; rw [(others j c).2]; exact b.ended, U⟩
  · dsimp only
    by_cases c : j = i
    · rw [c, after_self]
      exact closed_ceased.2 r.ready.quiet
    · rw [after_other i _ y c]
      exact R.closed j
  · dsimp only
    by_cases c : j = i
    · rw [c, after_self]
      exact vw.walked au
    · rw [after_other i _ y c, (others j c).1]
      exact R.walked j au
  · dsimp only
    by_cases c : j = i
    · rw [c, after_self]
      exact vw.shut
    · rw [after_other i _ y c, (others j c).2]
      exact R.shut j
theorem rel_after (hP : PointsTrue) (hT : ResponseTrue) (hM : MarksStay) (F : (J a.2).Fits a.2) (F' : G.Fits) {y y'}
    (D : Did H a s (v.1.number i) i u.1.st v.2.1.1 v.2.1.2.1 y y') (U : ∀ j, Usable ((after i u.1.st y).party j))
    {t : G.tallies.State} (S : Seats y.2.2.2 t) {T : Tapes (J a.2)} (e : (fun z => T (.inr z)) = fun z => u.2.1 (.inr z)) :
    Rel H s ({ u.1 with st := after i u.1.st y }, T, u.2.2)
      ({ v.1 with notes := update v.1.notes i ((v.1.notes i).after i y.2.1), tally := t }, y'.2, fun z => T (.inl z), ()) := by
  have R₀ := rel_base R i D U S e { y'.2.2.1 with signed := [], given := [] } ⟨rfl, rfl, rfl, rfl⟩ nofun nofun
  have M := (hM Γ G J h H (fun _ => a.2) 0 a s (Classical.arbitrary _) F F' _ _ (after_grows i D.ruled.keeps)).2 fun j =>
    ⟨(R.party j).usable, R.closed j, (hP Γ G J h H (fun _ => a.2) 0 a s (Classical.arbitrary _) F F' u v R j).2.2.2⟩
  have resp := (hT Γ G J h H (fun _ => a.2) 0 a s (Classical.arbitrary _) F F' _ _ R₀).2 i []
  have mine {q} (l : q ∈ y.2.2.1.runs) : q ∈ ((after i u.1.st y).party i).mind.runs := by rw [after_self]; exact l
  refine rel_base R i D U S e y'.2.2.1 ⟨rfl, rfl, rfl, rfl⟩ (fun m l => ?_) fun x l => ?_
  · rcases D.ruled.signed m l with l | ⟨q, lq, rfl, n, k⟩
    · exact M.1 m (R.signed m l)
    · refine ⟨(mem (ρ := noRule) ((after i u.1.st y).party i).books Notes.start).naming q.req [], rfl,
        k.trans (card_le_card fun j hj => ?_), i, n, q.req, ⟨q, mine lq, rfl⟩, rfl⟩
      refine mem_filter.2 ⟨(mem_filter.1 hj).1, ?_⟩
      by_cases c : j ∈ G.corrupt
      · exact .inl c
      · exact .inr ((resp q (mine lq)).1 j c ((mem_filter.1 hj).2.resolve_left c))
  · rcases D.ruled.given x l with l | ⟨q, lq, c, b, e₁, e₂, t, rfl⟩
    · exact M.2 _ _ (R.given x l)
    · obtain ⟨_, _, _, _, _, _, _, -, -, lt, -⟩ := Robust.Proof.step_tail_release e₂
      obtain ⟨x, rn, vl⟩ := (resp q (mine lq)).2 b (c b).2 (by simpa [onRun] using lt) t
      obtain ⟨B, eB, -⟩ := whole_passed (((U i).runs q (mine lq)).1 _ (List.getElem_mem lt))
      exact ⟨i, ((R₀.party i).record _ B eB).1, q, mine lq, c, b, x, [], rfl, e₁, e₂, rn,
        congrArg (assemble a.2 (image a.2 s) (Protocol.topsIn q.view b) (c b).1 (c b).2) (funext vl).symm⟩
end ExactSeeds.Robust.Join.Proof.Runs
