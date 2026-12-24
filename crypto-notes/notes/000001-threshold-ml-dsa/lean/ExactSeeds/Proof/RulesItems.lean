import ExactSeeds.Proof.RulesGrow
/-! # Batches and the items that a party holds -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ.N τ} {j : Fin Γ.N}

/-! ## Batches -/

theorem going_set {l : List (Batch Γ.N)} {b c : ℕ} {B B' D : Batch Γ.N} (h : l[b]? = some B) (hD : (l.set b B')[c]? = some D) :
    l[c]? = some D ∨ (c = b ∧ D = B') := by
  by_cases e : b = c
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1] at hD
    exact .inr ⟨rfl, (Option.some.inj hD).symm⟩
  · exact .inl (by rwa [List.getElem?_set_ne e] at hD)
variable (C cap) in
/-- The step lets batch `b` go on. -/
structure Goes (st st' : State Γ.N τ) (b : ℕ) (B : Batch Γ.N) : Prop where
  may : MayGo Γ C cap st b B
  party : st'.party = st.party
  owner : st'.owner = fun x => if x ∈ partsOf B.req .kept then some (b, (partsOf B.req .kept).idxOf x) else st.owner x
  going : ∀ c, Going st' c ↔ Going st c ∨ c = b
  passed : ∀ c, Passed st' c → Passed st c
  errors : st'.errors = st.errors
theorem Next.go_cases (h : Next Γ C cap E T st st') :
    (st'.owner = st.owner ∧ ∀ b, Going st' b → Going st b) ∨ ∃ b B, Goes C cap st st' b B := by
  cases h with
  | name r =>
    refine .inl ⟨rfl, fun b ⟨B, h, e⟩ => ⟨B, ?_, e⟩⟩
    rw [List.getElem?_append] at h
    split_ifs at h
    · exact h
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h); cases e
  | go b B z h =>
    refine .inr ⟨b, B, h, rfl, rfl, fun c => ⟨fun ⟨D, hD, e⟩ => ?_, ?_⟩, fun c ⟨D, hD, e⟩ => ?_, rfl⟩
    · exact (going_set h.1 hD).imp (fun k => ⟨D, k, e⟩) And.left
    · rintro (k | rfl)
      · exact (Next.keeps (E := E) (T := T) (.go b B z h)).going k
      · exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.1).1, rfl⟩
    · rcases going_set h.1 hD with k | ⟨rfl, rfl⟩
      exacts [⟨D, k, e⟩, ⟨B, h.1, e⟩]
  | spoil b r z h =>
    refine .inl ⟨rfl, fun c ⟨D, hD, e⟩ => ?_⟩
    rcases going_set h hD with k | ⟨rfl, rfl⟩
    exacts [⟨D, k, e⟩, ⟨_, h, rfl⟩]
  | verdict i b B pass h =>
    refine .inl ⟨rfl, fun c ⟨D, hD, e⟩ => ?_⟩
    rcases going_set h hD with k | ⟨rfl, rfl⟩
    exacts [⟨D, k, e⟩, ⟨_, h, e⟩]
  | _ => exact .inl ⟨rfl, fun _ => id⟩
variable (C) in
/-- A batch that has passed went on and is not spoiled, and all honest preparers joined a batch that goes on. -/
structure Batches (st : State Γ.N τ) : Prop where
  flags : ∀ B ∈ st.batches, (B.passed = true → B.going = true ∧ B.spoiled = false) ∧ (B.spoiled = true → B.going = true)
  going : ∀ {b}, Going st b → ∃ r, reqOf st b = some r ∧ #r.prep = Γ.M ∧ ∀ j ∈ r.prep, j ∉ C → (st.party j).joined b ≠ none
theorem Batches.passed (I : Batches C st) {b} : Passed st b → Going st b := fun ⟨B, h, e⟩ =>
  ⟨B, h, ((I.flags B (List.mem_of_getElem? h)).1 e).1⟩
theorem Batches.spoiled (I : Batches C st) {b} : Spoiled st b → Going st b ∧ ¬ Passed st b := fun ⟨B, h, e⟩ =>
  ⟨⟨B, h, (I.flags B (List.mem_of_getElem? h)).2 e⟩, fun ⟨B', h', e'⟩ => by
    obtain rfl : B = B' := by simpa [h] using h'
    simpa [e] using ((I.flags B (List.mem_of_getElem? h)).1 e').2⟩
theorem Batches.step (I : Batches C st) (h : Next Γ C cap E T st st') : Batches C st' where
  flags D hD := by
    cases h with
    | name r =>
      rcases List.mem_append.1 hD with k | k
      · exact I.flags D k
      · obtain rfl := List.mem_singleton.1 k; simp
    | go b B z h =>
      rcases List.mem_or_eq_of_mem_set hD with k | rfl
      · exact I.flags D k
      · have := I.flags B (List.mem_of_getElem? h.1); have := h.2.1; grind
    | spoil b r z h =>
      rcases List.mem_or_eq_of_mem_set hD with k | rfl
      · exact I.flags D k
      · simp
    | verdict i b B pass h _ _ p =>
      rcases List.mem_or_eq_of_mem_set hD with k | rfl
      · exact I.flags D k
      · have := I.flags B (List.mem_of_getElem? h); grind
    | _ => exact I.flags D hD
  going {b} hb := by
    have old (k : Going st b) : ∃ r, reqOf st' b = some r ∧ #r.prep = Γ.M ∧
        ∀ j ∈ r.prep, j ∉ C → (st'.party j).joined b ≠ none :=
      let ⟨r, e, m, a⟩ := I.going k; ⟨r, h.keeps.req e, m, fun j hj hc => h.keeps.joined (a j hj hc)⟩
    rcases h.go_cases with k | ⟨c, B, k⟩
    · exact old (k.2 b hb)
    · rcases (k.going b).1 hb with e | rfl
      · exact old e
      · exact ⟨_, h.keeps.req (reqOf_eq k.may.1), k.may.2.2.1, fun j hj hc => h.keeps.joined (k.may.2.2.2.1 j hj hc)⟩

/-! ## Items -/

variable (Γ) in
/-- A move that joins no batch, takes no verdict and keeps the locks on parts. -/
def Fade (p p' : Local Γ.N) : Prop := p'.joined = p.joined ∧ ∀ k x, p'.hold k x = p.hold k x ∨
  (p'.hold k x = .gone ∧ (k = .gate ∨ ∀ b, p.hold k x ≠ .locked b)) ∨
  (p'.hold k x = .free ∧ k = .kept ∧ Γ.carry = true ∧ ∃ a, p.hold k x = .bound a) ∨
  (k = .gate ∧ ((p'.hold k x = .free ∧ ∃ n, p.hold k x = .locked n) ∨ (p.hold k x = .free ∧ ∃ n, p'.hold k x = .locked n)))
theorem fade_close (p : Local Γ.N) (as : List Name) : Fade Γ p (p.close Γ as) :=
  ⟨rfl, fun k x => by simp only [Local.close]; split_ifs <;> grind⟩
theorem fade_closeRun (p : Local Γ.N) (n x) : Fade Γ p (p.closeRun Γ n x) :=
  ⟨rfl, fun k x => by simp only [Local.closeRun, Local.close]; split_ifs <;> grind⟩
theorem spendKept_hold (p : Local Γ.N) (as k y) : (spendKept p as).hold k y = p.hold k y ∨
    ((spendKept p as).hold k y = .gone ∧ k = .kept ∧ ∃ a ∈ as, p.hold k y = .bound a) := by
  simp only [spendKept]; split_ifs <;> grind
theorem fade_spend (p : Local Γ.N) (as bs) : Fade Γ p ((spendKept p as).close Γ bs) := ⟨rfl, fun k y => by
  have := (fade_close (spendKept p as) bs).2 k y; have := spendKept_hold p as k y; grind⟩
theorem dropAt_hold (p : Local Γ.N) (k x k' y) :
    (dropAt p k x).hold k' y = if k' = k ∧ y = x then .gone else p.hold k' y := by
  by_cases e : k' = k
  · subst e; by_cases e : y = x <;> simp [dropAt, e]
  · simp [dropAt, e]
theorem Move.coarse {p} (h : Move Γ C E T st st' j p) : Fade Γ (st.party j) p ∨
    (∃ b r, reqOf st b = some r ∧ MayJoin Γ st j b r ∧ p = joinAt (st.party j) b r) ∨
    (∃ b r pass, reqOf st b = some r ∧ (st.party j).joined b = some true ∧ (pass = true → Going st b ∧ Passed st' b) ∧
      p = (st.party j).verdict b r pass) ∨ p = restartAt (st.party j) := by
  cases h with
  | join b r h m => exact .inr (.inl ⟨b, r, h, m, rfl⟩)
  | verdict b r pass h m k => exact .inr (.inr (.inl ⟨b, r, pass, h, m, k, rfl⟩))
  | restart => exact .inr (.inr (.inr rfl))
  | start r _ m => exact .inl ⟨rfl, fun k x => by have := m.2.2.2.2.2.2.2.2.2.1 x; simp only [startAt]; grind⟩
  | act n r v x =>
    refine .inl ⟨act_joined .., fun k y => ?_⟩
    rcases act_cases Γ (st.party j) n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x])) with
      ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, _, -, e⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (fade_spend (setRun ..) ..).2 k y
    · simp only [spendGate, setRun]; grind
    · exact (fade_closeRun (setRun ..) ..).2 k y
    · exact .inl rfl
  | closeRun => exact .inl (fade_closeRun ..)
  | closeAttempt => exact .inl (fade_close ..)
  | drop k x h => exact .inl ⟨rfl, fun k' y => by rw [dropAt_hold]; grind⟩
  | _ => exact .inl ⟨rfl, fun _ _ => .inl rfl⟩
/-- What holds of a batch that party `j` has joined. -/
structure Fits (st : State Γ.N τ) (j : Fin Γ.N) (b : ℕ) (r : BatchReq Γ.N) : Prop where
  mem : j ∈ r.prep
  card : #r.prep = Γ.M
  online : if Γ.fixed then ∃ O ∈ r.online, O ⊆ r.prep ∧ #O = Γ.T else r.online = none
  nodup : ∀ k, (partsOf r k).Nodup
  new : ∀ k, ∀ x ∈ partsOf r k, x.1 = b → x.2 < newOf r k
  old : ∀ k, ∀ x ∈ partsOf r k, x.1 ≠ b →
    st.From x r.prep r.online ∧ (st.party j).joined x.1 = some false ∧ Passed st x.1 ∧ Makes st k x
theorem Fits.mono {b r} (h : Fits st j b r) (g : Keeps st st') : Fits st' j b r :=
  ⟨h.mem, h.card, h.online, h.nodup, h.new, fun k x hx e =>
    let ⟨a, b, c, d⟩ := h.old k x hx e; ⟨g.from a, g.done b, g.passed c, g.makes d⟩⟩
/-- The items of party `j`. -/
structure Items (st : State Γ.N τ) (j : Fin Γ.N) : Prop where
  held : ∀ {k x}, (st.party j).hold k x ≠ .gone → (st.party j).joined x.1 = some false ∧ Passed st x.1 ∧ Makes st k x
  fits : ∀ {b}, (st.party j).joined b ≠ none → ∃ r, reqOf st b = some r ∧ Fits st j b r
  locked : ∀ {k x b}, k ≠ .gate → (st.party j).hold k x = .locked b →
    (st.party j).joined b = some true ∧ Names st b k x ∧ x.1 ≠ b
  waits : ∀ {b k x}, (st.party j).joined b = some true → Names st b k x → x.1 ≠ b → (st.party j).hold k x = .locked b
  failed : ∀ {b k x}, (st.party j).joined b = some false → ¬ Going st b → Names st b k x → x.1 ≠ b →
    (st.party j).hold k x = .gone
  bound : ∀ {k x a}, (st.party j).hold k x = .bound a →
    PartOf st k a x ∧ (st.party j).joined a.1 = some false ∧ Passed st a.1
theorem Items.fits' (I : Items st j) {b r} (h : (st.party j).joined b ≠ none) (e : reqOf st b = some r) : Fits st j b r := by
  obtain ⟨r', e', f⟩ := I.fits h
  rw [e] at e'; cases e'; exact f
theorem Items.carried (I : Items st j) {b k x} (h : (st.party j).joined b ≠ none) (n : Names st b k x) (e : x.1 ≠ b) :
    (st.party j).joined x.1 = some false ∧ Passed st x.1 ∧ Makes st k x :=
  let ⟨_, hr, hx⟩ := n; ((I.fits' h hr).old k x hx e).2
theorem Items.names_back (I : Items st j) (g : Keeps st st') {b k x} (h : (st.party j).joined b ≠ none) :
    Names st' b k x → Names st b k x := let ⟨_, e, _⟩ := I.fits h; g.names_back e
theorem names_gate {b x} : ¬ Names st b .gate x := fun ⟨_, _, h⟩ => by simp [partsOf] at h
theorem names_of {b k x r} (e : reqOf st b = some r) : Names st b k x ↔ x ∈ partsOf r k :=
  ⟨fun ⟨_, h, k⟩ => by rw [e] at h; cases h; exact k, fun h => ⟨r, e, h⟩⟩
/-- An item that is gone stays gone once the party has its verdict on the batch that made it. -/
theorem Move.gone {p k x} (h : Move Γ C E T st st' j p) (I : Items st j) (e : (st.party j).hold k x = .gone)
    (d : (st.party j).joined x.1 = some false) : p.hold k x = .gone := by
  rcases h.coarse with f | ⟨b, r, hr, m, rfl⟩ | ⟨b, r, pass, hr, m, -, rfl⟩ | rfl
  · have := f.2 k x; grind
  · have := (m.2.2.2.2 k).2 x; simp only [joinAt]; grind
  · simp only [Local.verdict]; grind
  · rfl
theorem Items.step (I : Items st j) (h : Next Γ C cap E T st st') : Items st' j := by
  have g := h.keeps
  have mv := h.move j
  have fits {b} (hb : (st'.party j).joined b ≠ none) : (st.party j).joined b ≠ none ∨
      ∃ r, reqOf st b = some r ∧ MayJoin Γ st j b r ∧ st'.party j = joinAt (st.party j) b r := by
    rcases mv.coarse with f | ⟨c, r, hr, m, e⟩ | ⟨c, r, pass, hr, m, -, e⟩ | e
    · exact .inl (f.1 ▸ hb)
    · by_cases k : b = c
      · exact .inr ⟨r, k ▸ hr, k ▸ m, k ▸ e⟩
      · exact .inl (by simpa [e, joinAt, k] using hb)
    · rw [e] at hb; simp only [Local.verdict] at hb; grind
    · exact .inl (by simpa [e, restartAt] using hb)
  refine ⟨fun {k x} hx => ?_, fun {b} hb => ?_, fun {k x b} hk hx => ?_, fun {b k x} hb n ne => ?_,
    fun {b k x} hb ng n ne => ?_, fun {k x a} hx => ?_⟩
  · have old (k' : (st.party j).hold k x ≠ .gone) :
        (st'.party j).joined x.1 = some false ∧ Passed st' x.1 ∧ Makes st' k x :=
      let ⟨a, b, c⟩ := I.held k'; ⟨g.done a, g.passed b, g.makes c⟩
    rcases mv.coarse with f | ⟨b, r, hr, m, e⟩ | ⟨b, r, pass, hr, m, ps, e⟩ | e
    · exact old (by have := f.2 k x; grind)
    · exact old (by have := (m.2.2.2.2 k).2 x; rw [e] at hx; simp only [joinAt] at hx; grind)
    · by_cases n : x.1 = b ∧ x.2 < newOf r k
      · have : pass = true := by rw [e] at hx; simp only [Local.verdict] at hx; grind
        obtain ⟨rfl, n⟩ := n
        exact ⟨by simp [e, Local.verdict], (ps this).2, r, g.req hr, n⟩
      · exact old (by rw [e] at hx; simp only [Local.verdict] at hx; grind)
    · simp [e, restartAt] at hx
  · rcases fits hb with k | ⟨r, hr, m, e⟩
    · exact let ⟨r, hr, f⟩ := I.fits k; ⟨r, g.req hr, f.mono g⟩
    · refine ⟨r, g.req hr, Fits.mono ⟨m.1, m.2.1, m.2.2.2.1, fun k => (m.2.2.2.2 k).1, fun k x hx e => ?_, fun k x hx e => ?_⟩ g⟩
      · simpa [e] using (m.2.2.2.2 k).2 x hx
      · have := (m.2.2.2.2 k).2 x hx
        rw [if_neg e] at this
        exact ⟨this.2, I.held (by simp [this.1])⟩
  · rcases mv.coarse with f | ⟨c, r, hr, m, e⟩ | ⟨c, r, pass, hr, m, ps, e⟩ | e
    · have : (st.party j).hold k x = .locked b := by have := f.2 k x; grind
      exact let ⟨a, b, c⟩ := I.locked hk this; ⟨f.1 ▸ a, g.names b, c⟩
    · rw [e] at hx ⊢; simp only [joinAt] at hx ⊢
      split_ifs at hx with n
      · cases hx; exact ⟨by simp, ⟨r, g.req hr, n.1⟩, n.2⟩
      · obtain ⟨a, b', c'⟩ := I.locked hk hx
        have := m.2.2.1
        exact ⟨by grind, g.names b', c'⟩
    · rw [e] at hx ⊢; simp only [Local.verdict] at hx ⊢
      have : (st.party j).hold k x = .locked b ∧ b ≠ c := by grind
      exact let ⟨a, b, c⟩ := I.locked hk this.1; ⟨by grind, g.names b, c⟩
    · simp [e, restartAt] at hx
  · have hk : k ≠ .gate := fun e => names_gate (e ▸ n)
    rcases mv.coarse with f | ⟨c, r, hr, m, e⟩ | ⟨c, r, pass, hr, m, ps, e⟩ | e
    · rw [f.1] at hb
      have := I.waits hb (I.names_back g (by simp [hb]) n) ne; have := f.2 k x; grind
    · rw [e] at hb ⊢; simp only [joinAt] at hb ⊢
      by_cases bc : b = c
      · subst bc; rw [if_pos ⟨(names_of (g.req hr)).1 n, ne⟩]
      · rw [update_of_ne bc] at hb
        have := I.waits hb (I.names_back g (by simp [hb]) n) ne; have := (m.2.2.2.2 k).2 x; grind
    · rw [e] at hb ⊢; simp only [Local.verdict] at hb ⊢
      have bc : b ≠ c := by grind
      rw [update_of_ne bc] at hb
      have n := I.names_back g (by simp [hb]) n
      have := I.waits hb n ne; have := I.carried (by simp [hb]) n ne; grind
    · simp [e, restartAt] at hb
  · have ng : ¬ Going st b := fun k => ng (g.going k)
    by_cases o : (st.party j).joined b = some false
    · have n := I.names_back g (by simp [o]) n
      exact mv.gone I (I.failed o ng n ne) (I.carried (by simp [o]) n ne).1
    have hk : k ≠ .gate := fun e => names_gate (e ▸ n)
    rcases mv.coarse with f | ⟨c, r, hr, m, e⟩ | ⟨c, r, pass, hr, m, ps, e⟩ | e
    · exact (o (f.1 ▸ hb)).elim
    · rw [e] at hb; simp only [joinAt] at hb; grind
    · rw [e] at hb ⊢; simp only [Local.verdict] at hb ⊢
      obtain rfl : b = c := by grind
      have := I.waits m (g.names_back hr n) ne; grind
    · simp [e, restartAt]
  · have old (k' : (st.party j).hold k x = .bound a) :
        PartOf st' k a x ∧ (st'.party j).joined a.1 = some false ∧ Passed st' a.1 :=
      let ⟨a, b, c⟩ := I.bound k'; ⟨g.partOf a, g.done b, g.passed c⟩
    rcases mv.coarse with f | ⟨c, r, hr, m, e⟩ | ⟨c, r, pass, hr, m, ps, e⟩ | e
    · exact old (by have := f.2 k x; grind)
    · exact old (by rw [e] at hx; simp only [joinAt] at hx; grind)
    · by_cases o : (st.party j).hold k x = .bound a
      · exact old o
      rw [e] at hx; simp only [Local.verdict] at hx
      obtain ⟨p, n, rfl⟩ : pass = true ∧ x ∈ partsOf r k ∧ a = (c, (partsOf r k).idxOf x) := by grind
      exact ⟨⟨r, g.req hr, List.getElem?_idxOf n⟩, by simp [e, Local.verdict], (ps p).2⟩
    · simp [e, restartAt] at hx
theorem Reach.batches (h : Reach Γ C cap E T st) : Batches C st := by
  induction h with
  | start x => exact ⟨by simp [State.start], fun ⟨_, h, _⟩ => by simp [State.start] at h⟩
  | step _ n _ ih => exact ih.step n
theorem Reach.items (h : Reach Γ C cap E T st) (j : Fin Γ.N) : Items st j := by
  induction h with
  | start x => constructor <;> simp [State.start]
  | step _ n _ ih => exact ih.step n
end ExactSeeds.Proof
