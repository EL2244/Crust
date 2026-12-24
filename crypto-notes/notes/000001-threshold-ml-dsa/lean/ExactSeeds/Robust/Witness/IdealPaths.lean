import ExactSeeds.Robust.Witness.IdealDrive
/-! # Whole stretches of a run on the values 0 -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
namespace Drive
variable {Γ : Profile} {K : Knobs} {C : Finset (Fin Γ.N)} {k : ℕ} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ}
  {st z : State Γ Unit} {i : Fin Γ.N} {O P : Finset (Fin Γ.N)} {m : Bytes} {a : ℕ} {r : Request Γ} {v : List Reply}
  {p₀ : Fin Γ.N → Local Γ} {s : Lock} {more : List (Refusal Γ)}

theorem refuses_zero {e} : ¬ r.Refuses e v (.marks 0) a := by
  unfold Request.Refuses; split <;> simp_all
  rename_i h; cases h; simp
theorem refuses_none {e x} (h : x = .tick ∨ x = .pass ∨ (∃ w, x = .tops w) ∨ ∃ y, x = .shifts y) : ¬ r.Refuses e v x a := by
  unfold Request.Refuses; split <;> simp_all
/-- The parties of `P` start and send their last Mark. -/
theorem upToMark (h : Good K C k E st) (hP : ∀ j ∈ P, j ∉ C ∧ j ∈ O ∧ Can K m a (st.party j)) (big : K.online ≤ #O)
    (ad : Γ.admits m) : ∃ z, Then K C k E st P (fun j => Ran (st.party j) (one O m a) (zeros.take 4) true .held []) z := by
  have c j hj := (hP j hj).1
  obtain ⟨z, t⟩ := allStart h hP big ad
  obtain ⟨z, t⟩ := t.take c (x := .tops 0) (t := .shift false) (by simp) rfl (refuses_none (by simp))
  obtain ⟨z, t⟩ := t.take c (x := .shifts 0) (t := .mark false) (by simp) rfl (refuses_none (by simp))
  obtain ⟨z, t⟩ := t.take c (x := .marks 0) (by simp) step_three refuses_zero
  exact t.take c (x := .shifts 0) (by simp) step_four (refuses_none (by simp))
/-- They go on to the commit of check 1. -/
theorem upToCommit (h : Good K C k E st) (hP : ∀ j ∈ P, j ∉ C ∧ j ∈ O ∧ Can K m a (st.party j)) (big : K.online ≤ #O)
    (ad : Γ.admits m) : ∃ z, Then K C k E st P (fun j => Ran (st.party j) (one O m a) (toCommit (one O m a)) true .held []) z := by
  have c j hj := (hP j hj).1
  obtain ⟨z, t⟩ := upToMark h hP big ad
  cases e : (one O m a).short
  · obtain ⟨z, t⟩ := t.take c (x := .marks 0) (t := .levels 0 0) (by simp)
      ((step_tail []).trans (by simp [Request.tail, e]; simp [one])) refuses_zero
    obtain ⟨z, t⟩ := t.take c (x := .tick) (t := .commit .first 0 0) (by simp)
      ((step_tail [.tick]).trans (by simp [Request.tail, e]; simp [one])) (refuses_none (by simp))
    exact ⟨z, by simpa [toCommit, e, goesOn, Lock.after] using t⟩
  · exact ⟨z, by simpa [toCommit, e] using t⟩
/-- They reveal. -/
theorem Then.reveal (t : Then K C k E st P (fun j => Ran (p₀ j) (one O m a) (toCommit (one O m a)) true s more) z)
    (c : ∀ j ∈ P, j ∉ C) : ∃ z', Then K C k E st P
      (fun j => Ran (p₀ j) (one O m a) (toReveal (one O m a)) true (if K.late then s else .spent) more) z' := by
  obtain ⟨z', t⟩ := t.take c (x := if (one O m a).short then .marks 0 else .tick) (by split <;> simp) step_reveal
    (by split; exacts [refuses_zero, refuses_none (by simp)])
  refine ⟨z', ?_⟩
  cases e : (one O m a).short <;> simpa [toReveal, e, goesOn, Lock.after] using t
/-- The four places up to the last Mark have run with no error, and have shown 0. -/
def Shown (st : State Γ Unit) (r : Request Γ) : Prop := ∀ u, ∀ n < 5, Row st r (zeros ++ u) 0 0 n
theorem Shown.grow (h : Shown st r) (g : Grow st z) : Shown z r := fun u n l => g.row (h u n l)
theorem looked (h : Good K C k E st) (big : K.online ≤ #O) (l : a < k) (c : Sent C st (one O m a) (zeros.take 4)) :
    ∃ z, Good K C k E z ∧ Grow st z ∧ z.party = st.party ∧ Shown z (one O m a) := by
  have ml (n) (q : n ≤ 4) : K.MayLook C st (one O m a) (zeros.take n) 0 :=
    ⟨big, fun j o e => (c j o e).imp fun _ y => ⟨y.1, y.2.1, (List.take_prefix_take_left q).trans y.2.2⟩, Nat.one_pos, _, h.owner a l⟩
  have w := h.walk.step (.shift _ _ 0 false 0 0 (ml 1 (by omega)) ⟨_, rfl⟩)
  have w := w.step (.mark _ _ 0 false 0 (ml 2 (by omega)) ⟨_, _, rfl⟩ (by simp))
  have w := w.step (.shift _ _ 0 true 0 0 (ml 3 (by omega)) ⟨_, _, _, rfl, rfl, _, .head _⟩)
  have w := w.step (.mark _ _ 0 true 0 (ml 4 le_rfl) ⟨_, _, _, _, rfl, rfl⟩ (by simp))
  refine ⟨_, ⟨w, h.prep, h.owner, fun b t => ?_⟩, ⟨fun x e => by simp [e], fun _ _ _ => id, fun b t e => ?_, fun _ _ => id⟩, rfl,
    fun u n q => ?_⟩
  · by_cases e : b = (one O m a).name 0
    · cases t <;> simp [e, h.clean]
    · simp [e, h.clean]
  · by_cases e' : b = (one O m a).name 0
    · cases t <;> simp [e', h.clean]
    · simp [e', e]
  · interval_cases n <;> simp [Row, zeros, h.clean] <;> rfl
theorem Shown.first (h : Shown st (one O m a)) :
    MayPass univ st (one O m a) (toReveal (one O m a)) (if (one O m a).short then .early else .first) 0 0 := by
  refine ⟨fun j _ e => (e (mem_univ j)).elim, ?_⟩
  cases e : (one O m a).short
  · simpa [toReveal, toCommit, e, zeros] using h [.tick, .tick]
  · have := h [] 4 (by omega)
    exact ⟨fun n l => by simpa [toReveal, toCommit, e, zeros] using h [] n (by omega), 0,
      by simpa [toReveal, toCommit, e, zeros, Row] using this⟩
/-- Check 1 passes for the parties of `P`, and Low shows `V`. -/
theorem passes (h : Good K C k E st) (c : ∀ j ∈ P, j ∉ C)
    (R : ∀ j ∈ P, Ran (p₀ j) (one O m a) (toReveal (one O m a)) true s more (st.party j)) (w : Shown st (one O m a))
    (t : Sent C st (one O m a) (if K.commit then toCommit (one O m a) else toReveal (one O m a))) (V : Vec 6 Fq) :
    ∃ z, Then K C k E st P (fun j => Ran (p₀ j) (one O m a) (toLow (one O m a)) true (if K.late then .spent else s) more) z ∧
      (P.Nonempty → (one O m a, toLow (one O m a), 0, .residues V) ∈ z.seen) := by
  obtain ⟨z, q, e⟩ := allTake (x := .pass) h c R (fun c' b g e _ => by
    cases step_reveal.symm.trans e
    exact ⟨by simpa only [toReveal, List.dropLast_concat] using t, w.first⟩) step_low
    (.inr ⟨0, V, rfl, .inl ⟨0, step_low⟩⟩)
  rw [show refusals E (one O m a) _ .pass = [] by simpa [refusals, one, List.range_succ] using refuses_none (by simp)] at q
  exact ⟨z, q, fun n => e n _ (.head _)⟩
theorem sent_of {live} (R : ∀ j ∈ O \ C, Ran (p₀ j) (one O m a) v live s more (st.party j)) {u} (h : u <+: v) :
    Sent C st (one O m a) u := fun j o e => (R j (mem_sdiff.2 ⟨o, e⟩)).sent h
theorem mark_commit : zeros.take 4 <+: toCommit r := List.prefix_append ..
theorem commit_reveal : toCommit r <+: toReveal r := List.prefix_append ..
/-- All honest online parties run from the start to their reveal in check 1, and the places run. -/
theorem upToReveal (h : Good K C k E st) (hP : ∀ j ∈ O \ C, Can K m a (st.party j)) (big : K.online ≤ #O) (ad : Γ.admits m)
    (l : a < k) : ∃ z, Then K C k E st (O \ C) (fun j => Ran (st.party j) (one O m a) (toReveal (one O m a)) true
      (if K.late then .held else .spent) []) z ∧ Shown z (one O m a) := by
  obtain ⟨z, t⟩ := upToCommit h (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1, hP j hj⟩) big ad
  obtain ⟨z, t⟩ := t.reveal fun j hj => (mem_sdiff.1 hj).2
  obtain ⟨z', g, w, e, q⟩ := looked t.good big l (sent_of t.inside (mark_commit.trans commit_reveal))
  exact ⟨z', ⟨g, t.grow.trans w, e ▸ t.inside, e ▸ t.outside⟩, q⟩
/-- All honest online parties run from the start to Low. -/
theorem upToLow (h : Good K C k E st) (hP : ∀ j ∈ O \ C, Can K m a (st.party j)) (big : K.online ≤ #O) (ad : Γ.admits m)
    (l : a < k) (V : Vec 6 Fq) : ∃ z, Then K C k E st (O \ C) (fun j => Ran (st.party j) (one O m a) (toLow (one O m a)) true
      .spent []) z ∧ Shown z (one O m a) ∧ ((O \ C).Nonempty → (one O m a, toLow (one O m a), 0, .residues V) ∈ z.seen) := by
  obtain ⟨z, t, w⟩ := upToReveal h hP big ad l
  obtain ⟨z', t', e⟩ := passes t.good (fun j hj => (mem_sdiff.1 hj).2) t.inside w
    (sent_of t.inside (by split; exacts [commit_reveal, List.prefix_rfl])) V
  exact ⟨z', t.trans (by cases q : K.late <;> simpa [q] using t'), w.grow t'.grow, e⟩
/-- The view on which a party enters the round of Release, after the value `V` of Low. -/
def toRelease (r : Request Γ) (V : Vec 6 Fq) : List Reply := toLow r ++ [.low V] ++ [.tick] ++ [.pass]
/-- All honest online parties run from the start to Release, on a value of Low at which the count is decided. -/
theorem upToRelease (h : Good K C k E st) (hP : ∀ j ∈ O \ C, Can K m a (st.party j)) (big : K.online ≤ #O) (ad : Γ.admits m)
    (l : a < k) (ne : (O \ C).Nonempty) {V : Vec 6 Fq} (o : ¬ Shut Γ.setting.B 0 (E (one O m a) (some (.tops 0)) 0) (lift V))
    (d : Decided Γ.setting.B 0 (E (one O m a) (some (.tops 0)) 0) (lift V)) :
    ∃ z, Then K C k E st (O \ C) (fun j => Ran (st.party j) (one O m a) (toRelease (one O m a) V) false .spent []) z ∧
      stepAt E (one O m a) (toRelease (one O m a) V) = .release 0 := by
  have c j (hj : j ∈ O \ C) := (mem_sdiff.1 hj).2
  obtain ⟨e₁, e₂, e₃⟩ := step_after o d
  obtain ⟨z, t, w, y⟩ := upToLow h hP big ad l V
  have g := t.grow
  obtain ⟨z₁, t₁⟩ := (show Then K C k E z _ _ z from ⟨t.good, .rfl, t.inside, fun _ _ => rfl⟩).take c (x := .low V) (by simp) e₁ (by
    unfold Request.Refuses; rw [step_snoc, step_low]; exact fun q => q.2 e₁)
  obtain ⟨z₂, t₂⟩ := t₁.take c (x := .tick) (by simp) e₂ (refuses_none (by simp))
  obtain ⟨z₃, t₃, -⟩ := allTake (x := .pass) t₂.good c t₂.inside (fun c' b g e _ => by
    cases e₂.symm.trans e
    refine ⟨sent_of t₂.inside (by split; exacts [List.dropLast_prefix _, List.prefix_rfl]), fun j _ e => (e (mem_univ j)).elim,
      by simpa [Row] using t₂.grow.seen _ (y ne), fun q => ?_⟩
    simpa [toLow, toReveal, toCommit, q, zeros] using (w.grow t₂.grow) [.pass, .low V, .tick] 4 (by omega)) e₃ (.inl rfl)
  rw [show refusals E (one O m a) _ .pass = [] by simpa [refusals, one, List.range_succ] using refuses_none (by simp)] at t₃
  exact ⟨z₃, t.trans (t₂.trans t₃), e₃⟩
/-- A value of Low in the middle of its range decides the count, if the shifts of the hints are short. -/
theorem middle_decides {B : ℤ} (hB : 0 ≤ B ∧ B ≤ 61184) {e : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 200704) :
    ¬ Shut B 0 e (lift fun _ => 261888) ∧ Decided B 0 e (lift fun _ => 261888) := by
  have v k : lift (fun _ => 261888) k = 261888 := by unfold lift; rfl
  have n k : ¬ Hints 0 (e k) (lowEnd B 261888) ∧ ¬ Hints 0 (e k) (highEnd 261888) := by
    have := abs_le.1 (he k)
    simp only [Hints, lowEnd, highEnd, G, if_true]; omega
  have s : sure B 0 e (lift fun _ => 261888) = ∅ := by simp [sure, v, n]
  have d : doubt B 0 e (lift fun _ => 261888) = ∅ := by simp [doubt, v, n, Xor]
  exact ⟨by simp only [Shut, s, v, G]; simp; omega, by simp [Decided, s, d]⟩
/-- A party that has entered the round of Low reads the gate for the attempt. -/
theorem readsGate {H pk} (hi : i ∉ C) (h : HasSent st i (one O m a) (toLow (one O m a))) : ReadsGate H C pk st (0, a) (0, 0) :=
  let ⟨x, hx, e, q⟩ := h
  ⟨i, hi, x, hx, _, _, 0, 0, q, challenges_eq pk (fun _ => rfl) .., by rw [e]; exact step_low (E := hintOf H pk),
    by rw [e]; rfl, by rw [e]; rfl⟩
end Drive
end ExactSeeds.Robust.Witness
