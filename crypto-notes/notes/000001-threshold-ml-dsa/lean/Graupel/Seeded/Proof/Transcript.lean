import Graupel.Seeded.Proof.Points
/-! # One transcript, and one hidden piece -/
noncomputable section
namespace Graupel.Seeded
open Classical Finset Matrix Polynomial Scheme
variable {N e f n : ℕ} {S : Scheme N e f} {m m' : S.Messages} {G : (z : S.Claim) → Option (S.Forms z)}
  {covers : Fin N → Fin N → S.Act → Fin N × Fin N × S.Act} {t t' : S.Values} {past : List S.Event}

theorem mem_corrupted {i : Fin N} : i ∈ corrupted past ↔ Event.corrupt i ∈ past := by simp [corrupted]

theorem corrupted_tail (x : S.Event) : corrupted past ⊆ corrupted (x :: past) := fun _ hi =>
  mem_corrupted.2 (List.mem_cons_of_mem _ (mem_corrupted.1 hi))

/-- A tag that names its sender holds only if the sender is corrupt or has acted so. -/
theorem Scheme.Holds.acted {i j : Fin N} {x : S.Act} (h : Holds named past i j x) (hi : i ∉ corrupted past) :
    Event.act i x ∈ past := by
  rcases h with h | ⟨a, r, x', -, h1, h2⟩
  · exact absurd (mem_corrupted.2 h) hi
  · cases h1
    exact h2

theorem Scheme.Computes.true (hm : Reads m) (hp : ∀ x ∈ past, x.True m t) {i s} {F : S.Map s n} {y}
    (h : Computes m past i s F y) : y = F *ᵥ point m s i t := by
  obtain ⟨D, u, hr, hD, rfl⟩ := h
  rw [hm.point hr (t' := t) fun k hk => ?_]
  have := hp _ (hD k hk)
  simpa [Event.True] using this.symm

theorem oneTranscript : OneTranscript := by
  intro N e f S m G t run hm ht hG hrun
  induction hrun with
  | start => intro _ x hx; cases hx
  | corrupt i _ ih =>
    intro hc x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · trivial
    · exact ih ((card_le_card (corrupted_tail _)).trans hc) x hx
  | send _ h ih =>
    intro hc x hx
    have ih := ih ((card_le_card (corrupted_tail _)).trans hc)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.true hm ih
    · exact ih x hx
  | @decode past j s n F c D _ hdeg hD hfit ih =>
    intro hc x hx
    have hc := (card_le_card (corrupted_tail _)).trans hc
    have ih := ih hc
    rcases List.mem_cons.1 hx with rfl | hx
    · have hcard : e + 1 ≤ #(D \ corrupted past) := by
        have := le_card_sdiff (corrupted past) D
        omega
      have hpt : ∀ i ∈ D \ corrupted past, valueAt c (place i) = valueAt (curve m s F t) (place i) := fun i hi => by
        rw [curve_place]
        have h := hfit i (mem_sdiff.1 hi).1
        split_ifs at h with hij
        · rw [hij]; exact h.true hm ih
        · exact ih _ (h.acted (mem_sdiff.1 hi).2)
      have : c = curve m s F t := funext fun a =>
        (S.large s).eq_of_places (hdeg a) (curve_natDegree m s F t a) _ hcard fun i hi => congrFun (hpt i hi) a
      show valueAt c 0 = F *ᵥ t s
      rw [this, curve_zero, ← ht s]
    · exact ih x hx
  | check z _ hF h ih =>
    intro hc x hx
    have ih := ih ((card_le_card (corrupted_tail _)).trans hc)
    rcases List.mem_cons.1 hx with rfl | hx
    · show z.value = 1 *ᵥ t z.s
      rw [one_mulVec]
      exact hG z _ hF (ih _ h)
    · exact ih x hx
  | @gather past j s v D _ hD hfit ih =>
    intro hc x hx
    have hc := (card_le_card (corrupted_tail _)).trans hc
    have ih := ih hc
    rcases List.mem_cons.1 hx with rfl | hx
    · show v = 1 *ᵥ t s
      rw [one_mulVec, ← sub_eq_zero]
      refine S.code s _ (D \ corrupted past) ?_ fun i hi => ?_
      · have := le_card_sdiff (corrupted past) D
        omega
      · have : S.slice s i *ᵥ v = S.slice s i *ᵥ t s := ih _ ((hfit i (mem_sdiff.1 hi).1).acted (mem_sdiff.1 hi).2)
        rw [mulVec_sub, this, sub_self]
    · exact ih x hx

theorem Scheme.Opened.cons {B s} (x : S.Event) (h : Opened B past s) : Opened B (x :: past) s := by
  obtain ⟨i, hi, n, F, y, h⟩ := h
  exact ⟨i, hi, n, F, y, List.mem_cons_of_mem _ h⟩

theorem Scheme.Run.tail {x : S.Event} (h : Run m G covers (x :: past)) : Run m G covers past := by
  cases h <;> assumption

/-- Among `T` fitting points one comes from another party outside `B`. -/
theorem opened_of_fit {B : Finset (Fin N)} (hB : B ∈ S.sets) (hf : 1 ≤ f) (hc : corrupted past ⊆ B) {j s} {F : S.Map s n}
    {y : Fin N → S.Vec s n} {P : Prop} {D : Finset (Fin N)} (hD : #D = e + f + 1)
    (hfit : ∀ i ∈ D, if i = j then P else Holds named past i j (.send s F (y i))) : Opened B past s := by
  have : #(insert j B) < #D := by
    have := card_insert_le j B
    have := S.small B hB
    omega
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card this
  rw [mem_insert, not_or] at hn
  have h := hfit i hi
  rw [if_neg hn.1] at h
  exact ⟨i, hn.2, _, F, _, h.acted fun h' => hn.2 (hc h')⟩

/-- Every value that a run has taken is opened in that run, and the newest one before it is taken. -/
theorem taken_opened {B : Finset (Fin N)} (hB : B ∈ S.sets) (hf : 1 ≤ f) (hN : e + f + 1 ≤ N) {run : List S.Event}
    (hrun : Run m G named run) : corrupted run ⊆ B → ∀ j s n (F : S.Map s n) y,
      (Event.act j (.take s F y) ∈ run → Opened B run s) ∧
      ∀ past, run = Event.act j (.take s F y) :: past → Opened B past s := by
  have step : ∀ {past : List S.Event} {x : S.Event},
      (∀ j s n (F : S.Map s n) y, Event.act j (.take s F y) ∈ past → Opened B past s) →
      (∀ j s n (F : S.Map s n) y, x = Event.act j (.take s F y) → Opened B past s) →
      ∀ j s n (F : S.Map s n) y, (Event.act j (.take s F y) ∈ x :: past → Opened B (x :: past) s) ∧
        ∀ past', x :: past = Event.act j (.take s F y) :: past' → Opened B past' s := by
    intro past x ih hx j s n F y
    refine ⟨fun h => ?_, fun past' h => ?_⟩
    · rcases List.mem_cons.1 h with h | h
      · exact (hx j s n F y h.symm).cons _
      · exact (ih j s n F y h).cons _
    · obtain ⟨h1, rfl⟩ := List.cons.inj h
      exact hx j s n F y h1
  induction hrun with
  | start => intro _ j s n F y; exact ⟨fun h => (nomatch h), fun _ h => nomatch h⟩
  | corrupt i _ ih =>
    exact fun hc => step (fun j s n F y => (ih ((corrupted_tail _).trans hc) j s n F y).1) fun _ _ _ _ _ h => nomatch h
  | send _ _ ih =>
    exact fun hc => step (fun j s n F y => (ih ((corrupted_tail _).trans hc) j s n F y).1) fun _ _ _ _ _ h => nomatch h
  | decode c D _ _ hD hfit ih =>
    intro hc
    have hc := (corrupted_tail _).trans hc
    refine step (fun j s n F y => (ih hc j s n F y).1) fun _ _ _ _ _ h => ?_
    cases h
    exact opened_of_fit hB hf hc hD hfit
  | check z _ _ h' ih =>
    intro hc
    have hc := (corrupted_tail _).trans hc
    refine step (fun j s n F y => (ih hc j s n F y).1) fun _ _ _ _ _ h => ?_
    cases h
    exact (ih hc _ _ _ _ _).1 h'
  | gather v D _ hD hfit ih =>
    intro hc
    have hc := (corrupted_tail _).trans hc
    refine step (fun j s n F y => (ih hc j s n F y).1) fun _ _ _ _ _ h => ?_
    cases h
    have : #B < #D := by
      have := S.small B hB
      omega
    obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card this
    exact (ih hc _ _ _ _ _).1 ((hfit i hi).acted fun h' => hn (hc h'))

theorem takenIsOpened : TakenIsOpened := fun _ _ _ _ _ _ _ hB hf hN past j s n F y hrun hc =>
  (taken_opened hB hf hN hrun (fun i hi => by
    rcases List.mem_cons.1 (mem_corrupted.1 hi) with h | h
    · cases h
    · exact hc (mem_corrupted.2 h)) j s n F y).2 past rfl

theorem hiddenPiece : HiddenPiece := by
  intro N e f S m m' G t t' run B hB hf hN hm hm' ht ht' hoff hopen hc htrue hrun
  -- A party that computes a point under m computes the same point under m', and the values that it used are true for both.
  have move : ∀ past : List S.Event, Run m G named past → corrupted past ⊆ B → (∀ x ∈ past, x.True m t) →
      (∀ s, Opened B past s → t' s = t s) → ∀ i s n (F : S.Map s n) y, Computes m past i s F y →
      (i ∉ B → m' s B t' = m s B t) → Computes m' past i s F y ∧ (i ∉ B → t' s = t s) := by
    rintro past hp hc htrue hsame i s n F y ⟨D, u, hr, hD, rfl⟩ hB'
    have h1 : ∀ k ∈ D, t k = u k := fun k hk => by
      have := htrue _ (hD k hk)
      simpa [Event.True] using this.symm
    have h2 : ∀ k ∈ D, t' k = u k := fun k hk => by
      rw [hsame k ((taken_opened hB hf hN hp hc _ _ _ _ _).1 (hD k hk)), h1 k hk]
    refine ⟨⟨D, u, hr, hD, congrArg _ (sum_congr rfl fun B' hB'' => ?_)⟩, fun hi => ?_⟩
    · by_cases h : B' = B
      · subst h
        rw [← hm' s D u t' hr h2, ← hm s D u t hr h1, hB' (mem_filter.1 hB'').2]
      · rw [hoff s B' h]
    · rw [ht s, ht' s]
      refine sum_congr rfl fun B' _ => ?_
      by_cases h : B' = B
      · subst h; exact hB' hi
      · rw [hm' s D u t' hr h2, hm s D u t hr h1, hoff s B' h]
  have keep : ∀ {past : List S.Event} {x : S.Event}, (∀ s, Opened B past s → t' s = t s) →
      (∀ i s n (F : S.Map s n) y, x = .act i (.send s F y) → i ∉ B → t' s = t s) →
      ∀ s, Opened B (x :: past) s → t' s = t s := by
    rintro past x ih hx s ⟨i, hi, n, F, y, h⟩
    rcases List.mem_cons.1 h with h | h
    · exact hx i s n F y h.symm hi
    · exact ih s ⟨i, hi, n, F, y, h⟩
  suffices h : Run m' G named run ∧ ∀ s, Opened B run s → t' s = t s from h.1
  induction hrun with
  | start => exact ⟨.start, fun s ⟨_, _, _, _, _, h⟩ => nomatch h⟩
  | corrupt i _ ih =>
    have ih := ih (fun s h => hopen s (h.cons _)) ((corrupted_tail _).trans hc) fun x hx => htrue x (List.mem_cons_of_mem _ hx)
    exact ⟨ih.1.corrupt i, keep ih.2 fun _ _ _ _ _ h => nomatch h⟩
  | @send past i s n F y hp h ih =>
    have hc := (corrupted_tail _).trans hc
    have hcard := fun x hx => htrue x (List.mem_cons_of_mem _ hx)
    have ih := ih (fun s h => hopen s (h.cons _)) hc hcard
    have := move past hp hc hcard ih.2 i s n F y h fun hi => hopen s ⟨i, hi, n, F, y, List.mem_cons_self⟩
    refine ⟨ih.1.send this.1, keep ih.2 fun _ _ _ _ _ h => ?_⟩
    cases h
    exact this.2
  | @decode past j s n F c D hp hdeg hD hfit ih =>
    have hc := (corrupted_tail _).trans hc
    have hcard := fun x hx => htrue x (List.mem_cons_of_mem _ hx)
    have ih := ih (fun s h => hopen s (h.cons _)) hc hcard
    refine ⟨ih.1.decode c D hdeg hD fun i hi => ?_, keep ih.2 fun _ _ _ _ _ h => nomatch h⟩
    have h := hfit i hi
    split_ifs at h ⊢ with hij
    · exact (move past hp hc hcard ih.2 j s n F _ h fun _ => hopen s ((opened_of_fit hB hf hc hD hfit).cons _)).1
    · exact h
  | check z _ hF h ih =>
    have ih := ih (fun s h => hopen s (h.cons _)) ((corrupted_tail _).trans hc) fun x hx => htrue x (List.mem_cons_of_mem _ hx)
    exact ⟨ih.1.check z hF h, keep ih.2 fun _ _ _ _ _ h => nomatch h⟩
  | gather v D _ hD hfit ih =>
    have ih := ih (fun s h => hopen s (h.cons _)) ((corrupted_tail _).trans hc) fun x hx => htrue x (List.mem_cons_of_mem _ hx)
    exact ⟨ih.1.gather v D hD hfit, keep ih.2 fun _ _ _ _ _ h => nomatch h⟩

theorem gateIsTrue : GateIsTrue := by
  intro N e f S m G t run hrun
  induction hrun with
  | start => intro _ i s n F y h; cases h
  | send _ h ih =>
    intro htrue i s n F y hx
    have htrue := fun x hx => htrue x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      obtain ⟨D, u, hr, hD, -⟩ := h
      exact ⟨D, S.reads _ D u t hr fun k hk => by simpa [Event.True] using (htrue _ (hD k hk)).symm⟩
    · exact ih htrue i s n F y hx
  | corrupt _ _ ih | decode _ _ _ _ _ _ ih | check _ _ _ _ ih | gather _ _ _ _ _ ih =>
    intro htrue i s n F y hx
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
    · exact ih (fun x hx => htrue x (List.mem_cons_of_mem _ hx)) i s n F y hx

theorem quorum : Quorum := by
  intro N e f S m G run hf hrun
  let behind : List S.Event → S.Step → Finset (Fin N) := fun run s => {i | .corrupt i ∈ run ∨
    ∃ (n : ℕ) (F : S.Map s n) (y : S.Vec s n), .act i (.send s F y) ∈ run ∨ .act i (.take s F y) ∈ run}
  have grow : ∀ (x : S.Event) past s, #(behind past s) ≤ #(behind (x :: past) s) := fun x past s =>
    card_le_card fun i hi => by
      simp only [behind, mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.imp (List.mem_cons_of_mem _) fun ⟨n, F, y, h⟩ =>
        ⟨n, F, y, h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
  change _ → ∀ j s n (F : S.Map s n) y, _ → _ ≤ #(behind run s)
  induction hrun with
  | start => intro _ j s n F y h; cases h
  | corrupt _ _ ih | send _ _ ih =>
    intro hc j s n F y hx
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
    · exact (ih ((card_le_card (corrupted_tail _)).trans hc) j s n F y hx).trans (grow _ _ _)
  | decode c D _ _ hD hfit ih =>
    intro hc j s n F y hx
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      rw [← hD]
      refine card_le_card fun i hi => ?_
      have h := hfit i hi
      simp only [behind, mem_filter, mem_univ, true_and]
      split_ifs at h with hij
      · subst hij
        exact .inr ⟨_, _, _, .inr List.mem_cons_self⟩
      · exact (Classical.em _).imp (fun hi => List.mem_cons_of_mem _ (mem_corrupted.1 hi))
          fun hi => ⟨_, _, _, .inl (List.mem_cons_of_mem _ (h.acted hi))⟩
    · exact (ih ((card_le_card (corrupted_tail _)).trans hc) j s n F y hx).trans (grow _ _ _)
  | check z _ _ h ih =>
    intro hc j s n F y hx
    have hc := (card_le_card (corrupted_tail _)).trans hc
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      exact (ih hc _ _ _ _ _ h).trans (grow _ _ _)
    · exact (ih hc j s n F y hx).trans (grow _ _ _)
  | @gather past _ _ v D _ hD hfit ih =>
    intro hc j s n F y hx
    have hc := (card_le_card (corrupted_tail _)).trans hc
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card (show #(corrupted past) < #D by omega)
      exact (ih hc _ _ _ _ _ ((hfit i hi).acted hn)).trans (grow _ _ _)
    · exact (ih hc j s n F y hx).trans (grow _ _ _)
end Graupel.Seeded
