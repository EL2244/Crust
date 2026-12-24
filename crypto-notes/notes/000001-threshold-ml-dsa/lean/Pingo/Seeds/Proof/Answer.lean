import Pingo.Seeds.Proof.AnswerReal
import Pingo.Seeds.Proof.Lock
import Pingo.Seeds.Proof.Responses

/-! # Step 9: from the simulator of keys to the simulator of responses

Behind the simulator of keys, a guess passes only at a key that was drawn, and then all honest signers have answered. So
the lock may be asked from the game on responses. -/
noncomputable section
namespace Pingo.Seeds.Proof.Answer
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Answer
open scoped ENNReal

variable {V F Γ α : Type} {T f : ℕ} [Field F] [Fintype F] [AddCommGroup Γ] {π : Places T F}

/-- Step 9 with the simulator of keys inside, in front of the game on responses. -/
def back (G : Table V T F Γ) : (x : Call V π f Γ) → Record V π f Γ × Lock.Book (V × Fin T) T F →
    Prog (Responses.Call V T Γ) (fun _ => Option Γ) (x.Reply × Record V π f Γ × Lock.Book (V × Fin T) T F)
  | .name v s, u =>
      if u.1.view v = none then .draw (lawWith Lock.simulate (names v s s.crew.keepers.toList) u.2) fun p =>
        .ask (.name v s.crew) fun _ => .ret ((), named u.1 v s, p.2)
      else .ret ((), u)
  | .answer v j y, u => (u.1.view v).elim (.ret (none, u)) fun s =>
      if j ∉ s.crew.corrupt ∧ j ∉ u.1.sent v then
        .draw (lawWith Lock.simulate (parts π f v j s.crew.keepers.toList) u.2) fun p =>
          .ask (.respond v j y) fun a => .ret (some (p.1, a.getD 0), sentBy u.1 v j, p.2)
      else .ret (none, u)
  | .lock v i x, u => (u.1.view v).elim (.ret (none, u)) fun s =>
      if i ∈ s.crew.locked ∧ u.2.keys (v, i) = some x then .ask (.lock v i) fun a => .ret (a, u)
      else .ret (some (G v i x), u)

/-- The record of the game on responses that belongs to a record of step 9. -/
def crewOf (r : Record V π f Γ) : Responses.Record V T Γ :=
  ⟨fun v => (r.view v).map (·.crew), fun v => (r.view v).elim ∅ fun s => r.sent v ∩ s.crew.active⟩

structure Tied (r : Record V π f Γ) (b : Lock.Book (V × Fin T) T F) : Prop where
  fresh : Fresh r
  unnamed : ∀ v i, r.view v = none → b.scene (v, i) = none ∧ b.keys (v, i) = none
  parts : ∀ v i l, b.parts (v, i) l ≠ none → l ∈ r.sent v
  honest : ∀ v s, r.view v = some s → ∀ i p, b.scene (v, i) = some p → p.honest = s.crew.corruptᶜ
  keys : ∀ v s, r.view v = some s → ∀ i ∉ s.crew.corrupt, b.keys (v, i) ≠ none → s.crew.corruptᶜ ⊆ r.sent v

variable {r : Record V π f Γ} {b : Lock.Book (V × Fin T) T F} {v : V} {s : View π f Γ} {j : Fin T}

omit [Fintype F] [AddCommGroup Γ] in
lemma Tied.named (h : Tied r b) (hv : r.view v = none) (s : View π f Γ) : Tied (named r v s) b := by
  refine ⟨h.fresh.named v s, fun v' i e => h.unnamed v' i ?_, h.parts, fun v' s' e i p m => ?_, fun v' s' e i c m => ?_⟩
  all_goals by_cases q : v' = v
  · exact q ▸ hv
  · exact (update_of_ne q _ _).symm.trans e
  · simp [q, (h.unnamed v i hv).1] at m
  · exact h.honest v' s' ((update_of_ne q _ _).symm.trans e) i p m
  · simp [q, (h.unnamed v i hv).2] at m
  · exact h.keys v' s' ((update_of_ne q _ _).symm.trans e) i c m

omit [Fintype F] [AddCommGroup Γ] in
lemma Tied.sentBy (h : Tied r b) (hs : r.view v = some s) (j : Fin T) : Tied (sentBy r v j) b := by
  have sub : ∀ v', r.sent v' ⊆ (Answer.sentBy r v j).sent v' := fun v' => by
    by_cases q : v' = v
    · simp [q, Answer.sentBy]
    · simp [q, Answer.sentBy]
  exact ⟨h.fresh.sentBy hs j, h.unnamed, fun v' i l m => sub v' (h.parts v' i l m), h.honest,
    fun v' s' e i c m => (h.keys v' s' e i c m).trans (sub v')⟩

omit [AddCommGroup Γ] in
lemma Tied.names (hs : r.view v = some s) (l : List (Fin T)) : ∀ b, Tied r b →
    ∀ u ∈ (lawWith Lock.simulate (names v s l) b).support, Tied r u.2 := by
  induction l with
  | nil => intro b h u hu; rwa [(PMF.mem_support_pure_iff _ _).1 hu]
  | cons i l ih =>
    intro b h u hu
    rw [Answer.names, lawWith, Lock.simulate, PMF.pure_bind] at hu
    refine ih _ ?_ u hu
    by_cases c : b.scene (v, i) = none
    swap
    · rwa [if_neg c]
    rw [if_pos c]
    refine ⟨h.fresh, fun v' i' e => ?_, h.parts, fun v' s' e i' p m => ?_, fun v' s' e i' k m => ?_⟩
    · have : v' ≠ v := by
        rintro rfl
        exact Option.some_ne_none _ (hs.symm.trans e)
      simpa [this] using h.unnamed v' i' e
    · by_cases q : (v', i') = (v, i)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
        obtain rfl := Option.some.inj (hs.symm.trans e)
        simp only [update_self, Option.some.injEq] at m
        exact m ▸ rfl
      · exact h.honest v' s' e i' p (by simpa only [update_apply, if_neg q] using m)
    · by_cases q : (v', i') = (v, i)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
        obtain rfl := Option.some.inj (hs.symm.trans e)
        simp [View.scene, k] at m
      · exact h.keys v' s' e i' k (by simpa only [update_apply, if_neg q] using m)

omit [Fintype F] [AddCommGroup Γ] in
lemma Tied.noted (h : Tied r b) (hj : j ∈ r.sent v) (i : Fin T) (a : F) : Tied r (b.noted (v, i) j a) :=
  ⟨h.fresh, h.unnamed, fun v' i' l m => by
    rw [noted_parts] at m
    split_ifs at m with c
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := c
      exact hj
    · exact h.parts v' i' l m, h.honest, h.keys⟩

omit [Fintype F] [AddCommGroup Γ] in
lemma Tied.keyed (h : Tied r b) (hs : r.view v = some s) (hall : s.crew.corruptᶜ ⊆ r.sent v) (i : Fin T) (x : F) :
    Tied r (b.keyed (v, i) x) := by
  refine ⟨h.fresh, fun v' i' e => ⟨(h.unnamed v' i' e).1, ?_⟩, h.parts, h.honest, fun v' s' e i' k m => ?_⟩
  · rw [keyed_keys, if_neg, (h.unnamed v' i' e).2]
    rintro ⟨rfl, rfl⟩
    exact Option.some_ne_none _ (hs.symm.trans e)
  · rw [keyed_keys] at m
    split_ifs at m with c
    · obtain ⟨rfl, rfl⟩ := c
      obtain rfl := Option.some.inj (hs.symm.trans e)
      exact hall
    · exact h.keys v' s' e i' k m

omit [AddCommGroup Γ] in
lemma Tied.part (h : Tied r b) (hs : r.view v = some s) (hj : j ∈ r.sent v) (i : Fin T) :
    ∀ u ∈ (Lock.simulate (π := π) (f := f) (.part (v, i) j) b).support, Tied r u.2 := by
  intro u hu
  cases hp : b.scene (v, i) with
  | none =>
    simp only [Lock.simulate, hp, Option.elim_none, PMF.mem_support_pure_iff] at hu
    rwa [hu]
  | some p =>
    simp only [Lock.simulate, hp, Option.elim_some] at hu
    split_ifs at hu with c₁ c₂ c₃
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      refine (h.keyed hs (fun l m => ?_) i x).noted hj i _
      by_cases q : l = j
      · exact q ▸ hj
      · exact h.parts v i l (c₂ l (h.honest v s hs i p hp ▸ m) q)
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact h.noted hj i _
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact h.noted hj i _
    · rwa [(PMF.mem_support_pure_iff _ _).1 hu]

omit [AddCommGroup Γ] in
lemma Tied.allParts (hs : r.view v = some s) (hj : j ∈ r.sent v) (l : List (Fin T)) : ∀ b, Tied r b →
    ∀ u ∈ (lawWith Lock.simulate (Answer.parts π f v j l) b).support, Tied r u.2 := by
  induction l with
  | nil => intro b h u hu; rwa [(PMF.mem_support_pure_iff _ _).1 hu]
  | cons i l ih =>
    intro b h u hu
    rw [Answer.parts, lawWith] at hu
    obtain ⟨w, hw, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    rw [law_bind] at hu
    obtain ⟨z, hz, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    rw [(PMF.mem_support_pure_iff _ _).1 hu]
    exact ih _ (h.part hs hj i w hw) z hz

lemma front_tied (m : Masks V T Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) (x : Call V π f Γ) (h : Tied r b) :
    ∀ u ∈ (under Lock.simulate (front m Λ G) x (r, b)).support, Tied u.2.1 u.2.2 := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  cases x with
  | name v s =>
    simp only [front] at hw
    split_ifs at hw with c
    · rw [law_bind] at hw
      obtain ⟨z, hz, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
      rw [(PMF.mem_support_pure_iff _ _).1 hw]
      exact Tied.names (update_self v (some s) r.view) _ b (h.named c s) z hz
    · rwa [(PMF.mem_support_pure_iff _ _).1 hw]
  | answer v j y =>
    cases hs : r.view v with
    | none =>
      simp only [front, hs, Option.elim_none] at hw
      rwa [(PMF.mem_support_pure_iff _ _).1 hw]
    | some s =>
      simp only [front, hs, Option.elim_some] at hw
      split_ifs at hw with c
      · rw [law_bind] at hw
        obtain ⟨z, hz, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
        rw [(PMF.mem_support_pure_iff _ _).1 hw]
        exact Tied.allParts (r := sentBy r v j) hs (by simp [sentBy]) _ b (h.sentBy hs j) z hz
      · rwa [(PMF.mem_support_pure_iff _ _).1 hw]
  | lock v i x =>
    cases hs : r.view v with
    | none =>
      simp only [front, hs, Option.elim_none] at hw
      rwa [(PMF.mem_support_pure_iff _ _).1 hw]
    | some s =>
      simp only [front, hs, Option.elim_some] at hw
      split_ifs at hw with c
      · simp only [lawWith, Lock.simulate, PMF.pure_bind] at hw
        rwa [(PMF.mem_support_pure_iff _ _).1 hw]
      · rwa [(PMF.mem_support_pure_iff _ _).1 hw]

lemma front_back (m : Masks V T Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) (x : Call V π f Γ) (h : Tied r b) :
    (under Lock.simulate (front m Λ G) x (r, b)).map (fun u => (u.1, u.2, crewOf u.2.1)) =
      under (fun x r => .pure (Responses.step (m, Λ) r x)) (back G) x ((r, b), crewOf r) := by
  simp only [under, PMF.map_comp]
  cases x with
  | name v s =>
    by_cases hv : r.view v = none
    · have e : crewOf (named r v s) = ⟨update (crewOf r).crew v (some s.crew), (crewOf r).sent⟩ := by
        simp only [crewOf, named, Responses.Record.mk.injEq]
        constructor <;> funext v' <;> by_cases q : v' = v <;> simp [q, hv, h.fresh v hv]
      have c : (crewOf r).crew v = none := by simp [crewOf, hv]
      simp only [front, back, if_pos hv, law_bind, lawWith, PMF.map_bind, PMF.pure_map, PMF.pure_bind, Responses.step,
        if_pos c, Function.comp_apply, e]
    · simp only [front, back, if_neg hv, lawWith, PMF.pure_map, Function.comp_apply]
  | answer v j y =>
    cases hs : r.view v with
    | none => simp only [front, back, hs, Option.elim_none, lawWith, PMF.pure_map, Function.comp_apply]
    | some s =>
      by_cases ha : j ∉ s.crew.corrupt ∧ j ∉ r.sent v
      swap
      · simp only [front, back, hs, Option.elim_some, if_neg ha, lawWith, PMF.pure_map, Function.comp_apply]
      have c : (crewOf r).crew v = some s.crew := by simp [crewOf, hs]
      have e : Responses.step (m, Λ) (crewOf r) (.respond v j y) =
          (if j ∈ s.crew.active then some (reply m Λ s.crew v j y) else none, crewOf (sentBy r v j)) := by
        simp only [Responses.step, c, Option.elim_some]
        by_cases k : j ∈ s.crew.active
        · rw [if_pos ⟨mem_sdiff.2 ⟨k, ha.1⟩, by simp [crewOf, hs, ha.2]⟩, if_pos k, reply, if_pos k]
          congr 1
          simp only [crewOf, sentBy, Responses.Record.mk.injEq, true_and]
          funext v'
          by_cases q : v' = v <;> simp [q, hs, k]
        · rw [if_neg fun o => k (mem_sdiff.1 o.1).1, if_neg k]
          congr 1
          simp only [crewOf, sentBy, Responses.Record.mk.injEq, true_and]
          funext v'
          by_cases q : v' = v <;> simp [q, hs, k]
      have e' : (if j ∈ s.crew.active then some (reply m Λ s.crew v j y) else none).getD 0 = reply m Λ s.crew v j y := by
        split_ifs with k
        · rfl
        · exact (if_neg k).symm
      simp only [front, back, hs, Option.elim_some, if_pos ha, law_bind, lawWith, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
        Function.comp_apply, e, e']
  | lock v i x =>
    cases hs : r.view v with
    | none => simp only [front, back, hs, Option.elim_none, lawWith, PMF.pure_map, Function.comp_apply]
    | some s =>
      by_cases k : i ∈ s.crew.locked
      swap
      · simp only [front, back, hs, Option.elim_some, k, false_and, if_false, lawWith, PMF.pure_map, Function.comp_apply]
      by_cases c : b.keys (v, i) = some x
      · have all := h.keys v s hs i (mem_sdiff.1 k).2 (by simp [c])
        have e : Responses.step (m, Λ) (crewOf r) (.lock v i) = (some (Λ v i), crewOf r) := by
          have c₁ : (crewOf r).crew v = some s.crew := by simp [crewOf, hs]
          have c₂ : s.crew.honest ⊆ (crewOf r).sent v := fun l o => by
            simpa [crewOf, hs] using ⟨all (mem_compl.2 (mem_sdiff.1 o).2), (mem_sdiff.1 o).1⟩
          simp only [Responses.step, c₁, Option.bind_some, if_pos (And.intro k c₂)]
        simp only [front, back, hs, Option.elim_some, k, c, and_self, if_true, lawWith, PMF.pure_map, PMF.pure_bind,
          Function.comp_apply, Lock.simulate, Option.isSome_some, e]
      · simp only [front, back, hs, Option.elim_some, k, c, and_false, if_true, if_false, lawWith, PMF.pure_map, PMF.pure_bind,
          Function.comp_apply, Lock.simulate, Option.isSome_none, Bool.false_eq_true]

variable [Fintype Γ]

omit [Fintype F] in
lemma respond_crew (b : Responses.Book V T Γ) (v : V) (j : Fin T) (y : Γ) :
    ∀ u ∈ (Responses.simulate (.respond v j y) b).support, u.2.crew = b.crew := by
  intro u hu
  cases hc : b.crew v with
  | none =>
    simp only [Responses.simulate, hc, Option.elim_none, PMF.mem_support_pure_iff] at hu
    rw [hu]
  | some c =>
    simp only [Responses.simulate, hc, Option.elim_some] at hu
    split_ifs at hu
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hu]

omit [Fintype F] in
lemma lock_crew (b : Responses.Book V T Γ) (v : V) (i : Fin T) :
    ∀ u ∈ (Responses.simulate (.lock v i) b).support, u.2.crew = b.crew := by
  intro u hu
  cases hc : b.crew v with
  | none =>
    simp only [Responses.simulate, hc, Option.elim_none, PMF.mem_support_pure_iff] at hu
    rw [hu]
  | some c =>
    by_cases k : i ∈ c.locked ∧ c.honest ⊆ b.sent v
    · simp only [Responses.simulate, hc, Option.elim_some, if_pos k] at hu
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      rfl
    · simp only [Responses.simulate, hc, Option.elim_some, if_neg k] at hu
      rw [(PMF.mem_support_pure_iff _ _).1 hu]

lemma back_simulate (G : Table V T F Γ) (A : Prog (Call V π f Γ) Call.Reply α) (b : Lock.Book (V × Fin T) T F)
    (c : Responses.Book V T Γ) (hc : c.crew = fun _ => none) :
    (lawWith (under Responses.simulate (back G)) A ((start, b), c)).map Prod.fst =
      (lawWith (simulate G) A ⟨b, c, fun _ => ∅⟩).map Prod.fst := by
  refine law_abs (σ := (Record V π f Γ × Lock.Book (V × Fin T) T F) × Responses.Book V T Γ)
    (Inv := fun u => u.2.crew = fun v => (u.1.1.view v).map (·.crew))
    (fun u => (⟨u.1.2, u.2, u.1.1.sent⟩ : Book V T F Γ)) ?_ ?_ A hc
  · rintro x ⟨⟨r, b⟩, c⟩ h u hu
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    dsimp only at h hw ⊢
    cases x with
    | name v s =>
      by_cases hv : r.view v = none
      · simp only [back, if_pos hv, lawWith, Responses.simulate, h, hv, Option.map_none, if_true, PMF.pure_bind,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
        obtain ⟨z, -, rfl⟩ := hw
        funext v'
        by_cases q : v' = v <;> simp [q, named]
      · simp only [back, if_neg hv, lawWith, PMF.mem_support_pure_iff] at hw
        rwa [hw]
    | answer v j y =>
      cases hs : r.view v with
      | none =>
        simp only [back, hs, Option.elim_none, lawWith, PMF.mem_support_pure_iff] at hw
        rwa [hw]
      | some s =>
        simp only [back, hs, Option.elim_some] at hw
        split_ifs at hw
        · simp only [lawWith, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
          obtain ⟨z, -, a, ha, rfl⟩ := hw
          exact (respond_crew c v j y a ha).trans h
        · rwa [(PMF.mem_support_pure_iff _ _).1 hw]
    | lock v i x =>
      cases hs : r.view v with
      | none =>
        simp only [back, hs, Option.elim_none, lawWith, PMF.mem_support_pure_iff] at hw
        rwa [hw]
      | some s =>
        simp only [back, hs, Option.elim_some] at hw
        split_ifs at hw
        · simp only [lawWith, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
          obtain ⟨a, ha, rfl⟩ := hw
          exact (lock_crew c v i a ha).trans h
        · rwa [(PMF.mem_support_pure_iff _ _).1 hw]
  · rintro x ⟨⟨r, b⟩, c⟩ h
    dsimp only at h ⊢
    simp only [under, PMF.map_comp]
    cases x with
    | name v s =>
      by_cases hv : r.view v = none
      · simp only [back, simulate, h, hv, Option.map_none, if_true, lawWith, PMF.map_bind, PMF.pure_map, Function.comp_apply]
        rfl
      · have : c.crew v ≠ none := by simpa [h] using hv
        simp only [back, simulate, if_neg hv, if_neg this, lawWith, PMF.pure_map, Function.comp_apply]
    | answer v j y =>
      cases hs : r.view v with
      | none => simp only [back, simulate, h, hs, Option.map_none, Option.elim_none, lawWith, PMF.pure_map, Function.comp_apply]
      | some s =>
        simp only [back, simulate, h, hs, Option.map_some, Option.elim_some]
        split_ifs
        · simp only [lawWith, PMF.map_bind, PMF.pure_map, Function.comp_apply]
          rfl
        · simp only [lawWith, PMF.pure_map, Function.comp_apply]
    | lock v i x =>
      cases hs : r.view v with
      | none => simp only [back, simulate, h, hs, Option.map_none, Option.elim_none, lawWith, PMF.pure_map, Function.comp_apply]
      | some s =>
        simp only [back, simulate, h, hs, Option.map_some, Option.elim_some]
        split_ifs
        · simp only [lawWith, PMF.map_bind, PMF.pure_map, Function.comp_apply]
          rfl
        · simp only [lawWith, PMF.pure_map, Function.comp_apply]

variable [Fintype V]

omit [Field F] [AddCommGroup Γ] [Fintype Γ] in
lemma unif_rows {S β : Type} [Fintype S] [Nonempty S] (Φ : (V → Fin T → S) → Table V T F S → PMF β) :
    ((unif (V → Row T F S)).bind fun ω => Φ (fun v => (ω v).1) fun v => (ω v).2) =
      (unif (V → Fin T → S)).bind fun Λ => (unif (Table V T F S)).bind (Φ Λ) := by
  have := unif_map_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => Fin T → S) fun _ => Fin T → F → S)
  rw [unif_prod] at this
  refine ext_mean fun g => ?_
  have e := congrArg (mean · fun u => mean (Φ u.1 u.2) g) this
  simp only [mean_map, mean_bind] at e ⊢
  exact e

variable {B : Type} [Fintype B] [Nonempty B] (fe : B → F)

omit [Fintype F] in
lemma realOn_eq (table : PMF (Table V T F Γ)) (A : Prog (Call V π f Γ) Call.Reply α) :
    (realOn π f fe table).law A = (unif (Lock.Cell (V × Fin T) T f → B)).bind fun s => (unif (Masks V T Γ)).bind fun m =>
      table.bind fun L => (lawWith (fun x r => .pure (step (fe ∘ s) m L r x)) A start).map Prod.fst := by
  refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun m => ?_))
  refine (PMF.bind_map _ _ _).trans (congrArg _ (funext fun L => ?_))
  exact law_tape (h := fun x (ω : (Lock.Cell (V × Fin T) T f → F) × Masks V T Γ × Table V T F Γ) r =>
    step ω.1 ω.2.1 ω.2.2 r x) _ A _

omit [Fintype F] in
lemma apart_eq (locks : PMF (V → Fin T → Γ)) (table : PMF (Table V T F Γ)) (A : Prog (Call V π f Γ) Call.Reply α) :
    (apart π f fe locks table).law A = (unif (Lock.Cell (V × Fin T) T f → B)).bind fun s => (unif (Masks V T Γ)).bind fun m =>
      locks.bind fun Λ => table.bind fun G =>
        (lawWith (fun x r => .pure (step (fe ∘ s) m (patched (fe ∘ s) r Λ G) r x)) A start).map Prod.fst := by
  refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun m => ?_))
  refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun Λ => ?_))
  refine (PMF.bind_map _ _ _).trans (congrArg _ (funext fun G => ?_))
  exact law_tape (h := fun x (ω : (Lock.Cell (V × Fin T) T f → F) × Masks V T Γ × (V → Fin T → Γ) × Table V T F Γ) r =>
    step ω.1 ω.2.1 (patched ω.1 r ω.2.2.1 ω.2.2.2) r x) _ A _

theorem split : Split := by
  intro V F Γ B S α T f _ _ _ _ _ _ _ _ _ π fe vec A
  rw [realOn_eq, apart_eq]
  refine congrArg _ (funext fun s => congrArg _ (funext fun m => ?_))
  simp only [PMF.bind_map, Function.comp_def]
  exact (table_split _ vec m A).trans (unif_rows fun Λ G => (lawWith (fun x r => .pure (step (fun c => fe (s c)) m
    (patched (fun c => fe (s c)) r (fun v i => vec (Λ v i)) fun v i x => vec (G v i x)) r x)) A start).map Prod.fst)

omit [Fintype F] in
lemma apart_lock (locks : PMF (V → Fin T → Γ)) (table : PMF (Table V T F Γ)) (A : Prog (Call V π f Γ) Call.Reply α) :
    (apart π f fe locks table).law A = (unif (Masks V T Γ)).bind fun m => locks.bind fun Λ => table.bind fun G =>
      (Lock.real (V × Fin T) π f fe).law (Prod.fst <$> A.serve (front m Λ G) start) := by
  have e : ∀ P : Prog (Lock.Call (V × Fin T) π f) (fun _ => Option F) α, (Lock.real (V × Fin T) π f fe).law P =
      (unif (Lock.Cell (V × Fin T) T f → B)).bind fun s =>
        (lawWith (fun x r => .pure (Lock.step (fe ∘ s) r x)) P ⟨fun _ => none, fun _ => ∅⟩).map Prod.fst := fun P => by
    refine (PMF.bind_map _ _ _).trans ((PMF.bind_map _ _ _).trans ?_)
    congr 1
    · congr 1
      exact Subsingleton.elim _ _
    · funext s
      exact law_tape (h := fun x ω r => Lock.step ω r x) _ P _
  simp only [apart_eq, apart_front, e]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun m => ?_)
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun Λ => PMF.bind_comm _ _ _)

lemma simulated_eq (table : PMF (Table V T F Γ)) (A : Prog (Call V π f Γ) Call.Reply α) :
    ((unif (Masks V T Γ)).bind fun m => (unif (V → Fin T → Γ)).bind fun Λ => table.bind fun G =>
      (Lock.simulated (V × Fin T) π f).law (Prod.fst <$> A.serve (front m Λ G) start)) = (simulated π f table).law A := by
  let b₀ : Lock.Book (V × Fin T) T F := ⟨fun _ => none, fun _ _ => none, fun _ => none⟩
  have e : ∀ m Λ G, (Lock.simulated (V × Fin T) π f).law (Prod.fst <$> A.serve (front m Λ G) start) =
      (lawWith (fun x r => .pure (Responses.step (m, Λ) r x)) (Prod.fst <$> A.serve (back G) (start, b₀))
        ⟨fun _ => none, fun _ => ∅⟩).map Prod.fst := fun m Λ G => by
    refine (PMF.pure_bind _ _).trans ((law_served _ _ _ _ _).trans (Eq.trans ?_ (law_served _ _ _ _ _).symm))
    exact law_abs (σ := Record V π f Γ × Lock.Book (V × Fin T) T F) (Inv := fun u => Tied u.1 u.2)
      (fun u => (u, crewOf u.1)) (fun x u h => front_tied m Λ G x h) (fun x u h => front_back m Λ G x h) A
      ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ h => absurd rfl h, nofun, nofun⟩
  have e' : ∀ P : Prog (Responses.Call V T Γ) (fun _ => Option Γ) α, (Responses.real V T Γ).law P =
      (unif (Masks V T Γ)).bind fun m => (unif (V → Fin T → Γ)).bind fun Λ =>
        (lawWith (fun x r => .pure (Responses.step (m, Λ) r x)) P ⟨fun _ => none, fun _ => ∅⟩).map Prod.fst := fun P => by
    refine (PMF.bind_map _ _ _).trans ?_
    rw [unif_prod, PMF.bind_bind]
    refine congrArg _ (funext fun m => (PMF.bind_map _ _ _).trans (congrArg _ (funext fun Λ => ?_)))
    exact law_tape (h := fun x ω r => Responses.step ω r x) _ P _
  calc _ = table.bind fun G => (Responses.real V T Γ).law (Prod.fst <$> A.serve (back G) (start, b₀)) := by
        simp only [e, e']
        rw [PMF.bind_comm table]
        refine congrArg _ (funext fun m => ?_)
        exact PMF.bind_comm _ _ _
    _ = _ := by
        refine Eq.trans (congrArg _ (funext fun G => ?_)) (PMF.bind_map _ _ _).symm
        rw [Responses.exact]
        exact (PMF.pure_bind _ _).trans ((law_served _ _ _ _ _).trans ((back_simulate G A b₀ _ rfl).trans
          (law_tape' simulate G A _).symm))

theorem apartNear : Apart := by
  intro V F Γ B α T f _ _ _ _ _ _ _ π fe table δ γ A n m hT hδ hγ hn hm
  rw [apart_lock, ← simulated_eq]
  refine statDist_bind_right _ fun M _ => statDist_bind_right _ fun Λ _ => statDist_bind_right _ fun G _ => ?_
  simpa using Proof.near _ F B α T f π fe δ γ _ _ _ hT hδ hγ (Law.calls_map.2 (calls_serve (front_shows M Λ G) hn start))
    (Law.calls_map.2 (calls_serve (front_tests M Λ G) hm start))

theorem apartPrime : ApartPrime := by
  intro V Γ α T f _ _ _ π table A n m hT hn hm
  rw [div_eq_mul_one_div (m : ℝ)]
  refine apartNear V _ Γ _ α T f π reduced table _ _ A n m hT fieldPiece.1 (fun x => ?_) hn hm
  simpa using ENNReal.toReal_mono (by simp) (fieldPiece.2 x)

theorem near : Near := by
  intro V F Γ B α T f _ _ _ _ _ _ _ π fe δ γ A n m hT hδ hγ hn hm
  have e : (realOn π f fe ((unif _).map id)).law A = (apart π f fe ((unif _).map id) ((unif _).map id)).law A :=
    split V F Γ B Γ α T f π fe id A
  rw [PMF.map_id, PMF.map_id] at e
  rw [e]
  exact apartNear V F Γ B α T f π fe _ δ γ A n m hT hδ hγ hn hm

end Pingo.Seeds.Proof.Answer
