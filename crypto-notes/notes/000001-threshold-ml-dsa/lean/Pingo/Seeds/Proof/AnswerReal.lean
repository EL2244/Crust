import Pingo.Seeds.Statement.Answer
import Pingo.Seeds.Proof.Rows

/-! # Step 9 as a program in front of the game on keys

The lock at the true key is split off from the function under `lock`. Then the protocol is a program that asks the game on keys
for parts and tests each call under `lock` there. -/
noncomputable section
namespace Pingo.Seeds.Proof.Answer
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Answer

variable {V F Γ α : Type} {T f : ℕ} [Field F] [AddCommGroup Γ] {π : Places T F}

lemma law_bind {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (g : α → Prog Q R β) (s : σ) :
    lawWith h (p.bind g) s = (lawWith h p s).bind fun r => lawWith h (g r.1) r.2 := lawWith_seq h p g s

/-- The locks under a view, and the values at other keys. -/
abbrev Row (T : ℕ) (F Γ : Type) := (Fin T → Γ) × (Fin T → F → Γ)

/-- The function under `lock` for one view, with the locks of honest keepers at their true keys. -/
def patch {S : Type} (t : Lock.Cell (V × Fin T) T f → F) (v : V) (s : View π f Γ) (y : Row T F S) : Fin T → F → S :=
  fun i x => if i ∈ s.crew.locked ∧ (s.scene i).secret t (v, i) = x then y.1 i else y.2 i x

omit [AddCommGroup Γ] in
lemma unif_patch {S : Type} [Fintype F] [Fintype S] [Nonempty S] (t : Lock.Cell (V × Fin T) T f → F) (v : V) (s : View π f Γ) :
    (unif (Row T F S)).map (patch t v s) = unif (Fin T → F → S) := by
  let e : Row T F S ≃ Row T F S := Function.Involutive.toPerm
    (fun y => (fun i => if i ∈ s.crew.locked then y.2 i ((s.scene i).secret t (v, i)) else y.1 i, patch t v s y)) fun y => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun x => ?_)
      · by_cases c : i ∈ s.crew.locked <;> simp [patch, c]
      · by_cases c : i ∈ s.crew.locked ∧ (s.scene i).secret t (v, i) = x
        · simp only [patch, if_pos c.1, c.2, c.1, and_self, if_true]
        · simp only [patch, if_neg c]
  refine ext_mean fun g => ?_
  have := mean_unif_equiv e fun y => g y.2
  rw [mean_unif_prod (g := fun y => g y.2)] at this
  rw [mean_map]
  exact this.trans (mean_const _ (mean (unif (Fin T → F → S)) g))

def named (r : Record V π f Γ) (v : V) (s : View π f Γ) : Record V π f Γ := { r with view := update r.view v (some s) }
def sentBy (r : Record V π f Γ) (v : V) (j : Fin T) : Record V π f Γ :=
  { r with sent := update r.sent v (insert j (r.sent v)) }

/-- The response of signer `j`, with the locks `Λ`. -/
def reply (m : Masks V T Γ) (Λ : V → Fin T → Γ) (c : Responses.Crew T Γ) (v : V) (j : Fin T) (y : Γ) : Γ :=
  if j ∈ c.active then response c.active c.keepers (mixPairs c.corrupt c.mask (m v)) (Λ v j) y j else 0

/-- Step 9 in front of the game on keys. -/
def front (m : Masks V T Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) : (x : Call V π f Γ) → Record V π f Γ →
    Prog (Lock.Call (V × Fin T) π f) (fun _ => Option F) (x.Reply × Record V π f Γ)
  | .name v s, r =>
      if r.view v = none then (names v s s.crew.keepers.toList).bind fun _ => .ret ((), named r v s) else .ret ((), r)
  | .answer v j y, r => (r.view v).elim (.ret (none, r)) fun s =>
      if j ∉ s.crew.corrupt ∧ j ∉ r.sent v then
        (parts π f v j s.crew.keepers.toList).bind fun p => .ret (some (p, reply m Λ s.crew v j y), sentBy r v j)
      else .ret (none, r)
  | .lock v i x, r => (r.view v).elim (.ret (none, r)) fun s =>
      if i ∈ s.crew.locked then .ask (.test (v, i) x) fun a => .ret (some (if a.isSome then Λ v i else G v i x), r)
      else .ret (some (G v i x), r)

/-- The record of the game on keys that belongs to a record of step 9. -/
def keysOf (r : Record V π f Γ) : Lock.Record (V × Fin T) π f :=
  ⟨fun w => (r.view w.1).bind fun s => if w.2 ∈ s.crew.keepers then some (s.scene w.2) else none,
    fun w => (r.view w.1).elim ∅ fun s => if w.2 ∈ s.crew.keepers then r.sent w.1 else ∅⟩

variable (t : Lock.Cell (V × Fin T) T f → F)

omit [AddCommGroup Γ] in
lemma names_real (v : V) (s : View π f Γ) (l : List (Fin T)) : ∀ ρ : Lock.Record (V × Fin T) π f, l.Nodup →
    (∀ i ∈ l, ρ.scene (v, i) = none) → lawWith (fun x r => .pure (Lock.step t r x)) (names v s l) ρ =
      .pure ((), ⟨fun w => if w.1 = v ∧ w.2 ∈ l then some (s.scene w.2) else ρ.scene w, ρ.sent⟩) := by
  induction l with
  | nil => intro ρ _ _; simp [names, lawWith]
  | cons i l ih =>
    intro ρ nd h
    have hi := (List.nodup_cons.1 nd).1
    rw [names, lawWith, PMF.pure_bind, Lock.step, if_pos (h i (.head _)), ih _ nd.of_cons]
    · congr 3
      funext ⟨v', i'⟩
      by_cases a : v' = v <;> by_cases b : i' = i <;> simp [a, b, hi]
    · intro i' m
      have : i' ≠ i := fun e => hi (e ▸ m)
      simpa [this] using h i' (.tail _ m)

omit [AddCommGroup Γ] in
lemma parts_real (v : V) (s : View π f Γ) {j : Fin T} (hj : j ∉ s.crew.corrupt) (l : List (Fin T)) :
    ∀ ρ : Lock.Record (V × Fin T) π f, l.Nodup → (∀ i ∈ l, ρ.scene (v, i) = some (s.scene i) ∧ j ∉ ρ.sent (v, i)) →
      lawWith (fun x r => .pure (Lock.step t r x)) (parts π f v j l) ρ =
        .pure (fun i => if i ∈ l then (s.scene i).sends t (v, i) j else 0,
          ⟨ρ.scene, fun w => if w.1 = v ∧ w.2 ∈ l then insert j (ρ.sent w) else ρ.sent w⟩) := by
  induction l with
  | nil => intro ρ _ _; simp [parts, lawWith]; rfl
  | cons i l ih =>
    intro ρ nd h
    have hi := (List.nodup_cons.1 nd).1
    rw [parts, lawWith, PMF.pure_bind, Lock.step, (h i (.head _)).1, Option.elim_some,
      if_pos ⟨hj, (h i (.head _)).2⟩, law_bind, ih _ nd.of_cons, PMF.pure_bind, lawWith]
    · dsimp only
      congr 2
      · funext i'
        by_cases b : i' = i <;> simp [b]
      · congr 1
        funext ⟨v', i'⟩
        by_cases a : v' = v <;> by_cases b : i' = i <;> simp [a, b, hi]
    · intro i' m
      have : i' ≠ i := fun e => hi (e ▸ m)
      simpa [this] using h i' (.tail _ m)

/-- No signer has answered under a view that is not named. -/
def Fresh (r : Record V π f Γ) : Prop := ∀ v, r.view v = none → r.sent v = ∅

omit [AddCommGroup Γ] in
lemma Fresh.named {r : Record V π f Γ} (h : Fresh r) (v : V) (s : View π f Γ) : Fresh (named r v s) := fun v' e => by
  have : v' ≠ v := by
    rintro rfl
    simp [Answer.named] at e
  exact h v' ((update_of_ne this _ _).symm.trans e)

omit [AddCommGroup Γ] in
lemma Fresh.sentBy {r : Record V π f Γ} (h : Fresh r) {v : V} {s : View π f Γ} (hs : r.view v = some s) (j : Fin T) :
    Fresh (sentBy r v j) := fun v' e =>
  (update_of_ne (by rintro rfl; exact Option.some_ne_none _ (hs.symm.trans e)) _ _).trans (h v' e)

lemma Fresh.step {r : Record V π f Γ} (h : Fresh r) (m : Masks V T Γ) (L : Table V T F Γ) (x : Call V π f Γ) :
    Fresh (step t m L r x).2 := by
  cases x with
  | name v s =>
    simp only [Answer.step]
    split_ifs
    · exact h.named v s
    · exact h
  | answer v j y =>
    cases hs : r.view v with
    | none => simpa only [Answer.step, hs, Option.elim_none] using h
    | some s =>
      by_cases ha : j ∉ s.crew.corrupt ∧ j ∉ r.sent v
      · simp only [Answer.step, hs, Option.elim_some, if_pos ha]
        exact h.sentBy hs j
      · simpa only [Answer.step, hs, Option.elim_some, if_neg ha] using h
  | lock v i x => exact h

lemma step_front (m : Masks V T Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) (x : Call V π f Γ) {r : Record V π f Γ} (h : Fresh r) :
    (PMF.pure (step t m (patched t r Λ G) r x)).map (fun u => (u.1, u.2, keysOf u.2)) =
      under (fun x r => .pure (Lock.step t r x)) (front m Λ G) x (r, keysOf r) := by
  rw [PMF.pure_map, under]
  cases x with
  | name v s =>
    by_cases hv : r.view v = none
    · simp only [step, front, if_pos hv, law_bind]
      rw [names_real t v s _ _ (nodup_toList _) fun i _ => by simp [keysOf, hv], PMF.pure_bind, lawWith, PMF.pure_map]
      congr 3
      simp only [keysOf, Lock.Record.mk.injEq]
      constructor <;> funext ⟨v', i⟩ <;> by_cases a : v' = v <;> simp [a, hv, h v hv]
    · simp only [step, front, if_neg hv, lawWith, PMF.pure_map]
  | answer v j y =>
    cases hs : r.view v with
    | none => simp only [step, front, hs, Option.elim_none, lawWith, PMF.pure_map]
    | some s =>
      by_cases ha : j ∉ s.crew.corrupt ∧ j ∉ r.sent v
      · simp only [step, front, hs, Option.elim_some, if_pos ha, law_bind]
        rw [parts_real t v s ha.1 _ _ (nodup_toList _) fun i m => by simp [keysOf, hs, mem_toList.1 m, ha.2],
          PMF.pure_bind, lawWith, PMF.pure_map]
        simp only [mem_toList]
        congr 3
        · congr 1
          by_cases k : j ∈ s.crew.keepers
          · simp [reply, patched, hs, Responses.Crew.locked, k, ha.1]
          · simp [reply, response, k]
        · simp only [keysOf, Lock.Record.mk.injEq, true_and]
          funext ⟨v', i⟩
          by_cases a : v' = v
          · by_cases k : i ∈ s.crew.keepers <;> simp [a, k, hs]
          · simp [a]
      · simp only [step, front, hs, Option.elim_some, if_neg ha, lawWith, PMF.pure_map]
  | lock v i x =>
    cases hs : r.view v with
    | none => simp only [step, front, hs, Option.elim_none, lawWith, PMF.pure_map, Option.map_none]
    | some s =>
      by_cases k : i ∈ s.crew.locked
      · have : (keysOf r).scene (v, i) = some (s.scene i) := by simp [keysOf, hs, (mem_sdiff.1 k).1]
        simp only [step, front, hs, Option.elim_some, if_pos k, lawWith, PMF.pure_bind, PMF.pure_map, Lock.step, this,
          Option.map_some, Option.bind_some, patched, k, true_and]
        by_cases c : (s.scene i).secret t (v, i) = x
        · simp only [if_pos c, Option.isSome_some, if_true, lawWith, PMF.pure_bind, PMF.pure_map, Lock.step, this,
            Option.bind_some]
        · simp only [if_neg c, Option.isSome_none, if_true, lawWith, PMF.pure_bind, PMF.pure_map, Lock.step, this,
            Option.bind_some, Bool.false_eq_true, if_false]
      · simp only [step, front, hs, Option.elim_some, if_neg k, lawWith, PMF.pure_map, Option.map_some, patched, k, false_and,
          if_false]

/-- The record at the start. -/
abbrev start : Record V π f Γ := ⟨fun _ => none, fun _ => ∅⟩

lemma step_reads (m : Masks V T Γ) (x : Call V π f Γ) {L L' : Table V T F Γ} {r : Record V π f Γ}
    (e : ∀ v, r.view v ≠ none → L v = L' v) : step t m L r x = step t m L' r x := by
  cases x with
  | name v s => rfl
  | answer v j y =>
    cases hs : r.view v with
    | none => simp only [step, hs, Option.elim_none]
    | some s => simp only [step, hs, Option.elim_some, e v (by simp [hs])]
  | lock v i x =>
    cases hs : r.view v with
    | none => simp only [step, hs, Option.map_none]
    | some s => simp only [step, hs, Option.map_some, e v (by simp [hs])]

lemma table_split [Fintype V] [Fintype F] {S : Type} [Fintype S] [Nonempty S] (vec : S → Γ) (m : Masks V T Γ)
    (A : Prog (Call V π f Γ) Call.Reply α) :
    ((unif (Table V T F S)).bind fun L =>
      (lawWith (fun x r => .pure (step t m (fun v i x => vec (L v i x)) r x)) A start).map Prod.fst) =
      (unif (V → Row T F S)).bind fun ω => (lawWith (fun x r => .pure
        (step t m (patched t r (fun v i => vec ((ω v).1 i)) fun v i x => vec ((ω v).2 i x)) r x)) A start).map Prod.fst := by
  refine (rows (fun x (L : Table V T F S) r => step t m (fun v i x => vec (L v i x)) r x) Record.view (patch t) (Classical.arbitrary _)
    (unif_patch t) (fun x L L' r e => step_reads t m x fun v h => by rw [e v h]) (fun x L r => ?_) A start
    (Classical.arbitrary _)).trans ?_
  · cases x with
    | name v s =>
      simp only [step]
      split_ifs with c
      · exact .inr ⟨v, s, c, rfl⟩
      · exact .inl rfl
    | answer v j y =>
      refine .inl ?_
      cases hs : r.view v with
      | none => simp only [step, hs, Option.elim_none]
      | some s =>
        simp only [step, hs, Option.elim_some]
        split_ifs <;> rfl
    | lock v i x => exact .inl rfl
  · congr 1
    funext ω
    congr 2
    funext x r
    refine congrArg _ (step_reads t m x fun v h => ?_)
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h
    funext i x
    simp only [hs, Option.elim_some, if_true, patch, patched, apply_ite vec]

lemma apart_front (m : Masks V T Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) (A : Prog (Call V π f Γ) Call.Reply α) :
    (lawWith (fun x r => .pure (step t m (patched t r Λ G) r x)) A start).map Prod.fst =
      (lawWith (fun x r => .pure (Lock.step t r x)) (Prod.fst <$> A.serve (front m Λ G) start)
        ⟨fun _ => none, fun _ => ∅⟩).map Prod.fst := by
  rw [law_served]
  exact law_abs (Inv := Fresh) (fun r => (r, keysOf r)) (fun x r h u hu => by
    rw [(PMF.mem_support_pure_iff _ _).1 hu]
    exact h.step t m _ x) (fun x r h => step_front t m Λ G x h) A fun _ _ => rfl

omit [AddCommGroup Γ] in
lemma names_calls {o : Lock.Call (V × Fin T) π f → Bool} (ho : ∀ w s, o (.name w s) = false) (v : V) (s : View π f Γ)
    (l : List (Fin T)) : Law.Calls o (names v s l) 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨by simp [ho], fun _ => by simpa using ih⟩

lemma parts_calls {o : Lock.Call (V × Fin T) π f → Bool} {c : ℕ} (ho : ∀ w j, (o (.part w j)).toNat = c) (v : V) (j : Fin T)
    (l : List (Fin T)) : Law.Calls o (parts π f v j l) (l.length * c) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine ⟨by rw [ho, List.length_cons, add_mul]; omega, fun a => Law.calls_map.2 ?_⟩
    rwa [ho, List.length_cons, add_mul, one_mul, Nat.add_sub_cancel]

lemma front_shows (m : Masks V T Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) (x : Call V π f Γ) (r : Record V π f Γ) :
    Law.Calls Lock.Call.shows (front m Λ G x r) (x.answers.toNat * (f + 1)) := by
  cases x with
  | name v s =>
    simp only [front]
    split_ifs
    · exact Law.calls_map.2 (Law.calls_mono (names_calls (fun _ _ => rfl) v s _) (Nat.zero_le _))
    · trivial
  | answer v j y =>
    cases hs : r.view v with
    | none => simp only [front, hs, Option.elim_none, Law.Calls]
    | some s =>
      simp only [front, hs, Option.elim_some]
      split_ifs
      · exact Law.calls_map.2 (Law.calls_mono (parts_calls (c := 1) (fun _ _ => rfl) v j _)
          (by simpa [Call.answers] using s.keepers_le))
      · trivial
  | lock v i x =>
    cases hs : r.view v with
    | none => simp only [front, hs, Option.elim_none, Law.Calls]
    | some s =>
      simp only [front, hs, Option.elim_some]
      split_ifs
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · trivial

lemma front_tests (m : Masks V T Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) (x : Call V π f Γ) (r : Record V π f Γ) :
    Law.Calls Lock.Call.tests (front m Λ G x r) (x.locks.toNat * 1) := by
  cases x with
  | name v s =>
    simp only [front]
    split_ifs
    · exact Law.calls_map.2 (Law.calls_mono (names_calls (fun _ _ => rfl) v s _) (Nat.zero_le _))
    · trivial
  | answer v j y =>
    cases hs : r.view v with
    | none => simp only [front, hs, Option.elim_none, Law.Calls]
    | some s =>
      simp only [front, hs, Option.elim_some]
      split_ifs
      · exact Law.calls_map.2 (Law.calls_mono (parts_calls (c := 0) (fun _ _ => rfl) v j _) (by simp))
      · trivial
  | lock v i x =>
    cases hs : r.view v with
    | none => simp only [front, hs, Option.elim_none, Law.Calls]
    | some s =>
      simp only [front, hs, Option.elim_some]
      split_ifs
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial

end Pingo.Seeds.Proof.Answer
