import Gyre.Party.Proof.NamingDefs
/-! # Naming: how the log and the recorded replies change -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
open Gyre.Engine (Plan)
variable {O : Oracles} {c d : Lead} {a : Answers}

/-- The digest of the reply of `i` to message `k`. -/
def recorded (c : Lead) (k i : ℕ) : Option Bytes := (c.log[k]?).bind (·.replies.getD (c.place i) none)
theorem recorded_set (c : Lead) (j p : ℕ) (v : Option Bytes) {c' : Lead} (hb : c'.batch = c.batch)
    (hl : c'.log = c.log.modify j fun e => { e with replies := e.replies.set p v }) (k i : ℕ) :
    recorded c' k i = recorded c k i ∨ k = j ∧ k < c.log.length ∧ c.place i = p ∧ recorded c' k i = v := by
  unfold recorded Lead.place
  rw [hb, hl, List.getElem?_modify]
  cases q : c.log[k]? with
  | none => exact .inl rfl
  | some e =>
    simp only [Option.map_eq_map, Option.map_some, Option.bind_some]
    split
    swap; · exact .inl rfl
    by_cases m : c.batch.listed.idxOf i = p ∧ p < e.replies.length
    · exact .inr ⟨by omega, (List.getElem?_eq_some_iff.1 q).1, m.1, by rw [m.1]; simp [List.getD_eq_getElem?_getD, m.2]⟩
    · refine .inl ?_
      by_cases n : p < e.replies.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by tauto), ← List.getD_eq_getElem?_getD]
      · rw [List.set_eq_of_length_le (by omega)]
theorem getD_set_other {α : Type} (l : List α) {i j : ℕ} (h : i ≠ j) (a b : α) : (l.set i a).getD j b = l.getD j b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]
theorem back_notes (c : Lead) (j b) : (c.back j b).log = c.log ∧ (c.back j b).behind = c.behind ∧ (c.back j b).batch = c.batch ∧
    ∀ p ≠ c.place j, (c.back j b).away.getD p false = c.away.getD p false := by
  unfold Lead.back
  split_ifs
  exacts [⟨rfl, rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, fun p h => getD_set_other _ h.symm ..⟩, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩]
theorem sortStep_notes (a : Answers) (c : Lead) (x : ℕ × Option Bytes) : let s := sortStep O (a, c) x
    (∀ p ≠ c.place x.1, s.2.away.getD p false = c.away.getD p false ∧ s.2.behind.getD p false = c.behind.getD p false) ∧
    (s.1 = a ∧ s.2.log = c.log ∧ (s.2.lacking = c.lacking ∨ s.2.lacking = c.lacking ++ [x.1] ∧ s.2.behind = c.behind) ∨
      ∃ b, s.1 = a ++ [(x.1, b)] ∧ x.2 = some b ∧ c.away.getD (c.place x.1) false = false ∧ ¬ (b.length = 5 ∧ b.head? = some 13) ∧
        s.2.lacking = c.lacking ∧ ∀ k i, recorded s.2 k i = recorded c k i ∨
          k + 1 = c.log.length ∧ c.place i = c.place x.1 ∧ recorded s.2 k i = some (O.digest 24 b)) := by
  unfold sortStep
  dsimp only
  generalize hc' : (if c.away.getD (c.place x.1) false = true then c else { c with sent := c.sent.set (c.place x.1) (c.log.length - 1 + 1) }) = c'
  obtain ⟨t, rfl⟩ : ∃ t, c' = { c with sent := t } := by subst hc'; split; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain ⟨b1, b2, -, b4⟩ := back_notes { c with sent := t } x.1 (x.2.getD [])
  have lb := back_lacking { c with sent := t } x.1 (x.2.getD [])
  have sb (h : ¬ x.2.getD [] = []) : x.2 = some (x.2.getD []) := by cases q : x.2 <;> simp_all
  by_cases h1 : x.2.getD [] = []
  · rw [if_pos h1]; exact ⟨fun p h => ⟨getD_set_other _ h.symm .., rfl⟩, .inl ⟨rfl, rfl, .inl rfl⟩⟩
  rw [if_neg h1]
  by_cases h0 : Lead.Ended { c with sent := t } (x.2.getD [])
  · rw [if_pos h0]; exact ⟨fun p h => ⟨rfl, getD_set_other _ h.symm ..⟩, .inl ⟨rfl, rfl, .inl rfl⟩⟩
  rw [if_neg h0]
  split_ifs with h2 h3 h4 h5 h6
  · exact ⟨fun p h => ⟨b4 p h, by rw [b2]⟩, .inl ⟨rfl, b1, .inl lb⟩⟩
  · exact ⟨fun p h => ⟨b4 p h, by rw [b2]⟩, .inl ⟨rfl, b1, .inr ⟨congrArg (· ++ _) lb, b2⟩⟩⟩
  · exact ⟨fun p h => ⟨b4 p h, (getD_set_other _ h.symm ..).trans (by rw [b2])⟩, .inl ⟨rfl, b1, .inl lb⟩⟩
  · exact ⟨fun p h => ⟨b4 p h, congrArg (·.getD p false) b2⟩, .inl ⟨rfl, b1, .inl lb⟩⟩
  · exact ⟨fun p h => ⟨rfl, rfl⟩, .inr ⟨_, rfl, sb h1, by simpa using h2, h3, rfl, fun _ _ => .inl rfl⟩⟩
  · exact ⟨fun p h => ⟨rfl, rfl⟩, .inr ⟨_, rfl, sb h1, by simpa using h2, h3, rfl, fun k i =>
      (recorded_set c (c.log.length - 1) (c.place x.1) (some (O.digest 24 (x.2.getD []))) (by rfl) (by rfl) k i).imp id fun h => ⟨by omega, h.2.2⟩⟩⟩
/-- What the sorting does to the notes on the listed party `i`. -/
structure SortAt (O : Oracles) (c : Lead) (r : List (ℕ × Option Bytes)) (s : Answers × Lead) (i : ℕ) : Prop where
  (notes : ∀ k, recorded s.2 k i = recorded c k i ∨ k + 1 = c.log.length ∧ ∃ b, (i, b) ∈ s.1 ∧ recorded s.2 k i = some (O.digest 24 b))
  (answer : ∀ b, (i, b) ∈ s.1 → (i, some b) ∈ r ∧ c.away.getD (c.place i) false = false ∧ ¬ (b.length = 5 ∧ b.head? = some 13))
  (lack : i ∈ s.2.lacking → s.2.behind.getD (c.place i) false = c.behind.getD (c.place i) false ∧ i ∈ r.map (·.1))
  (other : i ∉ r.map (·.1) → s.2.away.getD (c.place i) false = c.away.getD (c.place i) false ∧
    s.2.behind.getD (c.place i) false = c.behind.getD (c.place i) false)
theorem sort_at {r : List (ℕ × Option Bytes)} (hr : Among (r.map (·.1)) c.batch.listed) {i : ℕ} : SortAt O c r (c.sort O r) i := by
  induction r using List.reverseRecOn with
  | nil => exact ⟨fun _ => .inl rfl, nofun, nofun, fun _ => ⟨rfl, rfl⟩⟩
  | append_singleton r x ih =>
    rw [List.map_append] at hr
    replace ih := ih (hr.sub (List.sublist_append_left ..))
    have n := (sorted_by (O := O) c r).noted
    have nx : x.1 ∉ r.map (·.1) := fun m => (List.nodup_append.1 hr.nodup).2.2 _ m _ (List.mem_singleton.2 rfl) rfl
    have hx : x.1 ∈ c.batch.listed := hr.2 _ (by simp)
    rw [sort_eq, List.foldl_append, ← sort_eq, List.foldl_cons, List.foldl_nil]
    generalize c.sort O r = s at ih n
    obtain ⟨a, y⟩ := s
    have eb : y.batch = c.batch := by rw [show y = _ from n.rest]
    have pl (j) : y.place j = c.place j := by unfold Lead.place; rw [eb]
    have inj (h : c.place i = c.place x.1) : i = x.1 := ((List.idxOf_inj hx).1 h.symm).symm
    obtain ⟨h1, h2⟩ := sortStep_notes (O := O) a y x
    have nb : (sortStep O (a, y) x).2.batch = y.batch := by rw [(sortStep_facts (O := O) a y x).1.rest]
    generalize sortStep O (a, y) x = s at h1 h2 nb
    simp only [pl] at h1 h2
    have ot (h : i ∉ (r ++ [x]).map (·.1)) := h1 _ (mt inj fun e => h (by simp [e]))
    have other (h : i ∉ (r ++ [x]).map (·.1)) : s.2.away.getD (c.place i) false = c.away.getD (c.place i) false ∧
        s.2.behind.getD (c.place i) false = c.behind.getD (c.place i) false :=
      have := ih.other fun m => h (by simp only [List.map_append, List.mem_append]; exact .inl m)
      ⟨(ot h).1.trans this.1, (ot h).2.trans this.2⟩
    have lk (h : i ∈ y.lacking) : s.2.behind.getD (c.place i) false = c.behind.getD (c.place i) false ∧ i ∈ (r ++ [x]).map (·.1) :=
      ⟨(h1 _ (mt inj fun e => nx (e ▸ (ih.lack h).2))).2.trans (ih.lack h).1, by simp only [List.map_append, List.mem_append]; exact .inl (ih.lack h).2⟩
    have an (b) (h : (i, b) ∈ a) := (ih.answer b h).imp (List.mem_append_left [x]) id
    rcases h2 with ⟨e1, e2, e3⟩ | ⟨b, e1, e2, e3, e4, e5, e6⟩
    · have rs (k) : recorded s.2 k i = recorded y k i := by unfold recorded Lead.place; rw [e2, nb]
      refine ⟨fun k => by rw [rs, e1]; exact ih.notes k, e1 ▸ an, fun h => ?_, other⟩
      rcases e3 with e | ⟨e, e'⟩ <;> rw [e] at h
      · exact lk h
      · refine (List.mem_append.1 h).elim lk fun h => ?_
        obtain rfl := List.mem_singleton.1 h
        exact ⟨by rw [e']; exact (ih.other nx).2, by simp⟩
    · refine ⟨fun k => ?_, fun b' h => ?_, fun h => lk (e5 ▸ h), other⟩
      · rcases e6 k i with q | ⟨q1, q2, q3⟩
        · rw [q, e1]; exact (ih.notes k).imp id fun ⟨h, b, hb, e⟩ => ⟨h, b, List.mem_append_left _ hb, e⟩
        · exact .inr ⟨n.length ▸ q1, b, by rw [e1, inj q2]; simp, q3⟩
      · rw [e1] at h
        refine (List.mem_append.1 h).elim (an b') fun h => ?_
        cases List.mem_singleton.1 h
        exact ⟨by simp [← e2], (ih.other nx).1 ▸ e3, e4⟩
/-- Within a handler, before a message goes out. -/
structure Near (d d' : Lead) : Prop where
  (log : d'.log.map (fun e => (e.common, e.own)) = d.log.map fun e => (e.common, e.own))
  (notes : ∀ k i, recorded d' k i = recorded d k i ∨ recorded d' k i = none)
  (lied : ∀ k, d.book.lied.getD k false = true → d'.book.lied.getD k false = true)
  (batch : d'.batch = d.batch) (task : d'.task = d.task) (members : d'.members = d.members) (headers : d'.headers = d.headers)
  (seals : d'.seals = d.seals) (side : d'.side = d.side) (objections : d.log.length ≠ 2 → d'.objections = d.objections)
theorem Near.length {d' : Lead} (h : Near d d') : d'.log.length = d.log.length := by simpa using congrArg List.length h.log
theorem Near.refl (d : Lead) : Near d d := ⟨rfl, fun _ _ => .inl rfl, fun _ => id, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem Near.trans {d' e : Lead} (h : Near d d') (h' : Near d' e) : Near d e :=
  ⟨h'.log.trans h.log, fun k i => (h'.notes k i).elim (fun q => q ▸ h.notes k i) .inr, fun k q => h'.lied k (h.lied k q), h'.batch.trans h.batch,
    h'.task.trans h.task, h'.members.trans h.members, h'.headers.trans h.headers, h'.seals.trans h.seals, h'.side.trans h.side,
    fun q => (h'.objections (h.length ▸ q)).trans (h.objections q)⟩
theorem marks_keep (l : List ℕ) (b : List Bool) {k : ℕ} (h : b.getD k false = true) : (l.foldl (fun b i => b.set (i - 1) true) b).getD k false = true := by
  induction l generalizing b with
  | nil => exact h
  | cons j l ih =>
    refine ih _ ?_
    by_cases e : j - 1 = k
    · have : k < b.length := by by_contra n; rw [List.getD_eq_default _ _ (by omega)] at h; cases h
      simp [e, List.getD_eq_getElem?_getD, this]
    · rwa [getD_set_other _ e]
theorem near_name (d : Lead) (l) : Near d (d.name l) := { Near.refl d with lied := fun _ => marks_keep _ _ }
theorem near_missed (d : Lead) (a i) : Near d (d.missed a i) := by
  unfold Lead.missed; split_ifs
  exacts [near_name .., .refl d, { Near.refl d with }]
theorem near_fold {α : Type} (f : Lead → α → Lead) (h : ∀ c x, Near c (f c x)) (l : List α) (d : Lead) : Near d (l.foldl f d) := by
  induction l generalizing d with
  | nil => exact .refl d
  | cons x l ih => exact (h d x).trans (ih _)
theorem objectStep_near (h2 : d.log.length = 2) (x : ℕ × Bytes) : Near d (objectStep O d x) ∧
    (x.1 - 1 < d.book.lied.length → (objectStep O d x).book.lied.getD (x.1 - 1) false = true ∨ recorded (objectStep O d x) 1 x.1 = none) ∧
    (objectStep O d x).book.lied.length = d.book.lied.length := by
  have named : Near d (d.name [x.1]) ∧ (x.1 - 1 < d.book.lied.length → (d.name [x.1]).book.lied.getD (x.1 - 1) false = true ∨
      recorded (d.name [x.1]) 1 x.1 = none) ∧ (d.name [x.1]).book.lied.length = d.book.lied.length :=
    ⟨near_name .., fun h => .inl (by simp [Lead.name, List.getD_eq_getElem?_getD, h]), List.length_set⟩
  unfold objectStep
  split
  swap; · exact named
  split
  swap; · exact named
  refine ⟨{ Near.refl d with log := modify_map _ _ _ _ fun _ => rfl, objections := fun h => absurd h2 h
                             notes := fun k i => (recorded_set d 1 (d.place x.1) none (by rfl) (by rfl) k i).imp id (·.2.2.2) }, fun _ => .inr ?_, rfl⟩
  simp only [recorded, List.getElem?_modify_eq, Lead.place]
  cases d.log[1]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_set]
  split <;> simp
theorem object_near (d : Lead) (a : Answers) : Near d (d.object O a) ∧ (d.log.length = 2 → ∀ x ∈ a, x.2.head? = some 11 →
    x.1 - 1 < d.book.lied.length → (d.object O a).book.lied.getD (x.1 - 1) false = true ∨ recorded (d.object O a) 1 x.1 = none) := by
  rw [object_eq]
  split
  · exact ⟨.refl d, fun h => absurd h ‹_›⟩
  have h2 : d.log.length = 2 := by omega
  suffices k : ∀ (l : Answers) (d : Lead), d.log.length = 2 → Near d (l.foldl (objectStep O) d) ∧ ∀ x ∈ l, x.1 - 1 < d.book.lied.length →
      (l.foldl (objectStep O) d).book.lied.getD (x.1 - 1) false = true ∨ recorded (l.foldl (objectStep O) d) 1 x.1 = none from
    ⟨(k _ d h2).1, fun _ x hx h => (k _ d h2).2 x (List.mem_filter.2 ⟨hx, decide_eq_true h⟩)⟩
  intro l
  induction l with
  | nil => exact fun d _ => ⟨.refl d, nofun⟩
  | cons x l ih =>
    intro d h2
    obtain ⟨n, h, hl⟩ := objectStep_near (O := O) h2 x
    obtain ⟨n', h'⟩ := ih _ (n.length.trans h2)
    refine ⟨n.trans n', fun y hy q => (List.mem_cons.1 hy).elim (fun e => ?_) fun m => h' y m (hl ▸ q)⟩
    subst e
    exact (h q).imp (n'.lied _) fun e => (n'.notes 1 y.1).elim (·.trans e) id
/-- The dealers to which `i` has objected. -/
def mine (c : Lead) (i : ℕ) : List ℕ := (c.objections.filter (·.1 = i)).map (·.2)
/-- A message that keeps the batch unlocked has gone out after the changes `d₁`. -/
def Grows (d : Lead) (a : Answers) (d' : Lead) : Prop := ∃ d₁ common own mode, Near d d₁ ∧ d' = (d₁.send common own mode).2 ∧ d₁.locked = false ∧ mode ≠ .dealing ∧
  common.head? ≠ some 6 ∧ (d.task.kind = .reshare → common.head? ≠ some 5 ∧ (mode = .running ∨ mode = .answers → d₁.plan = d.plan ∧ (d.mode = .running ∨ d.mode = .answers))) ∧
  (common.head? = some 12 → d.mode = .answers ∧ common = [12] ∧ ∀ i ∈ d.members, ∃ rest, own.getD (d.members.idxOf i) [] = putParties (mine d i) ++ rest) ∧
  (d₁.objections ≠ [] → d.log.length = 2 → mode = .answers) ∧ (mode = .seeds → d.mode = .votes) ∧
  (d₁.vouched.1 = d.vouched.1 ∨ d₁.vouched.1 = 0 ∨ d₁.vouched.1 = d.log.length ∧ d.mode ≠ .answers) ∧
  (d.mode = .running → tagOf d.plan ≠ 3 → d.log.length = 2 → ∀ x ∈ a, x.2.head? = some 11 → x.1 - 1 < d.book.lied.length →
    d₁.book.lied.getD (x.1 - 1) false = true ∨ recorded d₁ 1 x.1 = none)
end Gyre.Party.Naming
