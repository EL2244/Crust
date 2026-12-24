import Rep3.EndToEnd.Defs
/-! All honest parties join at most `q_p + 1` instances. -/
namespace Faest.Rep3.E2E.Hybrid
open Prog hiding pure bind
variable {S : Sig} {α β : Type}

/-! ## Histories -/

theorem joined_append (h l : List Action) (i) : joined (h ++ l) i = (joined h i).or (joined l i) := List.findSome?_append

theorem allJoined_iff {c h} : allJoined c h = true ↔ ∀ i, c ≠ some i → (joined h i).isSome = true := by simp [allJoined]

theorem allJoined_append {c h} (l) (e : allJoined c h = true) : allJoined c (h ++ l) = true :=
  allJoined_iff.2 fun i hi => by simp [joined_append, allJoined_iff.1 e i hi]

theorem joined_snoc {h a i} (e : (joined (h ++ [a]) i).isSome = true) : (joined h i).isSome = true ∨ ∃ x y, a = .join i x y := by
  rw [joined_append, Option.isSome_or, Bool.or_eq_true] at e
  refine e.imp id fun e => ?_
  cases a <;> simp [joined] at e
  subst e; exact ⟨_, _, rfl⟩

theorem allJoined_nil (c) : allJoined c [] = false := by
  cases c with
  | none => decide
  | some c => revert c; decide

/-- The action brings in the last honest party. -/
def Last (c : Option Party) (h : List Action) (a : Action) : Prop := allJoined c h = false ∧ allJoined c (h ++ [a]) = true
instance (c h a) : Decidable (Last c h a) := inferInstanceAs (Decidable (_ ∧ _))

variable (D : Scenario) (M : Simulation D.C)

theorem record_old (draw : (n : Nat) → Prog S (BitVec n)) (m : Move D.C) (I : Instance D.C)
    (h : ∀ i x y, m.action = .join i x y → D.corrupt ≠ some i → (joined I.history i).isSome = true) :
    D.record M draw m I = .pure { I with history := I.history ++ [m.action] } := by
  obtain ⟨job, a, pk⟩ := m
  cases a with
  | join i x y => exact ite_eq_left (Decidable.or_iff_not_imp_left.2 (h i x y rfl))
  | _ => rfl

theorem record_eq (draw : (n : Nat) → Prog S (BitVec n)) (m : Move D.C) (I : Instance D.C) :
    ∃ p : Prog S (Instance D.C), All (fun J => J.history = I.history ++ [m.action] ∧ J.stream = I.stream) p ∧ (∀ c, AtMost c p 0) ∧
      D.record M draw m I = if Last D.corrupt I.history m.action then
        p.bind fun J => (draw (M.length m.job)).bind fun σ => .pure { J with stream := some σ.getLsbD } else p := by
  by_cases h : ∀ i x y, m.action = .join i x y → D.corrupt ≠ some i → (joined I.history i).isSome = true
  · refine ⟨.pure { I with history := I.history ++ [m.action] }, ⟨rfl, rfl⟩, fun _ => trivial, ?_⟩
    rw [record_old D M draw m I h, ite_eq_right]
    rintro ⟨a, b⟩
    rw [allJoined_iff.2 fun i hi => (joined_snoc (allJoined_iff.1 b i hi)).elim id fun ⟨x, y, e⟩ => h i x y e hi] at a
    cases a
  · obtain ⟨job, a, pk⟩ := m
    simp only [Classical.not_forall] at h
    obtain ⟨i, x, y, rfl, hi, hj⟩ := h
    have no : allJoined D.corrupt I.history = false := Bool.eq_false_iff.2 fun e => hj (allJoined_iff.1 e i hi)
    refine ⟨(bits 256).bind fun a => (bits 256).bind fun b => .pure ⟨I.history ++ [.join i x y],
      fun j => if j = i then (a, b) else I.fresh j, fun j => if j = i then pk else I.pk j, I.stream⟩,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => trivial, ?_⟩
    by_cases e : allJoined D.corrupt (I.history ++ [.join i x y]) = true <;>
      simp only [Scenario.record, Last, hi, hj, no, e, or_self, and_self, and_false, ite_true, ite_false, bind_eq, pure_eq, bind_assoc',
        pure_bind', Bool.false_eq_true]

/-! ## Callers that start few instances -/

/-- On every path, the jobs that the queries start fit into a list that extends `L` and is `ok`. -/
def FewOf (starts : S.Q → Job → Prop) (ok : List Job → Prop) : Prog S α → List Job → Prop
  | .pure _, _ => True
  | .unif _ k, L => ∀ i, FewOf starts ok (k i) L
  | .query q k, L => ∃ L', L ⊆ L' ∧ (ok L → ok L') ∧ (∀ job, starts q job → job ∈ L') ∧ ∀ r, FewOf starts ok (k r) L'

abbrev Few (starts : S.Q → Job → Prop) (N : Nat) : Prog S α → List Job → Prop := FewOf starts (·.length ≤ N)

def Signs : Job → Party → Prop | .keyGen, _ => True | .presign b _, i => i ∈ b.signers

def Starts (m : (Boxes D.C).Q) (job : Job) : Prop := m.job = job ∧ ∃ i x y, m.action = .join i x y ∧ Signs job i
def Starts' : (Needs D.C).Q → Job → Prop | .box m => Starts D m | .key _ => fun _ => False

theorem FewOf.map {st N} {p : Prog S α} {L} (h : FewOf st N p L) (f : α → β) : FewOf st N (p.bind fun a => .pure (f a)) L := by
  induction p generalizing L with
  | pure => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => obtain ⟨L', a, b, c, d⟩ := h; exact ⟨L', a, b, c, fun r => ih r (d r)⟩

theorem FewOf.anti {st N} {p : Prog S α} {L L' : List Job} (h : FewOf st N p L') (s : L ⊆ L') (l : N L → N L') :
    FewOf st N p L := by
  induction p with
  | pure => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => obtain ⟨L', a, b, c⟩ := h; exact ⟨L', List.Subset.trans s a, b ∘ l, c⟩

theorem FewOf.keys {N} {p : Prog (Needs D.C) α} {L} (h : FewOf (Starts' D) N p L) (s) :
    FewOf (Starts D) N (p.simulate (keys D.C) s) L := by
  induction p generalizing L s with
  | pure => trivial
  | unif n k ih => exact fun i => ih i (h i) s
  | query q k ih =>
    obtain ⟨L', a, b, c, d⟩ := h
    cases q with
    | box m => exact ⟨L', a, b, c, fun r => ih r (d r) s⟩
    | key name =>
      refine FewOf.anti ?_ a b
      simp only [simulate_query, E2E.keys, Group.lazily]
      split
      · exact ih _ (d _) _
      · exact fun _ => ih _ (d _) _

def Quiet (p : Prog (Needs D.C) α) : Prop :=
  ∀ {β : Type} {g : α → Prog (Needs D.C) β} {N L}, (∀ a, FewOf (Starts' D) N (g a) L) → FewOf (Starts' D) N (p.bind g) L

theorem quiet_expand (pk ses i) : Quiet D (D.expand pk ses i) := fun h => ⟨_, List.Subset.refl _, id, fun _ => False.elim, fun _ => h _⟩

theorem quiet_mask (pk r key i j) : Quiet D (D.mask pk r key i j) := fun h => by
  simp only [Scenario.mask]
  split
  · exact h _
  · exact ⟨_, List.Subset.refl _, id, fun _ => False.elim, fun _ => h _⟩

theorem quiet_mapList {f : α → Prog (Needs D.C) β} (q : ∀ a, Quiet D (f a)) (l) : Quiet D (mapList f l) := by
  induction l with
  | nil => exact fun h => h _
  | cons a l ih =>
    intro _ _ _ _ h
    simp only [mapList, bind_assoc']
    exact q a fun _ => ih fun _ => h _

def jobs (l : List (Batch × Bits)) : List Job := .keyGen :: l.map fun x => .presign x.1 x.2
def Sizes (l : List (Batch × Bits)) : Prop := ∀ x ∈ l, 1 ≤ x.1.size

theorem Sizes.le {l} (h : Sizes l) : l.length ≤ (l.map (·.1.size)).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ⟨x, y⟩ := List.forall_mem_cons.1 h
    have := ih y
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem starting_some {l l' b nonce i} (e : D.starting l b nonce i = some l') (h : Sizes l) :
    Sizes l' ∧ l ⊆ l' ∧ (l'.map (·.1.size)).sum ≤ D.qp ∧ (i ∈ b.signers → (b, nonce) ∈ l') := by
  simp only [Scenario.starting, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨one, le, -⟩, e⟩ := e
  rw [e] at le
  suffices Sizes l' ∧ l ⊆ l' ∧ (i ∈ b.signers → (b, nonce) ∈ l') from ⟨this.1, this.2.1, le, this.2.2⟩
  split at e <;> subst e
  · exact ⟨List.forall_mem_cons.2 ⟨one, h⟩, List.subset_cons_self _ _, fun _ => List.mem_cons_self⟩
  next n => exact ⟨h, List.Subset.refl _, fun x => Classical.not_not.1 fun y => n ⟨x, y⟩⟩

/-- `ok` holds of the jobs of all batches within the budget. -/
def Allows (ok : List Job → Prop) : Prop := ∀ l, Sizes l → (l.map (·.1.size)).sum ≤ D.qp → ok (jobs l)

theorem allows_length : Allows D (·.length ≤ D.qp + 1) := fun _ h l => by simpa [jobs] using Nat.le_trans h.le l

theorem few_call {ok} (hok : Allows D ok) (owner q) (s : Memory D.C) (hs : Sizes s.started) (g : (Api D.C).R q × Memory D.C → Prog (Needs D.C) β)
    (h : ∀ r s, Sizes s.started → FewOf (Starts' D) ok (g (r, s)) (jobs s.started)) :
    FewOf (Starts' D) ok ((D.parties owner q s).bind g) (jobs s.started) := by
  have same (r a b c) : FewOf (Starts' D) ok (g (r, ⟨a, s.started, b, c⟩)) (jobs s.started) := h r ⟨a, s.started, b, c⟩ hs
  cases q with
  | join job i ident =>
    cases job with
    | keyGen =>
      simp only [Scenario.parties]
      split
      · exact h _ _ hs
      · exact ⟨_, List.Subset.refl _, id, fun _ e => e.1 ▸ List.mem_cons_self, fun _ => same ..⟩
    | presign b nonce =>
      simp only [Scenario.parties]
      split
      next l _ e =>
        have ⟨sz, sub, len, mem⟩ := starting_some D e hs
        simp only [bind_eq, bind_assoc']
        refine quiet_mapList D (fun _ => quiet_expand D _ _ _) _ fun _ =>
          ⟨jobs l, List.cons_subset_cons _ (List.map_subset _ sub), fun _ => hok l sz len, ?_, fun _ => h _ ⟨_, l, _, _⟩ sz⟩
        rintro _ ⟨rfl, _, _, _, e, sg⟩
        cases e
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, mem sg, rfl⟩)
      · exact h _ _ hs
  | send | deliver => exact ⟨_, List.Subset.refl _, id, fun _ ⟨_, _, _, _, e, _⟩ => (nomatch e), fun _ => same ..⟩
  | round1 =>
    simp only [Scenario.parties]
    split
    · exact h _ _ hs
    split
    · exact h _ _ hs
    simp only [bind_eq, bind_assoc']
    exact quiet_expand D _ _ _ fun _ => quiet_mapList D (fun _ => quiet_mask D _ _ _ _ _) _ fun _ => same ..
  | round2 =>
    simp only [Scenario.parties]
    split
    · exact h _ _ hs
    simp only [bind_eq, bind_assoc']
    refine quiet_expand D _ _ _ fun _ => ?_
    split <;> exact h _ _ hs
  | sign =>
    simp only [Scenario.parties]
    split
    · exact h _ _ hs
    · exact same ..

theorem few_parties {ok} (hok : Allows D ok) (owner) (X : Prog (Api D.C) α) (s : Memory D.C) (hs : Sizes s.started) :
    FewOf (Starts' D) ok (X.simulate (D.parties owner) s) (jobs s.started) := by
  induction X generalizing s with
  | pure => trivial
  | unif n k ih => exact fun i => ih i s hs
  | query q k ih => exact few_call D hok owner q s hs _ ih

theorem few_after {st N L} {p : Prog S α} {g : α → Prog S β} (hp : AtMost (fun _ => true) p 0) (h : ∀ a, FewOf st N (g a) L) :
    FewOf st N (p.bind g) L := by
  induction p with
  | pure => exact h _
  | unif n k ih => exact fun i => ih i (hp i)
  | query q k ih => exact absurd ((atMost_query.1 hp).1 rfl) (by decide)

theorem drawOwner_quiet (c) : AtMost c (D.drawOwner (S := S)) 0 := by
  unfold Scenario.drawOwner
  split
  · exact fun _ _ _ _ _ _ _ => trivial
  · trivial

theorem fewOf_experiment {ok} (hok : Allows D ok) (strong A) : FewOf (Starts D) ok (D.experiment strong A) [.keyGen] :=
  few_after (drawOwner_quiet D _) fun owner => (FewOf.keys D (few_parties D hok owner (A (D.told owner)) {} nofun) []).map _

theorem few_experiment (strong A) : Few (Starts D) (D.qp + 1) (D.experiment strong A) [.keyGen] :=
  fewOf_experiment D (allows_length D) strong A

/-! ## The instances that all have joined -/

structure InvOf (ok : List Job → Prop) (s : Job → Instance D.C) (L full : List Job) : Prop where
  len : ok L
  nodup : full.Nodup
  sub : full ⊆ L
  all : ∀ job, allJoined D.corrupt (s job).history = true ↔ job ∈ full
  listed : ∀ job i, Signs job i → (joined (s job).history i).isSome = true → job ∈ L

abbrev Inv (N : Nat) := InvOf D (·.length ≤ N)

variable {D}

theorem length_le {a : List Job} (n : a.Nodup) : ∀ {b}, a ⊆ b → a.length ≤ b.length := by
  induction a with
  | nil => exact fun _ => Nat.zero_le _
  | cons x a ih =>
    intro b s
    have ⟨n1, n2⟩ := List.nodup_cons.1 n
    have ⟨s1, s2⟩ := List.cons_subset.1 s
    have := ih n2 (b := b.erase x) fun y hy => (List.mem_erase_of_ne fun e : y = x => n1 (e ▸ hy)).2 (s2 hy)
    rw [List.length_erase_of_mem s1] at this
    have := List.length_pos_of_mem s1
    simp only [List.length_cons]; omega

theorem Inv.le {N s L full} (h : Inv D N s L full) : full.length ≤ N := Nat.le_trans (length_le h.nodup h.sub) h.len

theorem InvOf.start {ok} (k : ok [.keyGen]) : InvOf D ok (fun _ => {}) [.keyGen] [] :=
  ⟨k, .nil, List.nil_subset _, fun _ => by simp [allJoined_nil], fun _ _ _ => nofun⟩

theorem Inv.start (N) : Inv D (N + 1) (fun _ => {}) [.keyGen] [] := InvOf.start (Nat.le_add_left _ _)

theorem honest_signer (c : Option Party) (job) : ∃ i, c ≠ some i ∧ Signs job i := by
  have two (a : Option Party) : ∃ i, c ≠ some i ∧ a ≠ some i := by
    obtain ⟨i, x, y⟩ := (by decide : ∀ a b : Party, ∃ i, a ≠ i ∧ b ≠ i) (c.getD 0) (a.getD 0)
    exact ⟨i, fun e => x (e ▸ rfl), fun e => y (e ▸ rfl)⟩
  cases job with
  | keyGen => exact (two none).imp fun _ h => ⟨h.1, trivial⟩
  | presign b _ => exact (two b.absent).imp fun _ h => ⟨h.1, by simpa [Signs, Batch.signers] using h.2⟩

theorem InvOf.step {N s L L' full} (h : InvOf D N s L full) {m : Move D.C} (sub : L ⊆ L') (len : N L → N L')
    (st : ∀ job, Starts D m job → job ∈ L') (J : Instance D.C) (e : J.history = (s m.job).history ++ [m.action]) :
    InvOf D N (update s m.job J) L' (if Last D.corrupt (s m.job).history m.action then m.job :: full else full) := by
  have here (i) (sg : Signs m.job i) (j : (joined ((s m.job).history ++ [m.action]) i).isSome = true) : m.job ∈ L' :=
    (joined_snoc j).elim (fun j => sub (h.listed _ i sg j)) fun ⟨x, y, e⟩ => st _ ⟨rfl, i, x, y, e, sg⟩
  refine ⟨len h.len, ?_, ?_, fun job => ?_, fun job i => ?_⟩
  · split
    next l => exact List.nodup_cons.2 ⟨by simp [← h.all, l.1], h.nodup⟩
    · exact h.nodup
  · split
    next l =>
      have ⟨i, x, y⟩ := honest_signer D.corrupt m.job
      exact List.cons_subset.2 ⟨here i y (allJoined_iff.1 l.2 i x), List.Subset.trans h.sub sub⟩
    · exact List.Subset.trans h.sub sub
  · by_cases c : job = m.job
    · rw [c, update_same, e]
      split
      next l => simp [l.2]
      next l => exact Iff.trans ⟨fun x => by simpa [Last, x] using l, allJoined_append _⟩ (h.all _)
    · rw [update_other _ _ c, h.all]; split <;> simp [c]
  · by_cases c : job = m.job
    · rw [c, update_same, e]; exact here i
    · rw [update_other _ _ c]; exact fun a b => sub (h.listed job i a b)

theorem streams_atMost {N} (X : Prog (Boxes D.C) α) {s L full} (h : Inv D N s L full) (few : Few (Starts D) N X L) :
    (X.simulate (D.givenStreams M) s).AtMost (fun _ => true) (N - full.length) := by
  induction X generalizing s L full with
  | pure => trivial
  | unif n k ih => exact fun i => ih i h (few i)
  | query m k ih =>
    obtain ⟨L', sub, len, st, few⟩ := few
    obtain ⟨p, all, quiet, e⟩ := record_eq D M (ask (S := Streams)) m (s m.job)
    have step := h.step sub len st
    simp only [simulate_query, Scenario.givenStreams, bind_eq, pure_eq, bind_assoc', pure_bind']
    rw [e, ← Nat.zero_add (N - _)]
    split <;> rename_i l <;> simp only [l, ite_true, ite_false] at step
    · rw [bind_assoc']
      refine (quiet _).bind_on all fun J hJ => atMost_query.2 ⟨fun _ => Nat.sub_pos_of_lt (Inv.le (step J hJ.1)), fun σ => ?_⟩
      exact ih _ (step { J with stream := some σ.getLsbD } hJ.1) (few _)
    · exact (quiet _).bind_on all fun J hJ => ih _ (step J hJ.1) (few _)

end Hybrid

theorem distinguisher_atMost (D : Scenario) (M strong A) : (D.distinguisher M strong A).AtMost (fun _ => true) (D.qp + 1) :=
  (Hybrid.streams_atMost M _ (.start D.qp) (Hybrid.few_experiment D strong A)).map _

end Faest.Rep3.E2E
