import Lang.PrintOnce
import Lang.Heap
/-! The lists of procedures and tables that are printed hold all that is called or read. -/
namespace Threshold.Lang
variable {L : List Proc}

theorem beq_name {p q : Proc} (h : (p == q) = true) : p.head.name = q.head.name := by
  obtain ⟨⟨n, _, _, _, _⟩, _, _⟩ := p
  obtain ⟨⟨m, _, _, _, _⟩, _, _⟩ := q
  have h1 : instBEqProc.beq _ _ = true := h
  simp only [instBEqProc.beq, Bool.and_eq_true] at h1
  have h2 : instBEqHead.beq _ _ = true := h1.1
  simp only [instBEqHead.beq, Bool.and_eq_true] at h2
  exact eq_of_beq h2.1
theorem mem_add {α : Type} [BEq α] {l : List α} {x y : α} (h : y ∈ l) : y ∈ add l x := by
  unfold add; split
  · exact h
  · exact List.mem_append_left _ h
theorem of_mem_add {α : Type} [BEq α] {l : List α} {x y : α} (h : y ∈ add l x) : y ∈ l ∨ y = x := by
  unfold add at h; split at h
  · exact .inl h
  · exact (List.mem_append.1 h).imp_right List.mem_singleton.1
theorem self_add (n : (L.map (·.head.name)).Nodup) {l : List Proc} (hl : ∀ p ∈ l, p ∈ L) {x : Proc} (hx : x ∈ L) : x ∈ add l x := by
  unfold add; split
  · next c =>
    obtain ⟨y, hy, e⟩ := List.contains_iff_exists_mem_beq.1 c
    rw [inj_on n x hx y (hl y hy) (beq_name e)]; exact hy
  · simp
/-- All that a member of l calls is in l. -/
def Shut (l : List Proc) : Prop := ∀ p ∈ l, ∀ q ∈ p.body.direct, q ∈ l
theorem procs_shut (n : (L.map (·.head.name)).Nodup) (h2 : ∀ p ∈ L, ∀ q ∈ p.body.direct, q ∈ L) (s : Stmt)
    (hs : ∀ q ∈ s.direct, q ∈ L) (l : List Proc) (h : Part l L) (k : Shut l) :
    Shut (s.procs l) ∧ (∀ p ∈ l, p ∈ s.procs l) ∧ ∀ q ∈ s.direct, q ∈ s.procs l := by
  induction s generalizing l with
  | seq a b iha ihb | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append] at hs
    have ha := fun q hq => hs q (.inl hq)
    obtain ⟨a1, a2, a3⟩ := iha ha l h k
    obtain ⟨b1, b2, b3⟩ := ihb (fun q hq => hs q (.inr hq)) _ (procs_part h2 a ha l h) a1
    exact ⟨b1, fun p hp => b2 p (a2 p hp), fun q hq => (List.mem_append.1 hq).elim (fun x => b2 q (a3 q x)) (b3 q)⟩
  | «for» i lo hi b ih => exact ih hs l h k
  | call g body res x args arrs ih =>
    have m := hs _ (List.mem_singleton.2 rfl)
    obtain ⟨a1, a2, a3⟩ := ih (h2 _ m) l h k
    refine ⟨fun p hp q hq => mem_add ?_, fun p hp => mem_add (a2 p hp), fun q hq => ?_⟩
    · rcases of_mem_add hp with hp | rfl
      · exact a1 p hp q hq
      · exact a3 q hq
    · rw [List.mem_singleton.1 hq]; exact self_add n (procs_part h2 body (h2 _ m) l h).2 m
  | _ => exact ⟨k, fun _ h => h, nofun⟩
theorem fold_shut (n : (L.map (·.head.name)).Nodup) (h2 : ∀ p ∈ L, ∀ q ∈ p.body.direct, q ∈ L) (E : List Proc)
    (hE : ∀ p ∈ E, ∀ q ∈ p.body.direct, q ∈ L) (l : List Proc) (h : Part l L) (k : Shut l) :
    let r := E.foldl (fun l p => p.body.procs l) l
    Part r L ∧ Shut r ∧ (∀ p ∈ l, p ∈ r) ∧ ∀ p ∈ E, ∀ q ∈ p.body.direct, q ∈ r := by
  induction E generalizing l with
  | nil => exact ⟨h, k, fun _ h => h, nofun⟩
  | cons e E ih =>
    have he := hE e List.mem_cons_self
    obtain ⟨a1, a2, a3⟩ := procs_shut n h2 _ he l h k
    obtain ⟨b0, b1, b2, b3⟩ := ih (fun p hp => hE p (List.mem_cons_of_mem _ hp)) _ (procs_part h2 _ he l h) a1
    refine ⟨b0, b1, fun p hp => b2 p (a2 p hp), fun p hp q hq => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact b2 q (a3 q hq)
    · exact b3 p hp q hq
theorem fold_add (u l : List Table) : (∀ t ∈ l, t ∈ u.foldl add l) ∧ ∀ t ∈ u, t ∈ u.foldl add l := by
  induction u generalizing l with
  | nil => exact ⟨fun _ h => h, nofun⟩
  | cons a u ih =>
    refine ⟨fun t ht => (ih _).1 t (mem_add ht), fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · refine (ih _).1 t ?_
      unfold add; split
      · next c => exact List.contains_iff_mem.1 c
      · simp
    · exact (ih _).2 t ht

theorem then_ok {α β : Type} {x : Chk α} {f : α → Chk β} {b : β} (h : x >>= f = .ok b) : ∃ a, f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, h⟩
theorem check_lists {E : List Proc} {P : Program} (h : Program.check E = .ok P) :
    P = ⟨((E.foldl (fun l p => p.body.procs l) [] ++ E).flatMap (·.tables)).foldl add [], E.foldl (fun l p => p.body.procs l) [], E⟩ := by
  unfold Program.check at h
  simp only [List.foldl_nil, List.forIn_nil] at h
  obtain ⟨_, h⟩ := then_ok h
  obtain ⟨_, h⟩ := then_ok h
  have k : ∀ (c : Prop) [Decidable c] (x y : Chk Program), (if c then (throw "two tables or procedures share a name" : Chk Unit) >>= fun _ => x else y) = .ok P →
      y = .ok P := fun c _ x y e => by
    by_cases hc : c
    · rw [if_pos hc] at e; cases e
    · rwa [if_neg hc] at e
  obtain ⟨_, h⟩ := then_ok (k _ _ _ h)
  exact (Except.ok.inj h).symm
theorem check_parts {E : List Proc} {T : List Table} {P : Program} (h : Program.check E = .ok P)
    (h2 : ∀ p ∈ L ++ E, ∀ q ∈ p.body.direct, q ∈ L) (h4 : ∀ p ∈ L ++ E, ∀ t ∈ p.tables, t ∈ T) (n : (L.map (·.head.name)).Nodup) :
    P.entries = E ∧ Part P.procs L ∧ Part P.tables T ∧
      ∀ p ∈ P.procs ++ E, (∀ q ∈ p.body.direct, q ∈ P.procs) ∧ ∀ t ∈ p.tables, t ∈ P.tables := by
  obtain ⟨a, b, -, d⟩ := fold_shut n (fun p hp => h2 p (List.mem_append_left E hp)) E (fun p hp => h2 p (List.mem_append_right L hp)) []
    (Part.nil L) nofun
  rw [check_lists h]
  have sub : ∀ p ∈ E.foldl (fun l p => p.body.procs l) [] ++ E, p ∈ L ++ E := fun p hp =>
    List.mem_append.2 ((List.mem_append.1 hp).imp (a.2 p) id)
  refine ⟨rfl, a, (Part.nil T).fold _ fun t ht l hl => hl.add (have ⟨p, hp, ht⟩ := List.mem_flatMap.1 ht; h4 p (sub p hp) t ht),
    fun p hp => ⟨fun q hq => (List.mem_append.1 hp).elim (fun x => b p x q hq) (fun x => d p x q hq),
      fun t ht => (fold_add _ []).2 t (List.mem_flatMap.2 ⟨p, hp, ht⟩)⟩⟩
end Threshold.Lang
