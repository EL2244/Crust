import Refine.SeedEngineFirm.Proof.Mirror.Bent
/-! # Firm plans have mirrors, and mirrors keep the rules on places -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
namespace Mirror
variable {P : Plan} {b : Bool}

theorem bent_isShown (h : Mirrored P) {p ring c} (f : IsShown P p ring c) : IsShown (bent P b) p ring c ∧ shown (bent P b) p = shown P p := by
  obtain ⟨l, e⟩ := bent_shownLow (b := b) h f.1
  exact ⟨⟨l, e ▸ f.2⟩, e⟩
theorem bent_stepOk (h : Mirrored P) {p} (k : StepOk P p) : StepOk (bent P b) p := by
  have e1 : preparers (bent P b) = preparers P := by cases b <;> rfl
  have e2 : rounds (bent P b) = rounds P := by cases b <;> rfl
  have e3 : (bent P b).firm = P.firm := by cases b <;> rfl
  have e4 : allTargets (bent P b) = allTargets P := by cases b <;> rfl
  have all {X Y : Prop} (x : X) (e : Y ↔ X := by
    simp only [WideStep, FormOk, StarOk, SideOk, DotFits, FromSmall, IsWire, bent_step, bent_len, bent_ring, bent_count, bent_ready, bent_drawn,
      bent_low, bent_shown, bent_region, bent_terms, bent_folds, bent_bits, e1, e2, e3]) : Y := e.2 x
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19⟩ := k
  refine ⟨all k1, all k2, all k3, all k4, all k5, all k6, all k7, all k8, all k9, all k10, all k11, all k12, all k13, all k14, fun u hu => ?_, all k16,
    all k17, all k18, ?_⟩
  · rw [bent_step] at hu ⊢
    obtain ⟨a, e⟩ := bent_isShown (b := b) h (k15 u hu).1
    exact ⟨a, e ▸ (k15 u hu).2⟩
  · simp only [bent_step, bent_shown, bent_ready, e3, e4]
    split at k19
    case h_7 =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, v, hv, a⟩ := k19
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, v, hv, (bent_isShown h a).1⟩
    all_goals exact k19
/-- The plan of a mirror keeps the rules of plans, unless a shadow has values of a set. -/
theorem bent_framed (h : Mirrored P) (hs : b = true → ∀ w U, (node P w).op ≠ .OfSet U) : Framed (bent P b) := by
  have two := h.served.2.2
  have len : (bent P b).publics.val.length ≤ 2 * P.publics.val.length := by rw [bent_publics h]; cases b <;> simp <;> omega
  obtain ⟨l1, l2, -, l4⟩ := h.framed.lengths
  refine ⟨by simpa using h.framed.terms, by cases b <;> exact h.framed.parties, ⟨by rwa [bent_len], by simpa using l2, by omega, by cases b <;> exact l4⟩,
    fun w hw => (bent_near h (bent_len ▸ hw) fun c => hs c w).rules, fun p hp => bent_stepOk h (h.framed.steps p (by simpa using hp)), fun p hp => ?_,
    by cases b <;> exact h.framed.rounds⟩
  by_cases c : p < P.publics.val.length
  · rw [(bent_shownLow h c).2]; exact h.framed.publics p c
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + P.publics.val.length := ⟨p - P.publics.val.length, by omega⟩
    cases b
    · rw [(bent_shownHigh h (by omega)).2]; exact h.framed.publics q (by omega)
    · exact absurd hp c
theorem kept_mem {w p a} (e : keptAs P w = some (p, a)) : p < P.steps.val.length ∧ (w, a) ∈ keptBy (step P p) := by
  obtain ⟨⟨p', z⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨m, c⟩ := List.mem_filter.1 (List.mem_of_getLast? e1)
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, decide_eq_true_eq] at m c e2
  obtain ⟨p, hp, ⟨w', a'⟩, m, rfl, rfl⟩ := m
  obtain ⟨rfl, rfl⟩ := e2
  exact ⟨hp, c ▸ m⟩

end Mirror

theorem firmMirrored_holds : FirmMirrored := by
  intro P h
  have firm {n r} (f : FirmRing n r) : Served r := by
    rcases f with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> simp [Served]
  refine ⟨h.toFramed, ⟨h.draw.1, fun w r a hw e => ?_⟩, ⟨fun n m => firm (h.rings.2 n m), fun u m => ?_, by have := h.size.2.2.1; rw [cap_eq]; omega⟩,
    fun w ⟨p, a⟩ e => ?_⟩
  · have ok := (h.nodes w hw).2.2.2.2
    rw [e] at ok
    have m : region P r.val ∈ P.regions.val := region_eq ok.1 ▸ List.getElem_mem _
    rcases h.draw.2 _ m with c | c | c | c
    exacts [.inl c, .inr (.inl c), .inr (.inr (.inl c)), .inr (.inr (.inr (.inl ⟨c, h.ends _ m⟩)))]
  · rcases h.shown u m with (c | c | c | c) | (c | c) | ⟨n, c | c⟩ <;> simp [Served, c]
  · obtain ⟨hp, m⟩ := Mirror.kept_mem e
    obtain ⟨-, -, -, z, mask, also⟩ := h.places _ (step_eq hp ▸ List.getElem_mem hp)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k1, -, k2, -, -, -, -, kind⟩ := h.steps _ hp
    rcases List.mem_append.1 m with m | m
    · simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at m
      obtain ⟨o, eo, c, ec, rfl, rfl⟩ := m
      have fin (k : (step P p).kind ≠ .Open) n : (node P o.val).ring ≠ .Z n := fun c => k (z n ((k2 o eo).2.1 ▸ c)).1
      refine ⟨mask c ec o eo, ?_⟩
      split at kind <;> rename_i k
      · obtain ⟨-, -, -, _, o', _, -, e', -, s, -⟩ := kind
        exact ⟨Option.some.inj (eo.symm.trans e') ▸ s, fin (by simp [k])⟩
      · simp [eo] at kind
      · obtain ⟨⟨_, o', _, -, e', -, s, -⟩, -⟩ := kind
        exact ⟨Option.some.inj (eo.symm.trans e') ▸ s, fin (by simp [k])⟩
      all_goals simp [eo] at kind
    · obtain ⟨c, hc, ec⟩ := List.mem_map.1 m
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ec
      obtain ⟨k, -, -, w, -, s, -⟩ := k1.2 c hc
      exact ⟨also c hc, s, fun n c => by simpa [k] using (z n (w.2.1 ▸ c)).1⟩

end Refine.SeedEngineFirm.Proof
