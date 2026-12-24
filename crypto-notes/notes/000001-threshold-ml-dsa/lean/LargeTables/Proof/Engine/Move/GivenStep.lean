import LargeTables.Proof.Engine.Tests.KeptProof
import LargeTables.Proof.Engine.Facts.Later

/-! # What a step does to given wires, memory and outputs -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' : Pub G} {τ τ' : Log G}

variable (C') in
structure Outline (s : Pub G) (τ : Log G) (s' : Pub G) (τ' : Log G) : Prop where
  runs : ∀ j n p' a', s'.runs j n = some (p', a') → (∃ p a, s.runs j n = some (p, a) ∧ p'.L.prog = p.L.prog ∧ p'.L.given = p.L.given ∧ p'.fake = p.fake) ∨
    ∃ y rid priv, p' = s.born C' j y rid priv ∧ ∀ ρ w, (y.prog.given j s.store (s.memory j) ρ w).isSome
  memory : s'.memory = s.memory ∨ ∃ i p S r, ⟨.result i p S (s'.made p.L.now), r⟩ ∈ τ' ∧ s'.memory = update s.memory i (update (s.memory i) p.L.now r)
  firsts : ∀ Pr S y m, ⟨.first Pr S y, m⟩ ∈ τ' → ⟨.first Pr S y, m⟩ ∈ τ ∨ ∃ j n p a, s.runs j n = some (p, a) ∧ Pr = p.L.prog ∧ y = s.given Pr
  results : ∀ j p S made r, ⟨.result j p S made, r⟩ ∈ τ' → ⟨.result j p S made, r⟩ ∈ τ ∨
    (made = s'.made p.L.now ∧ p.L.taken = p.L.levels + 4 ∧ s'.first p.L.rid ≠ none)
  first : ∀ rid, s'.first rid ≠ none → s.first rid ≠ none ∨ ∃ Pr S y m j p S' made r, ⟨.first Pr S y, m⟩ ∈ τ' ∧ ⟨.result j p S' made, r⟩ ∈ τ' ∧
    S'.runs = S.runs ∧ p.L.rid = rid
  made : ∀ g m, s'.made g = some m → s.made g = some m ∨ ∃ Pr S y, ⟨.first Pr S y, some m⟩ ∈ τ'
  store : ∀ ρ l y, s'.store ρ l = some y → s.store ρ l = some y ∨ (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ l) - 1) y
theorem keep_runs {f : G.H → ℕ → Option (Past G × Status)} {i n p a p₁ a₁} (h : f i n = some (p, a))
    (e : p₁.L.prog = p.L.prog ∧ p₁.L.given = p.L.given ∧ p₁.fake = p.fake) {j m p' a'} (h' : put f i n (some (p₁, a₁)) j m = some (p', a')) :
    ∃ p a, f j m = some (p, a) ∧ p'.L.prog = p.L.prog ∧ p'.L.given = p.L.given ∧ p'.fake = p.fake := by
  rcases put_cases f i n (some (p₁, a₁)) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩
  · cases x.symm.trans h'; exact ⟨p, a, h, e⟩
  · exact ⟨p', a', x ▸ h', rfl, rfl, rfl⟩
/-- A step that adds messages and tests alone to the log, and leaves memory, outputs and the store. -/
theorem Outline.plain (runs : ∀ j n p' a', s'.runs j n = some (p', a') → (∃ p a, s.runs j n = some (p, a) ∧ p'.L.prog = p.L.prog ∧ p'.L.given = p.L.given ∧
      p'.fake = p.fake) ∨ ∃ y rid priv, p' = s.born C' j y rid priv ∧ ∀ ρ w, (y.prog.given j s.store (s.memory j) ρ w).isSome)
    (a : s'.memory = s.memory) (b : s'.first = s.first) (c : s'.made = s.made) (d : s'.store = s.store)
    (e : ∀ x ∈ τ', x ∈ τ ∨ (∃ j p S, x.1 = .send j p S) ∨ ∃ j p S r, x.1 = .test j p S r) : Outline C' s τ s' τ' :=
  ⟨runs, .inl a, fun _ _ _ _ h => .inl ((e _ h).resolve_right (by simp)), fun _ _ _ _ _ h => .inl ((e _ h).resolve_right (by simp)),
    fun _ h => .inl (b ▸ h), fun _ _ h => .inl (c ▸ h), fun _ _ _ h => .inl (d ▸ h)⟩
theorem outline {c r} (h : Step C C' X s τ c r s' τ') : Outline C' s τ s' τ' := by
  have same : ∀ j n p' a', s.runs j n = some (p', a') → (∃ p a, s.runs j n = some (p, a) ∧ p'.L.prog = p.L.prog ∧ p'.L.given = p.L.given ∧
      p'.fake = p.fake) ∨ ∃ y rid priv, p' = s.born C' j y rid priv ∧ ∀ ρ w, (y.prog.given j s.store (s.memory j) ρ w).isSome :=
    fun _ _ p a h => .inl ⟨p, a, h, rfl, rfl, rfl⟩
  cases h with
  | hash | fix | draw | drawNo | startNo | idle | result => exact .plain same rfl rfl rfl rfl fun _ h => .inl h
  | store ρ l y =>
    refine { Outline.plain (C' := C') (s' := s) (τ' := τ) same rfl rfl rfl rfl fun _ h => .inl h with store := fun ρ' l' y' h => ?_ }
    simp only [Store.put] at h
    split_ifs at h with d
    · by_cases e : ρ' = ρ
      · subst e
        rw [update_self] at h
        by_cases e : l' = l
        · subst e; rw [update_self] at h; cases h; exact .inr d.2
        · rw [update_of_ne e] at h; exact .inl h
      · rw [update_of_ne e] at h; exact .inl h
    · exact .inl h
  | start i x priv y rid m p s₁ _ _ some _ ep e =>
    subst e
    refine .plain (fun j n p' a' h => ?_) rfl rfl rfl rfl fun x hx => by simpa using (List.mem_append.1 hx).imp_right fun h => by simp [List.mem_singleton.1 h]
    rcases put_cases s.runs i (s.salts.count i) (Option.some (p, .live)) j n with ⟨rfl, rfl, x⟩ | ⟨-, x⟩
    · cases x.symm.trans h; exact .inr ⟨y, rid, priv, ep, some⟩
    · exact same _ _ _ _ (x.symm.trans h)
  | undue i n e p r => exact .plain (fun _ _ _ _ h => .inl (keep_runs r ⟨rfl, rfl, rfl⟩ h)) rfl rfl rfl rfl fun _ h => .inl h
  | failed i n e p b r =>
    exact .plain (fun _ _ _ _ h => .inl (keep_runs r ⟨rfl, rfl, rfl⟩ h)) rfl rfl rfl rfl fun x hx =>
      (List.mem_append.1 hx).imp_right fun h => .inr ⟨_, _, _, _, congrArg (·.1) (List.mem_singleton.1 h)⟩
  | stopped i n e p b s₁ r _ _ k =>
    rw [k.frame]
    exact .plain (fun _ _ _ _ h => .inl (keep_runs r ⟨rfl, rfl, rfl⟩ h)) rfl rfl rfl rfl fun x hx =>
      (List.mem_append.1 hx).imp_right fun h => .inr ⟨_, _, _, _, congrArg (·.1) (List.mem_singleton.1 h)⟩
  | sent i n e p b L s₁ m s₂ r _ _ k _ e₂ =>
    have nx := k.next
    have fr := k.frame
    subst e₂
    generalize (s₁.went C i n (p.next L)).snap (p.next L) = S at m ⊢
    rw [fr]
    refine .plain (fun _ _ _ _ h => .inl (keep_runs (p₁ := p.next L) r ⟨nx.1, nx.2.2.2.1, rfl⟩ h)) rfl rfl rfl rfl fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (h | h) | h
    exacts [.inl h, .inr (.inr ⟨_, _, _, _, congrArg (·.1) h⟩), .inr (.inl ⟨_, _, _, congrArg (·.1) h⟩)]
  | first i n e p b L s₁ s₂ m r run _ _ k tk e₂ f =>
    have nx := k.next
    have e₁ : s₂.runs = put s.runs i n (some (p.next L, .passed)) ∧ s₂.memory = s.memory ∧ s₂.first = s.first ∧ s₂.made = s.made ∧ s₂.store = s.store := by
      rw [e₂, k.frame]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := e₁
    have gv : s₂.given L.prog = s.given L.prog := by unfold Pub.given Pub.outs; rw [a₄, a₅]
    refine ⟨fun _ _ _ _ h => .inl (keep_runs (p₁ := p.next L) run ⟨nx.1, nx.2.2.2.1, rfl⟩ (a₁ ▸ h)), .inr ⟨i, p.next L, _, r, List.mem_append_right _ (List.mem_singleton_self _), a₂ ▸ rfl⟩,
      fun Pr S y m' h => ?_, fun j q S made r' h => ?_, fun rid h => ?_, fun g m' h => ?_, fun _ _ _ h => .inl (a₅ ▸ h)⟩
    · simp only [List.mem_append, List.mem_singleton, Sigma.mk.injEq, Peek.first.injEq, reduceCtorEq, false_and, or_false] at h
      rcases h with h | ⟨⟨rfl, -, rfl⟩, -⟩
      exacts [.inl h, .inr ⟨i, n, p, _, run, nx.1, gv⟩]
    · simp only [List.mem_append, List.mem_singleton, Sigma.mk.injEq, Peek.result.injEq, reduceCtorEq, false_and, or_false] at h
      rcases h with h | ⟨⟨rfl, rfl, -, rfl⟩, -⟩
      exacts [.inl h, .inr ⟨rfl, tk, by simp [Pub.kept, Pub.opened]⟩]
    · by_cases c : rid = L.rid
      · exact .inr ⟨_, _, _, m, i, p.next L, _, _, r, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
          List.mem_append_right _ (List.mem_singleton_self _), rfl, c.symm⟩
      · exact .inl (by simpa [Pub.kept, Pub.opened, Past.next, update_of_ne c, a₃] using h)
    · by_cases c : g = L.now
      · subst c
        simp only [Pub.kept, Pub.opened, Past.next, update_self, a₄] at h
        cases x : s.made L.now with
        | none => rw [x, Option.none_or] at h; subst h; exact .inr ⟨_, _, _, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
        | some o => rw [x, Option.some_or] at h; exact .inl h
      · exact .inl (by simpa [Pub.kept, Pub.opened, Past.next, update_of_ne c, a₄] using h)
  | later i n e p b L s₁ s₂ r run _ _ k tk e₂ f =>
    have nx := k.next
    have e₁ : s₂.runs = put s.runs i n (some (p.next L, .passed)) ∧ s₂.memory = s.memory ∧ s₂.first = s.first ∧ s₂.made = s.made ∧ s₂.store = s.store := by
      rw [e₂, k.frame]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := e₁
    refine ⟨fun _ _ _ _ h => .inl (keep_runs (p₁ := p.next L) run ⟨nx.1, nx.2.2.2.1, rfl⟩ (a₁ ▸ h)), .inr ⟨i, p.next L, _, r, List.mem_append_right _ (List.mem_singleton_self _), a₂ ▸ rfl⟩,
      fun Pr S y m' h => ?_, fun j q S made r' h => ?_, fun rid h => .inl (a₃ ▸ h), fun g m' h => .inl (a₄ ▸ h), fun _ _ _ h => .inl (a₅ ▸ h)⟩
    · simpa only [List.mem_append, List.mem_singleton, Sigma.mk.injEq, reduceCtorEq, false_and, or_false, true_or] using Or.inl h
    · simp only [List.mem_append, List.mem_singleton, Sigma.mk.injEq, Peek.result.injEq, reduceCtorEq, false_and, or_false] at h
      rcases h with h | ⟨⟨rfl, rfl, -, rfl⟩, -⟩
      exacts [.inl h, .inr ⟨rfl, tk, f⟩]

end LargeTables.Engine.Move
