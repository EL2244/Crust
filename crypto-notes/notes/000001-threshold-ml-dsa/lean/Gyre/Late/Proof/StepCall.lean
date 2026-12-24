import Gyre.Late.Proof.StepBlank
/-! # A call of an oracle, in both games -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem pads_of_route {ρ : Record κ} {k sid d u i l y} (h : routeP ρ F Γ H E k sid d u i l = some y) : Pads ρ F Γ H E k sid d u i l y := by
  unfold routeP at h
  split at h
  · rename_i h'; cases h; exact h'.choose_spec
  · cases h

/-- The late game's pad of an honest pair, and the game of `Gyre.Engine`, agree on which pads the adversary may read. -/
theorem known_iff {ν} {ρ : Record κ} (hf : Facts F Γ H E ν ρ) {s : State κ} {s' : Engine.State p} {ω : Coins p}
    (hi : Inv ν s) (hu : Under ρ s) (hr : Rel ρ ω s s') {sid : κ.Digest} (hsid : ∃ job M obj key, .datum (.list job M obj key) sid ∈ ρ.log)
    (i : Party p) : (i, sid' ρ sid) ∈ s'.disclosed ↔ (i, sid) ∈ s.disclosed := by
  rw [hr.disclosed, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hi.disclosed _ _ hab)
    obtain ⟨hy1, -, hy3⟩ := member_idx hy
    obtain ⟨bb, hbb⟩ : ∃ bb, y.1.batch = some bb := by
      cases e' : y.1.batch with
      | none => simp [e'] at hy3
      | some bb => exact ⟨bb, rfl⟩
    have : bb.1 = b := by simpa [hbb] using hy3
    subst this
    obtain ⟨obj, hl, -⟩ := hi.joined y.1 (List.mem_of_getElem? hy1) bb.1 bb.2 hbb
    obtain ⟨j, M, o, k, h2⟩ := hsid
    rw [hf.sid_inj _ _ _ _ _ _ _ _ _ _ (log_sub hu hl) h2 e] at hab
    exact hab
  · intro h; exact ⟨(i, sid), h, rfl⟩
section
variable {Q σ σ' : Type} {R : Q → Type}
/-- The host that the translator's moves meet. -/
def engineHost (g : Tables κ) (hook' : Engine.Hook p Q R σ') (ω : Coins p) :
    (x : Engine.Move p ⊕ In κ) → Engine.State p × σ' → Prog Q R (Two (fun _ => List Fq) In.Out x × Engine.State p × σ')
  | .inl mv, t => (Engine.answer Γ H E hook' ω mv t).via fun | .inl a => call a | .inr y => pure (g.1 y)
  | .inr y, t => pure (g.2 y, t)
theorem hostE_eq (ρ : Record κ) (g : Tables κ) (hook' : Engine.Hook p Q R σ') (ω : Draws κ) (x : In κ ⊕ Move κ)
    (s : State κ × Engine.State p × σ') : hostE F Γ H E ρ g hook' ω x s =
      (fun y => (y.1.1, y.1.2, y.2)) <$> (translate ρ F Γ H E ω.2 x s.1).serve (engineHost (Γ := Γ) (H := H) (E := E) g hook' ω.1) s.2 := by
  unfold hostE engineHost; congr 2
theorem engine_hash (g : Tables κ) (hook' : Engine.Hook p Q R σ') (ω : Coins p) (y : HashIn p) (t : Engine.State p × σ') :
    engineHost (κ := κ) (Γ := Γ) (H := H) (E := E) g hook' ω (.inl (.hash y)) t = pure (List.ofFn (g.1 (.inl y)), t) := by
  simp [engineHost, Engine.answer, hashG]
theorem engine_own (g : Tables κ) (hook' : Engine.Hook p Q R σ') (ω : Coins p) (y : In κ) (t : Engine.State p × σ') :
    engineHost (κ := κ) (Γ := Γ) (H := H) (E := E) g hook' ω (.inr y) t = pure (g.2 y, t) := rfl
end
section
variable {Q σ σ' : Type} {R : Q → Type}
theorem pad_route_none {ν} {ρ : Record κ} (hS : Sane ν ρ) {sid d u i l y} (h : routeP ρ F Γ H E none sid d u i l = some y) :
    i ∉ p.C ∧ l ∉ p.C ∧ (∃ job M obj key, .datum (.list job M obj key) sid ∈ ρ.log) ∧ y.1 = sid' ρ sid ∧ y.2.2.2.2.1 = i ∧ y.2.2.2.2.2 = l := by
  obtain ⟨j, x, hx, W, hW, rest, V, G, v, a, ha, hj, hi, hl, -, -, -, hk, -, -, -, hy⟩ := pads_of_route h
  obtain ⟨hx1, hx2, hx3⟩ := member_idx hx
  have hjC := (hS.2.1.honest _ _ hx1).1
  rw [hx2] at hjC
  have haC : a ∉ p.C := by intro hC; simp [hC] at hk
  obtain ⟨b, hb⟩ : ∃ b, x.1.batch = some b := by
    cases e : x.1.batch with
    | none => simp [e] at hx3
    | some b => exact ⟨b, rfl⟩
  have hb1 : b.1 = sid := by simpa [hb] using hx3
  obtain ⟨obj, hl', -⟩ := hS.2.1.joined x.1 (List.mem_of_getElem? hx1) b.1 b.2 hb
  refine ⟨?_, ?_, ⟨_, _, _, _, hb1 ▸ hl'⟩, by rw [hy], by rw [hy], by rw [hy]⟩
  · rw [hi]; rcases min_choice a j with e | e <;> rw [e] <;> assumption
  · rw [hl]; rcases max_choice a j with e | e <;> rw [e] <;> assumption
theorem pad_route_some {ν} {ρ : Record κ} (hS : Sane ν ρ) {k sid d u i l y} (h : routeP ρ F Γ H E (some k) sid d u i l = some y) :
    (i ∈ p.C ∨ l ∈ p.C) ∧ y.2.2.2.2.1 = i ∧ y.2.2.2.2.2 = l := by
  obtain ⟨j, x, hx, W, hW, rest, V, G, v, a, ha, hj, hi, hl, -, -, -, hk, -, -, -, hy⟩ := pads_of_route h
  have haC : a ∈ p.C := by by_contra hC; simp [hC] at hk
  refine ⟨?_, by rw [hy], by rw [hy]⟩
  rcases le_total a j with e | e
  · left; rw [hi, min_eq_left e]; exact haC
  · right; rw [hl, max_eq_left e]; exact haC

/-- The relation of `Step` after one call. -/
def StepRel {β : Type} (ρ : Record κ) (ω : Coins p) (Z : State κ → σ → σ' → Prop) (y : β × State κ × σ) (y' : β × State κ × Engine.State p × σ') : Prop :=
  Under ρ y.2.1 ∨ Under ρ y'.2.1 → y.1 = y'.1 ∧ y'.2.1 = y.2.1.blank ∧ Rel ρ ω y.2.1 y'.2.2.1 ∧ Z y.2.1 y.2.2 y'.2.2.2
theorem stepRel_same {β : Type} {ρ : Record κ} {ω : Coins p} {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Engine.State p} {z z'}
    (hr : Rel ρ ω s s') (hZ : Z s z z') (v : β) : StepRel ρ ω Z (v, s, z) (v, s.blank, s', z') := fun _ => ⟨rfl, rfl, hr, hZ⟩
/-- A call of an oracle. -/
theorem step_call {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ) (ω : Coins p)
    (hook : Hook κ Q R σ) (hook' : Engine.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Engine.State p} {z z'}
    (hi : Inv ν s) (hu : Under ρ s) (hr : Rel ρ ω s s') (hZ : Z s z z') (x : In κ) :
    Twin (StepRel ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inl x) (s, z)) (hostE F Γ H E ρ g hook' (ω, ν) (.inl x) (s.blank, s', z')) := by
  have done : ∀ v : x.Out, Twin (StepRel ρ ω Z) (pure (v, s, z) : Prog Q R (x.Out × State κ × σ)) (pure (v, s.blank, s', z')) :=
    fun v => .ret (stepRel_same hr hZ v)
  rw [hostE_eq]
  cases x with
  | pad k sid d u i l =>
    cases k with
    | none =>
      by_cases hd : (i, sid) ∈ s.disclosed ∨ (l, sid) ∈ s.disclosed
      · cases hro : routeP ρ F Γ H E none sid d u i l with
        | none =>
          simpa [hostL, answer, translate, shadow, hd, below, fetch, hro, own, engine_own, table] using done (g.2 (.pad none sid d u i l))
        | some y =>
          obtain ⟨hiC, hlC, hsid, hy1, hy2, hy3⟩ := pad_route_none hS hro
          have hk : (y.2.2.2.2.1 ∈ p.C ∨ (y.2.2.2.2.1, y.1) ∈ s'.disclosed) ∨ (y.2.2.2.2.2 ∈ p.C ∨ (y.2.2.2.2.2, y.1) ∈ s'.disclosed) := by
            rw [hy1, hy2, hy3, known_iff hf hi hu hr hsid, known_iff hf hi hu hr hsid]; tauto
          simpa [hostL, answer, translate, shadow, hd, below, fetch, hro, move, engineHost, Engine.answer, hk, padOf, table] using
            done (g.1 (.inr y))
      · simpa [hostL, answer, translate, shadow, hd] using done 0
    | some k =>
      cases hro : routeP ρ F Γ H E (some k) sid d u i l with
      | none => simpa [hostL, answer, translate, shadow, below, fetch, hro, own, engine_own, table] using done (g.2 (.pad (some k) sid d u i l))
      | some y =>
        obtain ⟨hC, hy2, hy3⟩ := pad_route_some hS hro
        have hk : (y.2.2.2.2.1 ∈ p.C ∨ (y.2.2.2.2.1, y.1) ∈ s'.disclosed) ∨ (y.2.2.2.2.2 ∈ p.C ∨ (y.2.2.2.2.2, y.1) ∈ s'.disclosed) := by
          rw [hy2, hy3]; tauto
        simpa [hostL, answer, translate, shadow, below, fetch, hro, move, engineHost, Engine.answer, hk, padOf, table] using done (g.1 (.inr y))
  | challenge a =>
    cases hro : routeG ρ a with
    | none => simpa [hostL, answer, translate, shadow, below, fetch, hro, own, engine_own, table] using done (g.2 (.challenge a))
    | some y =>
      have := done (g.1 (.inl y))
      simp only [hostL, answer, translate, shadow, below, fetch, hro, Option.elim, move, via_map, via_call, serve_map, serve_call,
        engine_hash, map_pure, table] at this ⊢
      rw [read_ofFn]; simpa using this
  | hash n => simpa [hostL, answer, translate, shadow, below, fetch, own, engine_own, table] using done (g.2 (.hash n))
  | kappa k sid i l => simpa [hostL, answer, translate, shadow, below, fetch, own, engine_own, table] using done (g.2 (.kappa k sid i l))
  | stream k sid i l => simpa [hostL, answer, translate, shadow, below, fetch, own, engine_own, table] using done (g.2 (.stream k sid i l))
end
end Gyre.Late
