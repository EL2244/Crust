import Gyre.Records.Late.Proof.StepBlank
/-! # A call of an oracle, in both games -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem pads_of_route {ρ : Record κ} {k sid d u i l y} (h : routeP ρ F Γ H E k sid d u i l = some y) : Pads ρ F Γ H E k sid d u i l y := by
  unfold routeP at h
  split at h
  · rename_i h'; cases h; exact h'.choose_spec
  · cases h

/-- A member that has disclosed in the late game has disclosed in the game of `Gyre.Reshare`. -/
theorem known_of {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) {s : State κ} {s' : Reshare.State p} {ω : Coins p}
    (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') {sid : κ.Digest} {job M obj key}
    (hl : .datum (.list job M obj key) sid ∈ ρ.log) {b : Party p} (hb : b ∈ job.com.members) (hd : (num job.com b, sid) ∈ s.disclosed) :
    (b, sid' ρ sid) ∈ s'.disclosed := by
  obtain ⟨j, y, hy, e⟩ := hi.disclosed _ _ hd
  obtain ⟨hy1, hy2, hy3⟩ := member_idx hy
  obtain ⟨M', hM'⟩ := batch_of_map hy3
  have hym := List.mem_of_getElem? hy1
  obtain ⟨obj', hl', -⟩ := hi.joined y.1 hym sid M' hM'
  have hj := hS.2.2.1 _ _ _ hl (log_sub hu hl')
  simp only [Datum.list.injEq] at hj
  obtain ⟨hok, -, hmem, -⟩ := hi.sound y.1 hym
  rw [← hj.1, hy2] at hmem
  rw [← hj.1] at e hok
  obtain rfl := num_inj hok hb hmem e
  exact (hr.disclosed _ _).2 ⟨sid, rfl, by rw [Option.mem_def.1 hy]; rfl, by rw [hf.comOf_eq _ _ _ _ _ hl]; exact hd⟩
section
variable {Q σ σ' : Type} {R : Q → Type}
/-- The host that the translator's moves meet. -/
def engineHost (g : Tables κ) (hook' : Reshare.Hook p Q R σ') (ω : Coins p) :
    (x : Reshare.Move p ⊕ In κ) → Reshare.State p × σ' → Prog Q R (Two (fun _ => List Fq) In.Out x × Reshare.State p × σ')
  | .inl mv, t => (Reshare.answer Γ H E hook' ω mv t).via fun | .inl a => call a | .inr y => pure (g.1 y)
  | .inr y, t => pure (g.2 y, t)
theorem hostE_eq (ρ : Record κ) (g : Tables κ) (hook' : Reshare.Hook p Q R σ') (ω : Draws κ) (x : In κ ⊕ Move κ)
    (s : State κ × Reshare.State p × σ') : hostE F Γ H E ρ g hook' ω x s =
      (fun y => (y.1.1, y.1.2, y.2)) <$> (translate ρ F Γ H E ω.2 x s.1).serve (engineHost (Γ := Γ) (H := H) (E := E) g hook' ω.1) s.2 := by
  unfold hostE engineHost; congr 2
theorem engine_hash (g : Tables κ) (hook' : Reshare.Hook p Q R σ') (ω : Coins p) (y : HashIn p) (t : Reshare.State p × σ') :
    engineHost (κ := κ) (Γ := Γ) (H := H) (E := E) g hook' ω (.inl (.hash y)) t = pure (List.ofFn (g.1 (.inl y)), t) := by
  simp [engineHost, Reshare.answer, Reshare.hashG]
theorem engine_own (g : Tables κ) (hook' : Reshare.Hook p Q R σ') (ω : Coins p) (y : In κ) (t : Reshare.State p × σ') :
    engineHost (κ := κ) (Γ := Γ) (H := H) (E := E) g hook' ω (.inr y) t = pure (g.2 y, t) := rfl
end
section
variable {Q σ σ' : Type} {R : Q → Type}
/-- The pad that a route reaches is one that the translator may read. -/
theorem pad_known {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) {s : State κ} {s' : Reshare.State p} {ω : Coins p}
    (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') {k sid d u i l y} (h : routeP ρ F Γ H E k sid d u i l = some y)
    (hd : k = none → (i, sid) ∈ s.disclosed ∨ (l, sid) ∈ s.disclosed) :
    (y.1.2.2.2.2.1 ∈ p.C ∨ (y.1.2.2.2.2.1, y.1.1) ∈ s'.disclosed) ∨ (y.1.2.2.2.2.2 ∈ p.C ∨ (y.1.2.2.2.2.2, y.1.1) ∈ s'.disclosed) := by
  obtain ⟨j, x, hx, W, hW, rest, V, G, v, a, ha, hj, hG, ei, el, -, -, -, hk, -, -, -, rfl⟩ := pads_of_route h
  obtain ⟨hx1, hx2, hx3⟩ := member_idx hx
  obtain ⟨M, hb⟩ := batch_of_map hx3
  have hxm := List.mem_of_getElem? hx1
  obtain ⟨obj, hl, -⟩ := hS.2.1.joined x.1 hxm sid M hb
  have hD := dealers_sub_s hS.2.1 hxm hb hW
  have key : (a ∈ p.C ∨ (a, sid' ρ sid) ∈ s'.disclosed) ∨ (j ∈ p.C ∨ (j, sid' ρ sid) ∈ s'.disclosed) := by
    by_cases hC : a ∈ p.C
    · exact .inl (.inl hC)
    have ka := known_of hS hf hi hu hr hl (hD (hG (mem_of_mem_erase ha)))
    have kj := known_of hS hf hi hu hr hl (hD (hG hj))
    rcases hd (by simpa [hC] using hk) with e | e
    · rw [ei] at e
      rcases min_choice (num x.1.job.com a) (num x.1.job.com j) with e' | e' <;> rw [e'] at e
      · exact .inl (.inr (ka e))
      · exact .inr (.inr (kj e))
    · rw [el] at e
      rcases max_choice (num x.1.job.com a) (num x.1.job.com j) with e' | e' <;> rw [e'] at e
      · exact .inl (.inr (ka e))
      · exact .inr (.inr (kj e))
  rcases le_total a j with e | e
  · simpa only [min_eq_left e, max_eq_right e] using key
  · simpa only [min_eq_right e, max_eq_left e] using key.symm

variable (Γ H E) in
/-- The relation of `Step` after one call. -/
def StepRel {β : Type} (ρ : Record κ) (ω : Coins p) (Z : State κ → σ → σ' → Prop) (y : β × State κ × σ) (y' : β × State κ × Reshare.State p × σ') : Prop :=
  Under ρ y.2.1 ∨ Under ρ y'.2.1 → y.1 = y'.1 ∧ y'.2.1 = y.2.1.blank ∧ Rel Γ H E ρ ω y.2.1 y'.2.2.1 ∧ Z y.2.1 y.2.2 y'.2.2.2
theorem stepRel_same {β : Type} {ρ : Record κ} {ω : Coins p} {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p} {z z'}
    (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z') (v : β) : StepRel Γ H E ρ ω Z (v, s, z) (v, s.blank, s', z') := fun _ => ⟨rfl, rfl, hr, hZ⟩
/-- A call of an oracle. -/
theorem step_call {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ) (ω : Coins p)
    (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p} {z z'}
    (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z') (x : In κ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inl x) (s, z)) (hostE F Γ H E ρ g hook' (ω, ν) (.inl x) (s.blank, s', z')) := by
  have done : ∀ v : x.Out, Twin (StepRel Γ H E ρ ω Z) (pure (v, s, z) : Prog Q R (x.Out × State κ × σ)) (pure (v, s.blank, s', z')) :=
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
          have hk := pad_known hS hf hi hu hr hro fun _ => hd
          simpa [hostL, answer, translate, shadow, hd, below, fetch, hro, move, engineHost, Reshare.answer, hk, Reshare.padOf, table] using
            done (y.2 * (g.1 (.inr y.1) : Fq))
      · simpa [hostL, answer, translate, shadow, hd] using done 0
    | some k =>
      cases hro : routeP ρ F Γ H E (some k) sid d u i l with
      | none => simpa [hostL, answer, translate, shadow, below, fetch, hro, own, engine_own, table] using done (g.2 (.pad (some k) sid d u i l))
      | some y =>
        have hk := pad_known hS hf hi hu hr hro nofun
        simpa [hostL, answer, translate, shadow, below, fetch, hro, move, engineHost, Reshare.answer, hk, Reshare.padOf, table] using
          done (y.2 * (g.1 (.inr y.1) : Fq))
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
end Gyre.Records.Late
