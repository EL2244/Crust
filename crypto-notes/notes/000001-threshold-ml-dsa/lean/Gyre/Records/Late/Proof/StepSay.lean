import Gyre.Records.Late.Proof.StepCode
/-! # The step of a vouch -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

theorem step_vouch (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.vouch n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.vouch n)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_vouch]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_vouch]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_vouch, Move.proc, vouch_blank G,
    faces_blank G, blank_log_s]
  have hB := hS.2.2.1
  cases hx : s.procs[n]? with
  | none =>
    have h1 : lateVouch (Γ := Γ) (H := H) (E := E) s n = s := by simp [lateVouch, hx]
    simp only [h1, engineStep, engine_none hr hx, hx, Option.map_none, via_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
  | some x =>
    have hxe := engine_at hr hx
    cases hb : x.batch with
    | none =>
      have h1 : lateVouch (Γ := Γ) (H := H) (E := E) s n = s := by simp [lateVouch, hx, hb]
      simp only [h1, engineStep, hxe, hx, proc'_members, hb, Option.map_none, Option.elim, via_pure, map_pure, Option.map_some]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    | some b =>
      have hen := engine_node hf hr hu hi hB hx hb
      simp only [engineStep, hxe, proc'_members, hb, Option.map_some, Option.elim, engine_step_vouch, proc'_halted, proc'_party,
        proc'_task, hen]
      cases hh : x.halted with
      | true =>
        have h1 : lateVouch (Γ := Γ) (H := H) (E := E) s n = s := by simp [lateVouch, hx, hb, hh]
        simp only [h1, hx, hh, if_true, via_pure, map_pure]
        exact .ret fun _ => ⟨by simp [faces_blank G], by simp [State.blank], hr, hZ⟩
      | false =>
        rcases hc : (place Γ H E s x).1 with _ | _ | k | _ | _ | _ | _ | _ | _
        all_goals try (
          have h1 : lateVouch (Γ := Γ) (H := H) (E := E) s n = s := by
            simp only [lateVouch, hx, hb, hh, hc]; cases x.seen <;> rfl
          simp only [h1, hx, hh, hc, Bool.false_eq_true, if_false, via_pure, map_pure]
          exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩)
        cases hV : x.seen with
        | none => simp [place, hV] at hc
        | some V =>
        obtain ⟨obj, hlist, -⟩ := hi.joined x (List.mem_of_getElem? hx) b.1 b.2 hb
        have hsid := sid'_eq hf (log_sub hu hlist)
        obtain ⟨hch, -⟩ := hi.tested x (List.mem_of_getElem? hx) b hb V hV
        have hva := viewAt_of hf hi hu (List.mem_of_getElem? hx) hb hV (List.prefix_refl _) hch
        set x₁ : Proc κ := { x with said := (.vouch V.V, V.rest) :: x.said } with hx₁
        have h1 : lateVouch (Γ := Γ) (H := H) (E := E) s n = { s with procs := s.procs.set n x₁ } := by
          simp [lateVouch, hx, hb, hh, hV, hc, hx₁]
        have hpv : (proc' ρ x).view = view ρ V.head V.rest := by simp [proc'_view, hV]
        simp only [h1, Bool.false_eq_true, if_false, via_pure, map_pure, hpv]
        refine .ret fun _ => ⟨rfl, by simp [State.blank, List.map_map, Function.comp_def], ?_, ?_⟩
        · have hrel := rel_set hr hx (x₁ := x₁) rfl rfl rfl rfl (fun V' hV' => ⟨V', hV', rfl, rfl⟩)
            (fun c hc => List.mem_cons_of_mem _ hc) ((x.party, (task' ρ x.job, members ρ b.1), .vouch (view ρ V.head V.rest)) :: s'.said)
            (fun e => by
              constructor
              · intro he0
                rcases List.mem_cons.1 he0 with rfl | he
                · by_cases hc0 : ((Claim.vouch V.V, V.rest) : Claim κ × View p) ∈ x.said
                  · left; exact (hr.said _ _ _).2 ⟨x, List.mem_of_getElem? hx, rfl, b, hb, hsid.symm, _, hc0, by simp [claim', hva]⟩
                  · right; exact ⟨_, List.mem_cons_self .., hc0, b, hb, by simp [hsid, claim', hva]⟩
                · exact .inl he
              · rintro (he | ⟨c, hc1, hc2, b', hb', rfl⟩)
                · exact List.mem_cons_of_mem _ he
                · rcases List.mem_cons.1 hc1 with rfl | hc3
                  · rw [hb] at hb'; cases hb'; simp [hsid, claim', hva]
                  · exact absurd hc3 hc2)
          have e1 : s'.procs.set n (proc' ρ x₁) = s'.procs := set_self_of hxe
          rw [e1] at hrel
          exact hrel
        · exact hZm _ (List.suffix_refl _) (grows_set hx ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, fun V' h => ⟨V', h, rfl, rfl, List.prefix_refl _, rfl, rfl⟩⟩)
end Gyre.Records.Late
