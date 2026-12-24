import Gyre.Records.Late.Proof.StepSaid
/-! # The step of a pass -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

theorem step_pass (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.pass n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.pass n)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_pass]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_pass,
    extend_blank G (table ρ F Γ H E g) _ s n (okPass s) (okPass s.blank) _ _ _ (fun x V => by
      have h := (shape_cases (place_blank (H := H) (E := E) G s x).1)
      have h' := (shape_cases (place_blank (H := H) (E := E) G s x).1.symm)
      simp only [okPass, blank_said, blank_batch, valid_blank]
      constructor
      · rintro ⟨⟨k, hc⟩, h2, h3⟩; exact ⟨h.2.2.1 k hc, h2, h3⟩
      · rintro ⟨⟨k, hc⟩, h2, h3⟩; exact ⟨h'.2.2.1 k hc, h2, h3⟩)
    (digest_table0 ρ g)]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_pass, Move.proc, faces_blank G, blank_log_s]
  have hB := hS.2.2.1
  cases hx : s.procs[n]? with
  | none =>
    have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okPass s) (fun _ => .echoed) (fun _ => []) s.log = (s, s.log) := by
      simp [lateExtend, hx]
    simp only [h1, engineStep, engine_none hr hx, hx, Option.map_none, via_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
  | some x =>
    have hxe := engine_at hr hx
    cases hb : x.batch with
    | none =>
      have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okPass s) (fun _ => .echoed) (fun _ => []) s.log = (s, s.log) := by
        simp [lateExtend, hx, hb]
      simp only [h1, engineStep, hxe, hx, proc'_members, hb, Option.map_none, Option.elim, via_pure, map_pure, Option.map_some]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    | some b =>
      have hen := engine_node hf hr hu hi hB hx hb
      simp only [engineStep, hxe, proc'_members, hb, Option.map_some, Option.elim, engine_step_pass, proc'_halted, proc'_party,
        proc'_task, hen, (task'_proc hf hi hu hr (List.mem_of_getElem? hx)).1]
      cases hh : x.halted with
      | true =>
        have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okPass s) (fun _ => .echoed) (fun _ => []) s.log = (s, s.log) := by
          simp [lateExtend, hx, hb, hh]
        simp only [h1, hx, if_true, via_pure, map_pure]
        exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
      | false =>
        cases hV : x.seen with
        | none =>
          have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okPass s) (fun _ => .echoed) (fun _ => []) s.log = (s, s.log) := by
            simp [lateExtend, hx, hb, hh, hV]
          have hpl : (place Γ H E s x).1 = .stop := by simp [place, hV]
          simp only [h1, hx, hpl, Bool.false_eq_true, if_false, via_pure, map_pure]
          exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
        | some V =>
          obtain ⟨obj, hlist, -⟩ := hi.joined x (List.mem_of_getElem? hx) b.1 b.2 hb
          have hsid := sid'_eq hf (log_sub hu hlist)
          obtain ⟨hch, -, -, hh0, u0, hfirst, -⟩ := hi.tested x (List.mem_of_getElem? hx) b hb V hV
          have hva := viewAt_of hf hi hu (List.mem_of_getElem? hx) hb hV (List.prefix_refl _) hch
          have hpv : (proc' ρ x).view = view ρ V.head V.rest := by simp [proc'_view, hV]
          have hok' : ClaimOk ρ b.1 (.vouch V.V) := ⟨_, _, _, _, _, _, _, log_sub hu hfirst, hch.mono_s fun e he => log_sub hu he⟩
          have hcl : Statement.vouch (view ρ V.head V.rest) = claim' ρ (.vouch V.V) := by simp [claim', hva]
          obtain ⟨m, hm⟩ := member_of hS hi hu (List.mem_of_getElem? hx) hb
          have hcond : ((x.party, (task' ρ x.job, members ρ b.1), Statement.vouch (proc' ρ x).view) ∈ s'.said ∧
              x.job.com.T ≤ s'.count (task' ρ x.job, members ρ b.1) (Statement.vouch (proc' ρ x).view)) ↔
              (Claim.vouch V.V ∈ x.said.map (·.1) ∧ ∃ b' ∈ x.batch, x.job.com.T ≤ #{i | s.valid b'.1 b'.2 (.vouch V.V) i}) := by
            rw [hpv, hcl, ← hsid, said_iff hp hS hf hr hu hi ⟨_, _, _, _, log_sub hu hlist⟩ hok', count_eq hp hS hf hr hu hi (log_sub hu hlist) hok', hm, hb]
            simp
          by_cases hok : okPass s x V (place Γ H E s x).1
          · obtain ⟨⟨k, hc⟩, h2, h3⟩ := hok
            have h3' : x.job.com.T ≤ #{i | s.valid b.1 b.2 (.vouch V.V) i} := by
              obtain ⟨b', hb', h3'⟩ := h3; rw [hb] at hb'; cases hb'; exact h3'
            have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okPass s) (fun _ => .echoed) (fun _ => []) s.log =
                (nextState s n x V .echoed (digest F (table ρ F Γ H E g) (.next V.V .echoed)),
                  .datum (.next V.V .echoed) (digest F (table ρ F Γ H E g) (.next V.V .echoed)) :: s.log) := by
              simp [lateExtend, hx, hb, hh, hV, okPass, hc, h2, h3']
            simp only [h1, hc, Bool.false_eq_true, if_false]
            have hc' := hcond.2 ⟨h2, h3⟩
            simp only [hc'.1, hc'.2, and_self, if_true, via_pure, map_pure]
            refine .ret fun _ => ⟨rfl, by simp [State.blank, List.map_map, Function.comp_def], rel_next hf hr hu hi hx hb hV _ _ _, ?_⟩
            exact hZm _ (List.suffix_cons _ _) (grows_set hx (grows_next x V hV _ _))
          · have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okPass s) (fun _ => .echoed) (fun _ => []) s.log = (s, s.log) := by
              simp [lateExtend, hx, hb, hh, hV, hok]
            simp only [h1, hx, Bool.false_eq_true, if_false]
            rcases hc : (place Γ H E s x).1 with _ | _ | k | _ | _ | _ | _ | _ | _
            all_goals try (simp only [via_pure, map_pure]; exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩)
            have hn : ¬ ((x.party, (task' ρ x.job, members ρ b.1), Statement.vouch (proc' ρ x).view) ∈ s'.said ∧
                x.job.com.T ≤ s'.count (task' ρ x.job, members ρ b.1) (Statement.vouch (proc' ρ x).view)) :=
              fun h => hok ⟨⟨k, hc⟩, hcond.1 h⟩
            simp only [hn, if_false, via_pure, map_pure]
            exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩

end Gyre.Records.Late
