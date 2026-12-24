import Gyre.Records.Late.Proof.StepPass
/-! # The step of a vote -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- The process that has voted. -/
def Proc.voted (x : Proc κ) : Proc κ := { x with halted := true, said := (.vote, x.seen.elim [] (·.rest)) :: x.said }
variable (Γ H E) in
def lateVote (s : State κ) (n : ℕ) : State κ := match s.procs[n]? with
  | some x => match x.batch with
    | some _ => if (place Γ H E s x).2 then s else { s with procs := s.procs.set n x.voted }
    | none => s
  | none => s
theorem late_vote (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (s : State κ) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ)) :
    (drive F Γ H E hook ω (.vote n) s z).serve (resolveT F T) l = pure (([], lateVote Γ H E s n, z), l) := by
  unfold lateVote
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases lk <;> simp [drive, Move.proc, hx, hb, step, hp, Proc.voted]
theorem vote_blank (G : Γ.Good) (s : State κ) (n : ℕ) : lateVote Γ H E s.blank n = (lateVote Γ H E s n).blank := by
  unfold lateVote
  cases hx : s.procs[n]? with
  | none => simp [hx]
  | some x =>
    have hxb : s.blank.procs[n]? = some x.blank := by simp [hx]
    rw [hxb]
    simp only [blank_batch, (place_blank_kind (H := H) (E := E) G s x).2]
    cases x.batch with
    | none => rfl
    | some b =>
      split_ifs
      · rfl
      · rw [set_blank]; rfl
theorem engine_vote (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.vote n) (s, z) = engineStep (Γ := Γ) (H := H) (E := E) hook ω n (.vote n) s z := by
  unfold engineStep; cases h : s.procs[n]? <;> simp only [Reshare.answer, Reshare.Move.proc, h]
theorem engine_step_vote (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (x : Reshare.Proc p) (sid : Sid p) (s : Reshare.State p) (z : σ) :
    Reshare.step Γ H E hook ω n x sid (.vote n) s z = pure ([], if (Reshare.node Γ H E ω s sid x.party x.view).2 then s else
      { s with procs := s.procs.set n { x with halted := true }, said := (x.party, sid, .vote) :: s.said }, z) := by
  unfold Reshare.step; dsimp only

theorem step_vote (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
    (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ}
    {s' : Reshare.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.vote n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.vote n)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_vote]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_vote, vote_blank G]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_vote, Move.proc, faces_blank G, blank_log_s]
  have hB := hS.2.2.1
  cases hx : s.procs[n]? with
  | none =>
    have h1 : lateVote Γ H E s n = s := by simp [lateVote, hx]
    simp only [h1, engineStep, engine_none hr hx, hx, Option.map_none, via_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
  | some x =>
    have hxe := engine_at hr hx
    cases hb : x.batch with
    | none =>
      have h1 : lateVote Γ H E s n = s := by simp [lateVote, hx, hb]
      simp only [h1, engineStep, hxe, hx, proc'_members, hb, Option.map_none, Option.elim, via_pure, map_pure, Option.map_some]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    | some b =>
      have hen := engine_node hf hr hu hi hB hx hb
      simp only [engineStep, hxe, proc'_members, hb, Option.map_some, Option.elim, engine_step_vote, proc'_party, proc'_task, hen]
      by_cases hl : (place Γ H E s x).2 = true
      · have h1 : lateVote Γ H E s n = s := by simp [lateVote, hx, hb, hl]
        simp only [h1, hl, if_true, hx, via_pure, map_pure]
        exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
      · have h1 : lateVote Γ H E s n = { s with procs := s.procs.set n x.voted } := by simp [lateVote, hx, hb, hl]
        simp only [h1, hl, Bool.false_eq_true, if_false, via_pure, map_pure]
        obtain ⟨obj, hlist, -⟩ := hi.joined x (List.mem_of_getElem? hx) b.1 b.2 hb
        have hsid := sid'_eq hf (log_sub hu hlist)
        refine .ret fun _ => ⟨rfl, by simp [State.blank, List.map_map, Function.comp_def], ?_, ?_⟩
        · have hrel := rel_set hr hx (x₁ := x.voted) rfl rfl rfl rfl (fun V' hV' => ⟨V', hV', rfl, rfl⟩)
            (fun c hc => List.mem_cons_of_mem _ hc) ((x.party, (task' ρ x.job, members ρ b.1), .vote) :: s'.said)
            (fun e => by
              constructor
              · intro he0
                rcases List.mem_cons.1 he0 with rfl | he
                · by_cases hc0 : ((Claim.vote, x.seen.elim [] (·.rest)) : Claim κ × View p) ∈ x.said
                  · left; exact (hr.said _ _ _).2 ⟨x, List.mem_of_getElem? hx, rfl, b, hb, hsid.symm, _, hc0, rfl⟩
                  · right; exact ⟨_, List.mem_cons_self .., hc0, b, hb, by simp [hsid, claim']⟩
                · exact .inl he
              · rintro (he | ⟨c, hc1, hc2, b', hb', rfl⟩)
                · exact List.mem_cons_of_mem _ he
                · rcases List.mem_cons.1 hc1 with rfl | hc3
                  · rw [hb] at hb'; cases hb'; simp [hsid, claim']
                  · exact absurd hc3 hc2)
          convert hrel using 4 <;> simp [proc', Proc.voted, hb]
        · exact hZm _ (List.suffix_refl _) (grows_set hx ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, fun V' h => ⟨V', h, rfl, rfl, List.prefix_refl _, rfl, rfl⟩⟩)
end Gyre.Records.Late
