import Gyre.Records.Late.Proof.StepStart
/-! # The step of a disclosure -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- A process may disclose once its vote and `T` votes count. -/
def MayDisclose (s : State κ) (x : Proc κ) (b : κ.Digest × Hellos κ) : Prop :=
  Claim.vote ∈ x.said.map (·.1) ∧ x.job.com.T ≤ #{i | s.valid b.1 b.2 .vote i}
def lateDisclose (ω : Coins p) (s : State κ) (n : ℕ) : List Fq × State κ := match s.procs[n]? with
  | some x => match x.batch with
    | some b => if MayDisclose s x b then ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (num x.job.com x.party, b.1) :: s.disclosed })
        else ([], s)
    | none => ([], s)
  | none => ([], s)
theorem late_disclose (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (s : State κ) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ)) :
    (drive F Γ H E hook ω (.disclose n) s z).serve (resolveT F T) l =
      pure (((lateDisclose ω.1 s n).1, (lateDisclose ω.1 s n).2, z), l) := by
  unfold lateDisclose
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      by_cases hm : MayDisclose s x b
      · have hm' := hm; unfold MayDisclose at hm'
        simp only [drive, Move.proc, hx, hb, Option.elim, step, hp, if_pos hm]
        rw [if_pos hm']; rfl
      · have hm' := hm; unfold MayDisclose at hm'
        simp only [drive, Move.proc, hx, hb, Option.elim, step, hp, if_neg hm]
        rw [if_neg hm']; rfl
theorem disclose_blank (ω ω' : Coins p) (s : State κ) (n : ℕ) :
    (lateDisclose ω' s.blank n).2 = (lateDisclose ω s n).2.blank := by
  unfold lateDisclose
  cases hx : s.procs[n]? with
  | none => simp [hx]
  | some x =>
    have hxb : s.blank.procs[n]? = some x.blank := by simp [hx]
    rw [hxb]
    simp only [blank_batch]
    cases x.batch with
    | none => rfl
    | some b =>
      have : MayDisclose s.blank x.blank b ↔ MayDisclose s x b := by
        simp only [MayDisclose, blank_said, blank_job]
        rw [show #{i | s.blank.valid b.1 b.2 .vote i} = #{i | s.valid b.1 b.2 .vote i} from
          congrArg Finset.card (Finset.filter_congr fun i _ => valid_blank s b.1 b.2 .vote i)]
      dsimp only
      by_cases h : MayDisclose s x b
      · rw [if_pos (this.2 h), if_pos h]; rfl
      · rw [if_neg (mt this.1 h), if_neg h]

theorem engine_disclose (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.disclose n) (s, z) = engineStep (Γ := Γ) (H := H) (E := E) hook ω n (.disclose n) s z := by
  unfold engineStep; cases h : s.procs[n]? <;> simp only [Reshare.answer, Reshare.Move.proc, h]
theorem engine_step_disclose (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (x : Reshare.Proc p) (sid : Sid p) (s : Reshare.State p)
    (z : σ) : Reshare.step Γ H E hook ω n x sid (.disclose n) s z = pure (if (x.party, sid, .vote) ∈ s.said ∧ sid.1.com.T ≤ s.count sid .vote then
      ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (x.party, sid) :: s.disclosed }, z) else ([], s, z)) := by
  unfold Reshare.step; dsimp only

/-- A number in the list of disclosures names one member of the batch. -/
theorem disclosed_cons {ν} {ρ : Record κ} (hS : Sane ν ρ) {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hi : Inv ν s)
    (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') {x : Proc κ} (hx : x ∈ s.procs) {b} (hb : x.batch = some b) (j : Party p) (a : Sid p) :
    (j, a) ∈ (x.party, sid' ρ b.1) :: s'.disclosed ↔ ∃ sid, a = sid' ρ sid ∧ (s.member sid j).isSome ∧
      (num (comOf ρ sid) j, sid) ∈ (num x.job.com x.party, b.1) :: s.disclosed := by
  obtain ⟨obj, hlist, -⟩ := hi.joined x hx b.1 b.2 hb
  have hcom : comOf ρ b.1 = x.job.com := by
    obtain ⟨n, hn⟩ := listOf_eq hS.2.2.1 (log_sub hu hlist)
    simp [comOf, hn]
  rw [List.mem_cons, hr.disclosed]
  constructor
  · rintro (e | ⟨sid, e, hm, hd⟩)
    · cases e
      obtain ⟨m, hm⟩ := member_of hS hi hu hx hb
      exact ⟨b.1, rfl, by rw [hm]; rfl, by rw [hcom]; exact List.mem_cons_self ..⟩
    · exact ⟨sid, e, hm, List.mem_cons_of_mem _ hd⟩
  · rintro ⟨sid, rfl, hm, hd⟩
    rcases List.mem_cons.1 hd with e | hd
    · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨hy1, rfl, hy3⟩ := member_idx hy
      obtain ⟨M, hM⟩ := batch_of hy3
      have hym := List.mem_of_getElem? hy1
      obtain ⟨o, hl, -⟩ := hi.joined _ hym _ _ hM
      have ej : y.1.job = x.job := (list_unique hS.2.2.1 (log_sub hu hl) (log_sub hu hlist)).1
      obtain ⟨ok, -, hxm, -⟩ := hi.sound x hx
      have hy' := (hi.sound _ hym).2.2.1
      rw [ej] at hy'
      rw [hcom] at e1
      rw [num_inj ok hy' hxm e1]
      exact .inl rfl
    · exact .inr ⟨sid, rfl, hm, hd⟩

theorem step_disclose (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
    (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ}
    {s' : Reshare.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.disclose n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.disclose n)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_disclose]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_disclose,
    disclose_blank ω]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_disclose, Move.proc, faces_blank G,
    blank_log_s, blank_with_log]
  have hB := hS.2.2.1
  cases hx : s.procs[n]? with
  | none =>
    have h1 : lateDisclose ω s n = ([], s) := by simp [lateDisclose, hx]
    simp only [h1, engineStep, engine_none hr hx, hx, Option.map_none, via_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
  | some x =>
    have hxe := engine_at hr hx
    cases hb : x.batch with
    | none =>
      have h1 : lateDisclose ω s n = ([], s) := by simp [lateDisclose, hx, hb]
      simp only [h1, engineStep, hxe, hx, proc'_members, hb, Option.map_none, Option.elim, via_pure, map_pure, Option.map_some]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    | some b =>
      obtain ⟨obj, hlist, -⟩ := hi.joined x (List.mem_of_getElem? hx) b.1 b.2 hb
      have hsid := sid'_eq hf (log_sub hu hlist)
      obtain ⟨m, hm⟩ := member_of hS hi hu (List.mem_of_getElem? hx) hb
      have hcond : ((x.party, (task' ρ x.job, members ρ b.1), Statement.vote) ∈ s'.said ∧
          x.job.com.T ≤ s'.count (task' ρ x.job, members ρ b.1) .vote) ↔ MayDisclose s x b := by
        have e1 : (Statement.vote : Statement p) = claim' ρ (Claim.vote : Claim κ) := rfl
        rw [e1, ← hsid, said_iff hp hS hf hr hu hi ⟨_, _, _, _, log_sub hu hlist⟩ (show ClaimOk ρ b.1 .vote from trivial),
          count_eq hp hS hf hr hu hi (log_sub hu hlist) (show ClaimOk ρ b.1 .vote from trivial), hm]
        simp [MayDisclose]
      simp only [engineStep, hxe, proc'_members, hb, Option.map_some, Option.elim, engine_step_disclose, proc'_party, proc'_task,
        (task'_proc hf hi hu hr (List.mem_of_getElem? hx)).1]
      by_cases hmay : MayDisclose s x b
      · have h1 : lateDisclose ω s n = ((List.ofFn (ω.of n)).flatMap List.ofFn,
            { s with disclosed := (num x.job.com x.party, b.1) :: s.disclosed }) := by simp only [lateDisclose, hx, hb]; rw [if_pos hmay]
        have hc' := hcond.2 hmay
        simp only [h1, hc'.1, hc'.2, and_self, if_true, ite_true, via_pure, map_pure]
        refine .ret fun _ => ⟨rfl, by simp [State.blank], ?_, ?_⟩
        · exact ⟨hr.procs, hr.said, hsid ▸ disclosed_cons hS hi hu hr (List.mem_of_getElem? hx) hb, hr.disk, hr.first, hr.own, hr.points, hr.gifts⟩
        · exact hZm _ (List.suffix_refl _) fun m y hy => ⟨y, hy, .refl_s y⟩
      · have h1 : lateDisclose ω s n = ([], s) := by simp only [lateDisclose, hx, hb]; rw [if_neg hmay]
        have hn := mt hcond.1 hmay
        simp only [h1, hn, if_false, ite_false, via_pure, map_pure]
        exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
end Gyre.Records.Late
