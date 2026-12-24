import Gyre.Records.Late.Proof.StepVote
/-! # The step of a start -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- The new process. -/
def fresh (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) : Proc κ :=
  ⟨⟨i, job, lineAt s i job, (if h : s.procs.length < p.procs then ν ⟨_, h⟩ else default, ek), none, none, none, false, []⟩, 0, default⟩
/-- The committee that takes shares passes the checks. -/
def Job.nextOk (job : Job κ) : Prop := match job with | .reshare c _ => (κ.next c).Ok | _ => True
variable (F) in
def MayStart (s : State κ) (i : Party p) (job : Job κ) : Prop :=
  i ∉ p.C ∧ s.procs.length < p.procs ∧ F.good job ∧ job.com.Ok ∧ 1 ≤ job.com.f ∧ job.nextOk ∧ i ∈ job.com.members ∧
    (job.name.isSome → ∃ a ∈ lineAt s i job, a.com = job.com)
variable (F) in
def lateStart (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) : State κ :=
  if MayStart F s i job then { s with procs := s.procs ++ [fresh ν s i job ek] } else s
theorem late_start (hook : Hook κ Q R σ) (ω : Draws κ) (i : Party p) (job : Job κ) (ek : κ.Spare) (s : State κ) (z : σ)
    (T : (x : In κ) → x.Out) (l : List (Entry κ)) :
    (drive F Γ H E hook ω (.start i job ek) s z).serve (resolveT F T) l = pure (([], lateStart F ω.2 s i job ek, z), l) := by
  simp only [drive, serve_pure, lateStart]
  by_cases h : MayStart F s i job
  · rw [if_pos h, if_pos (by exact h)]; rfl
  · rw [if_neg h, if_neg (by exact h)]
theorem lineAt_blank (s : State κ) (i : Party p) (job : Job κ) : lineAt s.blank i job = lineAt s i job := by
  unfold lineAt
  cases job.name with
  | none => rfl
  | some a => simp only [Option.bind_some, stored_blank_s, Option.map_map]; rfl
theorem start_blank (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) :
    lateStart F ν s.blank i job ek = (lateStart F ν s i job ek).blank := by
  have hh : MayStart F s.blank i job ↔ MayStart F s i job := by
    simp only [MayStart, lineAt_blank, blank_procs_s, List.length_map]
  unfold lateStart
  by_cases h : MayStart F s i job
  · rw [if_pos h, if_pos (hh.2 h)]
    have e : fresh ν s.blank i job ek = (fresh ν s i job ek).blank := by
      simp only [fresh, Proc.blank, lineAt_blank, blank_procs_s, List.length_map]
      congr; funext j; split <;> rfl
    rw [e]; simp only [State.blank, List.map_append, List.map_cons, List.map_nil]
  · rw [if_neg h, if_neg (mt hh.1 h)]

theorem member_append (s : State κ) (y : Proc κ) (hy : y.batch = none) (sid : κ.Digest) (i : Party p) :
    ({ s with procs := s.procs ++ [y] } : State κ).member sid i = s.member sid i := by
  unfold State.member
  simp only [List.zipIdx_append, List.find?_append]
  cases s.member sid i <;> simp [State.member, hy]

theorem rel_append {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hr : Rel Γ H E ρ ω s s') (y : Proc κ)
    (hy : y.batch = none) : Rel Γ H E ρ ω { s with procs := s.procs ++ [y] } { s' with procs := s'.procs ++ [proc' ρ y] } where
  procs := by simp [hr.procs]
  said j sid c := by
    rw [hr.said]
    constructor
    · rintro ⟨x, hx, h1, b, hb, h2⟩; exact ⟨x, List.mem_append_left _ hx, h1, b, hb, h2⟩
    · rintro ⟨x, hx, h1, b, hb, h2⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨x, hx, h1, b, hb, h2⟩
      · rw [List.mem_singleton] at hx; subst hx; rw [hy] at hb; cases hb
  disclosed j a := by simp only [member_append s y hy]; exact hr.disclosed j a
  disk := hr.disk
  first := hr.first
  own m x hx b hb k hk := by
    rcases lt_or_ge m s.procs.length with h | h
    · exact hr.own m x (by rwa [List.getElem?_append_left h] at hx) b hb k hk
    · rw [List.getElem?_append_right h] at hx
      rcases Nat.lt_or_ge (m - s.procs.length) 1 with h' | h'
      · simp [show m - s.procs.length = 0 by omega] at hx; subst hx; rw [hy] at hb; cases hb
      · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
  points x hx b hb V hV i hi hiC m hm := by
    rw [member_append s y hy] at hm
    rcases List.mem_append.1 hx with hx | hx
    · exact hr.points x hx b hb V hV i hi hiC m hm
    · rw [List.mem_singleton] at hx; subst hx; rw [hy] at hb; cases hb
  gifts := hr.gifts

@[simp] theorem blank_with_log (t : State κ) (l : List (Entry κ)) : ({ t.blank with log := l } : State κ).blank = { t.blank with log := l } := by
  simp [State.blank, List.map_map, Function.comp_def]
@[simp] theorem fresh_party (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) :
    (fresh ν s i job ek).party = i := rfl
theorem step_start (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
    (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ}
    {s' : Reshare.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z')
    (i : Party p) (job : Job κ) (ek : κ.Spare) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.start i job ek)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.start i job ek)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_start]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_start, start_blank]
  simp only [serve_pure, map_pure, pure_bind, Move.proc, faces_blank G, blank_log_s, blank_with_log]
  have hlen : s'.procs.length = s.procs.length := by simp [hr.procs]
  by_cases hc : MayStart F s i job
  · have h1 : lateStart F ν s i job ek = { s with procs := s.procs ++ [fresh ν s i job ek] } := if_pos hc
    have hyb : (lateStart F ν s i job ek).blank.procs[s.blank.procs.length]? = some (fresh ν s i job ek).blank := by
      rw [h1]; simp
    have hnb : s.blank.procs[s.blank.procs.length]? = none := by simp
    simp only [hyb, hnb]
    obtain ⟨c1, c2, -, c4, -, c6, c7, c8⟩ := hc
    obtain ⟨e1, e2⟩ := task'_held hf hu hr c8
    have hc' : i ∉ p.C ∧ s'.procs.length < p.procs ∧ (task' ρ job).Ok ∧ i ∈ (task' ρ job).com.members ∧
        ∀ n ∈ (task' ρ job).name, (s'.stored i n).isSome :=
      ⟨c1, hlen ▸ c2, ⟨e1 ▸ c4, by cases job <;> exact c6⟩, e1 ▸ c7, e2⟩
    simp only [h1, serve_map, move, serve_call, engineHost, Reshare.answer, via_pure, map_pure, blank_party, fresh_party, blank_procs_s,
      List.length_map]
    rw [if_pos hc']
    refine .ret fun _ => ⟨rfl, ?_, rel_append hr (fresh ν s i job ek) rfl, ?_⟩
    · simp [State.blank, List.map_map, Function.comp_def]
    · refine hZm _ (List.suffix_refl _) fun m y hy => ⟨y, ?_, .refl_s y⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy]
  · have h1 : lateStart F ν s i job ek = s := if_neg hc
    simp only [h1, blank_procs_s, List.length_map, List.getElem?_map, List.getElem?_eq_none (le_refl _), Option.map_none]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
end Gyre.Records.Late
