import Gyre.Late.Proof.StepVote
/-! # The step of a start -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- The new process. -/
def fresh (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) : Proc κ :=
  ⟨⟨i, job, (if h : s.procs.length < p.procs then ν ⟨_, h⟩ else default, ek), none, none, none, false, []⟩, 0, default⟩
def lateStart (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) : State κ :=
  let holds : Prop := match job with | .keygen _ => True | .sign _ name .. => (s.stored i name).isSome
  if i ∉ p.C ∧ s.procs.length < p.procs ∧ holds then { s with procs := s.procs ++ [fresh ν s i job ek] } else s
theorem late_start (hook : Hook κ Q R σ) (ω : Draws κ) (i : Party p) (job : Job κ) (ek : κ.Spare) (s : State κ) (z : σ)
    (T : (x : In κ) → x.Out) (l : List (Entry κ)) :
    (drive F Γ H E hook ω (.start i job ek) s z).serve (resolveT F T) l = pure (([], lateStart ω.2 s i job ek, z), l) := by
  rfl
theorem start_blank (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) :
    lateStart ν s.blank i job ek = (lateStart ν s i job ek).blank := by
  have hh : (match job with | .keygen _ => True | .sign _ name .. => (s.blank.stored i name).isSome : Prop) ↔
      (match job with | .keygen _ => True | .sign _ name .. => (s.stored i name).isSome : Prop) := by
    cases job <;> simp [stored_blank_s]
  unfold lateStart
  simp only [blank_procs_s, List.length_map, hh]
  split_ifs
  · simp only [State.blank, List.map_append, List.map_cons, List.map_nil]
    congr 2
    simp only [fresh, Proc.blank, List.length_map]
    congr; funext j; split <;> rfl
  · rfl

theorem member_append (s : State κ) (y : Proc κ) (hy : y.batch = none) (sid : κ.Digest) (i : Party p) :
    ({ s with procs := s.procs ++ [y] } : State κ).member sid i = s.member sid i := by
  unfold State.member
  simp only [List.zipIdx_append, List.find?_append]
  cases s.member sid i <;> simp [State.member, hy]

theorem rel_append {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Engine.State p} (hr : Rel ρ ω s s') (y : Proc κ)
    (hy : y.batch = none) : Rel ρ ω { s with procs := s.procs ++ [y] } { s' with procs := s'.procs ++ [proc' ρ y] } where
  procs := by simp [hr.procs]
  said j sid c := by
    rw [hr.said]
    constructor
    · rintro ⟨x, hx, h1, b, hb, h2⟩; exact ⟨x, List.mem_append_left _ hx, h1, b, hb, h2⟩
    · rintro ⟨x, hx, h1, b, hb, h2⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨x, hx, h1, b, hb, h2⟩
      · rw [List.mem_singleton] at hx; subst hx; rw [hy] at hb; cases hb
  disclosed := hr.disclosed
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

@[simp] theorem blank_with_log (t : State κ) (l : List (Entry κ)) : ({ t.blank with log := l } : State κ).blank = { t.blank with log := l } := by
  simp [State.blank, List.map_map, Function.comp_def]
@[simp] theorem fresh_party (ν : Fin p.procs → κ.Digest) (s : State κ) (i : Party p) (job : Job κ) (ek : κ.Spare) :
    (fresh ν s i job ek).party = i := rfl
theorem step_start (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
    (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Engine.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ}
    {s' : Engine.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z')
    (i : Party p) (job : Job κ) (ek : κ.Spare) :
    Twin (StepRel ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.start i job ek)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.start i job ek)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_start]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_start, start_blank]
  simp only [serve_pure, map_pure, pure_bind, Move.proc, faces_blank G, blank_log_s, blank_with_log]
  have hlen : s'.procs.length = s.procs.length := by simp [hr.procs]
  by_cases hc : i ∉ p.C ∧ s.procs.length < p.procs ∧
      (match job with | .keygen _ => True | .sign _ name .. => (s.stored i name).isSome : Prop)
  · have h1 : lateStart ν s i job ek = { s with procs := s.procs ++ [fresh ν s i job ek] } := by
      simp only [lateStart]; rw [if_pos hc]
    have hyb : (lateStart ν s i job ek).blank.procs[s.blank.procs.length]? = some (fresh ν s i job ek).blank := by
      rw [h1]; simp
    have hnb : s.blank.procs[s.blank.procs.length]? = none := by simp
    simp only [hyb, hnb]
    have hc' : i ∉ p.C ∧ s'.procs.length < p.procs ∧
        (match task' ρ job with | .keygen => True | .sign name .. => (s'.stored i name).isSome : Prop) := by
      refine ⟨hc.1, hlen ▸ hc.2.1, ?_⟩
      cases hj : job with
      | keygen c => trivial
      | sign c a w B =>
        have hs := hc.2.2; rw [hj] at hs
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
        have hkd : k ∈ s.disk := List.mem_of_find?_eq_some hk
        have hkn : k.name = a := (by simpa using List.find?_some hk : k.party = i ∧ k.name = a).2
        obtain ⟨x, -, -, -, -, -, -, -, V, -, -, hd⟩ := hi.disk k hkd
        rw [hkn] at hd
        show (s'.stored i (name' ρ a)).isSome
        rw [stored_eq hf hr hu hi i ⟨_, _, _, _, log_sub hu hd⟩, hk]; rfl
    simp only [h1, serve_map, move, serve_call, engineHost, Engine.answer, via_pure, map_pure]
    have hif : (if i ∉ p.C ∧ s'.procs.length < p.procs ∧
        (match task' ρ job with | .keygen => True | .sign name .. => (s'.stored i name).isSome : Prop) then
          ({ s' with procs := s'.procs ++ [⟨i, task' ρ job, none, [], false, none⟩] } : Engine.State p) else s') =
        { s' with procs := s'.procs ++ [proc' ρ (fresh ν s i job ek)] } := by rw [if_pos hc']; rfl
    simp only [blank_party, fresh_party, hif, blank_procs_s, List.length_map]
    refine .ret fun _ => ⟨rfl, ?_, ?_, ?_⟩
    · simp [State.blank, List.map_map, Function.comp_def]
    · have hc2 := hc'.2.2
      simp only [hc'.1, hc'.2.1, not_false_eq_true, and_self, ite_true, if_true]
      split_ifs with hh
      · exact rel_append hr (fresh ν s i job ek) rfl
      · exact absurd ⟨trivial, trivial, hc2⟩ hh
    · refine hZm _ (List.suffix_refl _) fun m y hy => ⟨y, ?_, .refl_s y⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy]
  · have h1 : lateStart ν s i job ek = s := by simp only [lateStart]; rw [if_neg hc]
    simp only [h1, blank_procs_s, List.length_map, List.getElem?_map, List.getElem?_eq_none (le_refl _), Option.map_none]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
end Gyre.Late
