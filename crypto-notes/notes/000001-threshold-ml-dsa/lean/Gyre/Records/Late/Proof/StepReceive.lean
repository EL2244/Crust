import Gyre.Records.Late.Proof.StepGift
import Gyre.Reshare.Proof.Pick
/-! # The step of a newcomer that takes its share -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

theorem welcome_blank_s (s : State κ) (j : Party p) (job : Job κ) (sid V : κ.Digest) (J : Finset (Party p)) :
    s.blank.welcome j job sid V J = s.welcome j job sid V J := by
  unfold State.welcome
  cases job with
  | reshare c a =>
    simp only [gift_blank_s, Option.isSome_map, blank_procs_s, List.find?_map]
    congr 2
    show (Option.map _ (s.procs.find? fun x => x.party ∈ J ∧ x.job = .reshare c a ∧ x.batch.map (·.1) = some sid)).bind _ = _
    cases s.procs.find? _ <;> rfl
  | _ => rfl
/-- What the checks of a newcomer give. -/
theorem welcome_some {s : State κ} {j : Party p} {job : Job κ} {sid V : κ.Digest} {J : Finset (Party p)} {c old}
    (h : s.welcome j job sid V J = some (c, old)) : ∃ a, job = .reshare c a ∧ j ∉ p.C ∧ j ∈ (κ.next c).members ∧ J ⊆ job.com.members ∧
      (∀ i ∈ J, i ∈ p.C ∨ (s.gift i sid V).isSome) ∧ ∃ x ∈ s.procs, x.job = job ∧ x.batch.map (·.1) = some sid ∧ x.line = some old := by
  unfold State.welcome at h
  split at h
  · rename_i c' a
    split at h
    · rename_i hc
      obtain ⟨_, h1, h2⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.1 h1
      cases h2
      have := List.find?_some hx
      simp only [decide_eq_true_eq] at this
      exact ⟨a, rfl, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2, x, List.mem_of_find?_eq_some hx, this.2.1, this.2.2, hl⟩
    · cases h
  · cases h
theorem gift_some {s : State κ} {i : Party p} {sid V : κ.Digest} {u} (h : s.gift i sid V = some u) : ((i, sid, V), u) ∈ s.gifts := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  have e : y.1 = (i, sid, V) := by simpa using List.find?_some hy
  rw [← e]; exact List.mem_of_find?_eq_some hy

theorem late_receive (hook : Hook κ Q R σ) (ω : Draws κ) (s : State κ) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ))
    (j job sid V J v) : (drive F Γ H E hook ω (.receive j job sid V J v) s z).serve (resolveT F T) l =
      pure ((s.welcome j job sid V J).elim (([], s, z), l) fun y =>
        (pick job.com J fun i => if i ∈ p.C then v i else slice ((s.gift i sid V).getD []) j).elim (([], s, z), l) fun u =>
          let d := digest F T (.name sid V y.2.key.1 y.2.key.2)
          (([1], { s with disk := s.disk ++ [⟨j, .moved d y.2 y.1 sid V, u⟩] }, z), .datum (.name sid V y.2.key.1 y.2.key.2) d :: l)) := by
  simp only [drive]
  rcases s.welcome j job sid V J with _ | ⟨c, old⟩
  · rfl
  · dsimp only
    cases pick job.com J fun i => if i ∈ p.C then v i else slice ((s.gift i sid V).getD []) j
    · rfl
    · simp [settle, hash]
theorem engine_receive (hook : Reshare.Hook p Q R σ) (ω : Coins p) (s : Reshare.State p) (z : σ) {j sid V J old new} (v)
    (hk : sid.1.kind = .reshare old new)
    (h : j ∉ p.C ∧ j ∈ new.members ∧ sid.1.Ok ∧ J ⊆ old.com.members ∧ ∀ i ∈ J, i ∈ p.C ∨ (i, sid, .shares V []) ∈ s.said) :
    Reshare.answer Γ H E hook ω (.receive j sid V J v) (s, z) =
      pure ((pick old.com J fun i => if i ∈ p.C then v i else slice (Reshare.node Γ H E ω s sid i V).1.sent j).elim ([], s, z) fun u =>
        ([1], { s with disk := s.disk ++ [(j, .moved old new sid.1.rows sid.2 V, u)] }, z)) := by
  simp only [Reshare.answer, hk]; rw [if_pos h]

theorem step_receive (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
    (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ}
    {s' : Reshare.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z')
    (j : Party p) (job : Job κ) (sid V : κ.Digest) (J : Finset (Party p)) (v : Party p → List Fq) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.receive j job sid V J v)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.receive j job sid V J v)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_receive]
  simp only [translate, welcome_blank_s, map_pure, Move.proc]
  have none' : s.procs[s.procs.length]? = none := List.getElem?_eq_none (le_refl _)
  rcases hw : s.welcome j job sid V J with _ | ⟨c, old⟩
  · simp only [Option.elim, none', Option.map_none, serve_pure, map_pure]
    exact .ret fun _ => ⟨rfl, rfl, hr, hZ⟩
  obtain ⟨a, rfl, h1, h2, h3, h4, x, hx, hj, hb, hl⟩ := welcome_some hw
  obtain ⟨M, hM⟩ := batch_of hb
  obtain ⟨obj, hlist, -⟩ := hi.joined x hx _ _ hM
  have hlist' := log_sub hu hlist
  rw [hj] at hlist'
  have hsid := sid'_eq hf hlist'
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  have hname : nameOf ρ a = name' ρ old :=
    (nameOf_lineAt hf hu (i := x.party) (job := x.job) (by rw [hj]; rfl) ((hi.honest n x hn).2.2.1.symm.trans hl)).1
  obtain ⟨-, hcom, hok, -⟩ := hf.list_ok _ _ _ _ _ hlist'
  have hcom' : (nameOf ρ a).com = (Job.reshare c a).com := hcom
  have eng := engine_receive (Γ := Γ) (H := H) (E := E) hook' ω s' z' (j := j) (sid := sid' ρ sid) (V := viewAt ρ V) (J := J)
    (old := nameOf ρ a) (new := κ.next c) v (by rw [hsid]; rfl) ⟨h1, h2, hsid ▸ hok, hcom' ▸ h3, fun i hi' => (h4 i hi').imp id fun hg => by
      obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 hg
      obtain ⟨y, hy, e, -, hyb, W, -, rest, d, -, -, hs, hd⟩ := hi.gifts _ (gift_some hu')
      obtain ⟨M', hM'⟩ := batch_of hyb
      exact (hr.said _ _ _).2 ⟨y, hy, e, _, hM', rfl, _, hs, by simp only [claim', hf.body_eq _ _ (log_sub hu hd)]⟩⟩
  rw [hcom', Reshare.pick_congr (v' := fun i => if i ∈ p.C then v i else slice ((s.gift i sid V).getD []) j) fun i hi' k => by
    by_cases hC : i ∈ p.C
    · simp only [if_pos hC]
    · obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 ((h4 i hi').resolve_left hC)
      simp only [if_neg hC, hu', Option.getD_some]
      rw [show u = _ from hr.gifts _ (gift_some hu')]] at eng
  simp only [serve_seq, move, serve_call, engineHost, eng, via_pure, pure_bind, Option.elim_some]
  cases pick (Job.reshare c a).com J fun i => if i ∈ p.C then v i else slice ((s.gift i sid V).getD []) j with
  | none =>
    simp only [Option.elim, none', Option.map_none, if_true, serve_pure, map_pure]
    exact .ret fun _ => ⟨rfl, rfl, hr, hZ⟩
  | some u =>
    simp only [Option.elim, none', Option.map_none, List.cons_ne_nil, if_false, serve_map]
    rw [shadow_serve hF g _ (by intro; rfl) (by intro; rfl) _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t)]
    simp only [settle, hash, serve_map, serve_call, resolveT_datum, map_pure, serve_pure, digest_table0]
    refine .ret fun _ => ⟨rfl, by simp [State.blank], ?_, hZm _ (List.suffix_cons _ _) fun m y hy => ⟨y, hy, .refl_s y⟩⟩
    have := rel_disk hr (giver_holds hf hi hu hr) ⟨j, .moved (digest F (table ρ F Γ H E g) (.name sid V old.key.1 old.key.2)) old c sid V, u⟩
    simp only [name', ← hname, hf.settingOf_eq _ _ _ _ _ hlist'] at this
    rw [hsid]
    exact rel_log this _
end Gyre.Records.Late
