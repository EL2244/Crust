import SeedEngine.Keyed.Proof.Base
import SeedEngine.Proof.Game.SumsSameTied
/-! What a party sends and keeps reads only the labels that it asks for. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open SeedEngine.Proof.Game (Sees)
variable {G : Setting} [G.Chosen] {X : G.Profile}

/-- Two tables agree at the labels that meet p and name a key of j. -/
def AgreeOn (j : G.H) (p : G.Use → Prop) (t t' : G.Table) : Prop := ∀ u, Has j u.key → p u → entries t u = entries t' u

theorem AgreeOn.mono {j : G.H} {p p' : G.Use → Prop} {t t' : G.Table} (h : AgreeOn j p t t') (i : ∀ u, p' u → p u) :
    AgreeOn j p' t t' := fun u a b => h u a (i u b)

theorem hashOnly_give {α : Type} (t : G.Program → G.Answers) (p : Prog G.Hash (Hash.Ans G) α) :
    (hashOnly p).via (give t) = p := by
  rw [hashOnly, via_via]
  simp only [via_call, give]
  exact via_self p

theorem collect_give (t : G.Program → G.Answers) (j : G.H) (P : G.Program) (l : List G.Use) :
    ∃ a : G.Answers, (collect j P l).via (give t) = pure a ∧ ∀ u ∈ l, a u = t P u := by
  induction l with
  | nil => exact ⟨_, rfl, nofun⟩
  | cons u l ih =>
    obtain ⟨a, e, ha⟩ := ih
    refine ⟨update a u (t P u), ?_, fun v hv => ?_⟩
    · simp only [collect, via_bind, via_call, give, pure_bind, via_map, e, map_pure]
    · by_cases c : v = u
      · subst c; exact update_self ..
      · rw [update_of_ne c]; exact ha v ((List.mem_cons.1 hv).resolve_left c)

theorem reading_give (t : G.Program → G.Answers) (j : G.H) (P : G.Program) (p : G.Use → Prop) {T : G.Table}
    (hT : ∀ u, Has j u.key → entries T u = t P u) :
    ∃ a : G.Table, (reading j P p).via (give t) = pure a ∧ AgreeOn j p a T := by
  obtain ⟨a, e, ha⟩ := collect_give t j P (univ.filter fun u => Has j u.key ∧ p u).toList
  refine ⟨a.table, by rw [reading, via_map, e, map_pure], fun u h₁ h₂ => ?_⟩
  rw [entries_table, hT u h₁]
  exact ha u (by simp [h₁, h₂])

theorem has_pair {j l : G.H} (h : l ≠ j) : Has j (.inr (.inl s(j, l))) := ⟨Sym2.mem_mk_left _ _, by simpa using h.symm⟩

theorem has_pair' {j l : G.H} (h : l ≠ j) : Has j (.inr (.inl s(l, j))) := ⟨Sym2.mem_mk_right _ _, by simpa using h⟩

theorem held_congr {j : G.H} {n : G.Dg} {t t' : G.Table} (h : AgreeOn j (fun u => ∃ U, u = .seed n U) t t') :
    Program.held j (t.src n) = Program.held j (t'.src n) := by
  funext U
  unfold Program.held
  split_ifs with hU
  exacts [rfl, congrArg (fun a => some a.1) (h (.seed n U) hU ⟨U, rfl⟩)]

variable {L : G.Live} {j : G.H} {t t' : G.Table}

theorem wants_seed (h : AgreeOn j L.Wants t t') : AgreeOn j (fun u => ∃ U, u = .seed L.view.rid U) t t' :=
  h.mono fun _ ⟨_, e⟩ => e ▸ rfl

theorem sees_world (h : AgreeOn j L.Wants t t') : Sees L.req.prog j (L.world t) (L.world t') :=
  ⟨fun U hU => ⟨congrArg (·.1) (h (.seed L.view.rid U) hU rfl), congrArg (·.2.1) (h (.seed L.view.rid U) hU rfl)⟩,
    fun _ _ _ => rfl⟩

theorem padded_congr (hP : L.req.prog.Shape X) (h : AgreeOn j L.Wants t t') (hl : L.view.len < L.req.prog.last) (y : G.Entry) :
    L.padded t j y = L.padded t' j y := by
  funext x
  have hs := sees_world h
  have hp : padding L.req.prog t L.view j (fun _ => True) x = padding L.req.prog t' L.view j (fun _ => True) x := by
    unfold padding
    split_ifs
    · cases x with
      | bundle b =>
        refine sum_congr rfl fun B hB => congrArg (· * _) ?_
        simp only [mem_filter] at hB
        exact congrFun (h (.cover _ L.view.now B) ⟨hB.2, hB.1.1⟩ ⟨hl, rfl, rfl⟩) b
      | _ => rfl
    refine sum_congr rfl fun l hl' => ?_
    have ne : l ≠ j := by
      rintro rfl
      simp at hl'
    exact congrArg (fun m : G.Msg => signed j l (m x)) (h (.pad _ L.view.now s(j, l)) (has_pair ne) ⟨hl, rfl, rfl⟩)
  simp only [Live.padded]
  rw [hs.term hP (fun _ _ _ => rfl) (fun _ _ _ => rfl), hp, hs.own]

theorem message_congr (hP : L.req.prog.Shape X) (h : AgreeOn j L.Wants t t') (hl : L.view.len < L.req.prog.last) (y : G.Entry) :
    L.message t j y = L.message t' j y := by
  funext z x
  simp only [Live.message, padded_congr hP h hl]
  split_ifs with c
  · exact (sees_world h).listed hP (by rw [c.1]; exact Nat.succ_ne_zero _) c.2 _ _ _ _
  · rfl
  · rfl

theorem toward_congr (hP : L.req.prog.Shape X) (h : AgreeOn j L.Wants t t') (hl : L.req.prog.last ≤ L.view.len) (w : G.H) :
    L.toward X t w j = L.toward X t' w j := by
  funext c
  have hb := (sees_world h).blinded hP (fun _ _ _ => rfl) (fun _ _ _ => rfl) c L.view.seen (b := fun U => t.blind L.view.rid U w c)
    (b' := fun U => t'.blind L.view.rid U w c) fun U hU => congrArg (fun a => a.2.2 w c) (h (.seed L.view.rid U) hU rfl)
  have hv : ∑ l ∈ L.req.prog.ends w j, signed j l (t.verdict L.view.now w s(j, l) c) =
      ∑ l ∈ L.req.prog.ends w j, signed j l (t'.verdict L.view.now w s(j, l) c) := by
    refine sum_congr rfl fun l hl' => ?_
    have ne : l ≠ j := by
      unfold Program.ends at hl'
      split_ifs at hl' with c
      exacts [ne_of_mem_erase hl', fun e => c (e ▸ hl')]
    exact congrArg (fun m : G.Ver => signed j l (m c)) (h (.verdict L.view.now w s(j, l)) (has_pair ne) ⟨hl, rfl⟩)
  simp only [Live.toward]
  rw [hb, hv]

theorem send_congr (hP : L.req.prog.Shape X) (h : AgreeOn j L.Wants t t') (y : G.Entry) :
    L.send X t j y = L.send X t' j y := by
  simp only [Live.send]
  split_ifs with c
  · simp only [message_congr hP h c]
  · simp only [message_congr hP h c]
  · simp only [toward_congr hP h (not_lt.1 c)]

theorem result_congr (hP : L.req.prog.Shape X) (h : AgreeOn j L.Wants t t') : L.result t j = L.result t' j := by
  have hs := sees_world h
  simp only [Live.result]
  congr 1
  funext s o
  cases e : L.req.prog.out s o with
  | none => rfl
  | some u =>
    obtain ⟨h₁, h₂⟩ := hP.outputs s o u e
    simp only [Option.map_some]
    rw [(hs.near fun _ _ _ => rfl).wire h₁ False.elim]
    split_ifs with c
    · exact congrArg (fun v => some (Held.mk _ _ (some v))) (hs.knows.wire h₁ (h₂ j c) none _)
    · rfl

end SeedEngine.Keyed.Proof
