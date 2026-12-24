import Ogive.Proof.Three.Order
/-! # The clerk keeps the order of steps: all moves, and the whole run -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Function Common Common.Hop Three.Front Clerk MarksStep
variable {Γ : Setting} {g : Table Γ} {s : All Γ} {σ : Clerk.State Γ}

theorem obeys_move (td : Tidies) (x : Ora .three Γ ⊕ Move Γ) (h : Link σ s) : Obeys g (Clerk.host x σ) s fun r => Link r.2 := by
  by_cases f : (extra s).Fine
  swap; · exact Obeys.dead f fun _ q => absurd q f
  obtain ⟨t, top, own⟩ := h f
  have mid (i) : Mid σ i (σ.keepers i) s := fun _ => ⟨t, top, fun j _ => own j, own i⟩
  have rest {x : Op Γ} (o : party x = none) (p : Pre (books s) (extra s) x) {r s'} (n : Next (plain 1) s.1 s.2.1 (books s) (extra s) x r (books s') (extra s'))
      (f' : (extra s').Fine) (i) : Kept (books s') (extra s') i (σ.keepers i) := (own i).other (by rw [o]; nofun) p n f'
  rcases x with z | m
  · refine Obeys.map (obeys_ask td t f trivial fun r s' n f' => ⟨(n f').2.1, ?_, rest (x := .ora z) rfl trivial (n f').1 f'⟩)
    obtain ⟨n, -⟩ := n f'
    generalize books s' = β', extra s' = e' at n f'
    cases n with
    | dead d => exact absurd f' d
    | idle c => exact c.elim
    | ora => exact ⟨top.dealt, top.keyed, top.attempts, top.making, top.sized⟩
  cases m with
  | deal r =>
    simp only [Clerk.host, Clerk.answer]; split_ifs with c
    · exact h
    · have p : Pre (books s) (extra s) (.deal r) := top.dealt (by simpa using c)
      refine Obeys.map (obeys_ask td t f p fun y s' n f' => ⟨(n f').2.1, ?_, rest rfl p (n f').1 f'⟩)
      obtain ⟨n, -⟩ := n f'
      generalize books s' = β', extra s' = e' at n f'
      cases n with
      | dead d => exact absurd f' d
      | idle c => exact c.elim
      | deal =>
        refine ⟨nofun, fun q => by simpa using q, top.attempts, top.making, fun pid P q => ?_⟩
        have := (top.sized pid P q).1
        rw [show (books s).key = none from p] at this; cases this
  | pool S J J' =>
    simp only [Clerk.host, Clerk.answer]; split_ifs with c
    · refine fun pid _ => ⟨t, ⟨top.dealt, top.keyed, top.attempts, fun pid' => ?_, fun pid' P q => ?_⟩, own⟩
      · rw [top.making]; dsimp only
        by_cases e : pid' = pid
        · subst e; rw [update_self]; cases σ.making pid' <;> rfl
        · rw [update_of_ne e]
      · dsimp only at q
        rcases upd_some q with ⟨rfl, q⟩ | ⟨-, q⟩
        · cases z : σ.making pid' <;> rw [z] at q <;> cases q
          exacts [⟨top.keyed c.1, c.2⟩, top.sized _ _ z]
        · exact top.sized _ _ q
    · exact h
  | toss pid named =>
    simp only [Clerk.host, Clerk.answer]
    cases c : (σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa with
    | none => exact h
    | some P =>
      obtain ⟨hP, room⟩ := Option.filter_eq_some_iff.1 c
      have room := of_decide_eq_true room
      obtain ⟨key, sz⟩ := top.sized _ _ hP
      have p : Pre (books s) (extra s) (.toss pid P.S P.J named) :=
        ⟨key, by rw [top.making, hP]; simp [Option.isNone_iff_eq_none.1 room.1], sz.1, sz.2.2.2.2.1.trans sz.2.2.2.2.2, top.attempts ▸ room.2⟩
      refine Obeys.map (obeys_ask td t f p fun y s' n f' => ⟨(n f').2.1, ?_, rest rfl p (n f').1 f'⟩)
      obtain ⟨n, -⟩ := n f'
      generalize books s' = β', extra s' = e' at n f'
      cases n with
      | dead d => exact absurd f' d
      | idle c => exact c.elim
      | toss =>
        refine ⟨top.dealt, top.keyed, congrArg (· + P.J) top.attempts, fun pid' => ?_, fun pid' Q q => ?_⟩
        · dsimp only
          by_cases e : pid' = pid
          · subst e; rw [update_self, update_self]; rfl
          · rw [update_of_ne e, update_of_ne e, top.making]
        · dsimp only at q
          rcases upd_some q with ⟨-, q⟩ | ⟨-, q⟩
          · cases q; exact ⟨key, sz⟩
          · exact top.sized _ _ q
  | keep i pid =>
    simp only [Clerk.host, Clerk.answer]; split
    · rename_i S J J' toss named c
      split_ifs with q
      · refine fun _ => ⟨t, ⟨top.dealt, top.keyed, top.attempts, top.making, top.sized⟩, fun j => ?_⟩
        dsimp only
        by_cases e : j = i
        · subst e; rw [update_self]
          exact (own j).keep ⟨⟨S, 0, toss, J, 0, 0, 0, named⟩, by rw [Option.mem_def, top.making, c]; rfl, rfl, rfl, rfl, q⟩
        · rw [update_of_ne e]; exact own j
      · exact h
    · exact h
  | commit i pid b K => simp only [Clerk.host, Clerk.answer]; exact obeys_at (obeys_commit td (mid i) f _ _ _)
  | «open» i pid b K cm sum => simp only [Clerk.host, Clerk.answer]; exact obeys_at (obeys_open td (mid i) f _ _ _ _ _)
  | take i pid b K sd => simp only [Clerk.host, Clerk.answer]; exact obeys_at (obeys_take td (mid i) f _ _ _ _)
  | list i r => simp only [Clerk.host, Clerk.answer]; exact obeys_at (obeys_list td (mid i) f _)
  | score i d₁ r => simp only [Clerk.host, Clerk.answer]; exact obeys_at (obeys_score td (mid i) f _ _)
  | release i d₁ n told => simp only [Clerk.host, Clerk.answer]; exact obeys_at (obeys_release td (mid i) f _ _ _)
  | reclaim i d₁ value => simp only [Clerk.host, Clerk.answer]; exact obeys_at (obeys_reclaim td (mid i) f _ _)
theorem obeys_run (td : Tidies) (p : Prog (Ora .three Γ ⊕ Move Γ) (Reply Γ) Forgery) (h : Link σ s) : Obeys g (p.serve Clerk.host σ) s fun _ _ => True := by
  induction p generalizing σ s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b h
  | ask x k ih => exact (obeys_move td x h).bind fun r _ q => ih r.1 q
theorem _root_.Ogive.Three.Proof.orders (td : Tidies) : Orders := fun Γ 𝒜 => by
  refine ⟨hop_after fun a x => lazy_le_of_fixed _ fun g => le_of_eq ?_, counts3 𝒜⟩
  have link : Link (Clerk.start : Clerk.State Γ) (first a x) := fun _ => ⟨(td Γ _).1, ⟨fun _ => rfl, nofun, rfl, fun _ => rfl, nofun⟩,
    fun _ => ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun⟩⟩
  have := (Obeys.map (f := Prod.fst) (P := fun _ _ => True) (obeys_run (g := g) td (𝒜 a) link)).same
  rw [after, after, fixed_bind, fixed_bind, clerk, this]; rfl
end Ogive.Three.Proof.OrderStep
