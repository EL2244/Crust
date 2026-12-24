import KeyMoves.Proof.EngineUpperUser
import KeyMoves.Proof.EngineRunsNormal
import MoulinTables.Proof.Engine.Runs.ToRuns

/-! # Upper digits of the stored key do not show in the functionality -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Over MoulinTables.Run.Normal
open MoulinTables.Run.Kernel Upper
attribute [local instance] exactDraws
namespace Team
variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) (υ : t.F.Dg → t.F.Rounds) {f f' : t.G.Func}

def stores : t.G.Both → Bool | .inl (.store ..) => true | _ => false
theorem runs_up (z) (s s' : t.G.Func) (hz : Swap.inCode (F := t.F) t.stores z = false) (u : Up s s') :
    Tie (fun a b => a.1 = b.1 ∧ Up a.2 b.2) (runsCode t.X z s) (runsCode t.X z s') := by
  rcases z with ((c | c) | z) | z
  · exact (user_up t.X u c fun _ _ _ _ e => by subst e; cases hz).via _
  · exact (adv_up u c).via _
  all_goals exact (Tie.same (leaves_true _)).map fun _ _ e => ⟨e.1, u⟩
/-- Only the call for the key stores. -/
theorem host_quiet (up : Bool) (c) (hc : ∀ a b, c ≠ .inr (.key a b)) (h : t.F.Home) :
    t.host Q key (t.F.runPorts t.C t.C') up υ c h = t.host Q key (t.F.runPorts t.C t.C') false υ c h ∧
      (t.host Q key (t.F.runPorts t.C t.C') false υ c h).Calls (Swap.inCode t.stores) 0 := by
  have e : t.host Q key (t.F.runPorts t.C t.C') false υ c h =
      Swap.hosting Q { t.F.runPorts t.C t.C' with store := fun _ _ _ => pure () } key υ c h := by
    rcases c with z | x
    · rfl
    · cases x <;> first | rfl | exact (hc _ _ rfl).elim
  refine ⟨by rcases c with z | x; rfl; cases x <;> first | rfl | exact (hc _ _ rfl).elim, ?_⟩
  rw [e]
  refine Swap.calls_hosting (o := t.stores) Q { t.F.runPorts t.C t.C' with store := fun _ _ _ => pure () } (c := fun _ => false) (fun _ _ _ => trivial) (fun _ => Prog.Calls.call_zero rfl _) (fun _ _ => Prog.Calls.call_zero rfl _)
    (fun _ => Prog.Calls.call_zero rfl _) (fun _ _ => Prog.Calls.call_zero rfl _) (fun z => ?_) key υ c h
  cases z
  case fix => trivial
  case enter => exact Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.call_zero rfl _) (fun _ => Prog.Calls.call_zero rfl _) le_rfl
  all_goals exact Prog.Calls.call_zero rfl _
theorem stores_up (hC : t.C ⊆ t.C'.1) (b k) (l : List (t.F.R.Slot × Frame.Entry)) (u : Up f f') : Tie (fun a b => Up a.2 b.2)
    ((l.forM fun l => port ((t.raise (t.F.runPorts t.C t.C') (t.upper b)).store l (coefficient key l.2)
      (t.F.words.pts.fill (t.F.words.slot l.1) t.C'.1 (coefficient key l.2) (b k l)))).serve (runsCode t.X) f)
    ((l.forM fun l => port ((t.F.runPorts t.C t.C').store l (coefficient key l.2)
      (t.F.words.pts.fill (t.F.words.slot l.1) t.C'.1 (coefficient key l.2) (b k l)))).serve (runsCode t.X) f') := by
  induction l generalizing f f' with
  | nil => exact .pure u
  | cons i l ih =>
    simp only [List.forM_eq_forM, List.forM_cons, serve_seq] at ih ⊢
    exact ih (store_up hC u i _ _ _)
theorem onFunc_up (hC : t.C ⊆ t.C'.1) (c) (h : t.F.Home) (u : Up f f') : Tie (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Up a.2.2 b.2.2)
    (t.onFunc Q key true υ c (h, f)) (t.onFunc Q key false υ c (h, f')) := by
  refine Tie.map (R := fun a b => a.1 = b.1 ∧ Up a.2 b.2) ?_ fun a b e => ⟨by rw [e.1], by rw [e.1], e.2⟩
  by_cases hc : ∀ a b, c ≠ .inr (.key a b)
  · rw [(t.host_quiet Q key υ true c hc h).1]
    exact Tie.serve t.runs_up (t.host_quiet Q key υ true c hc h).2 u
  push Not at hc
  obtain ⟨a, b, rfl⟩ := hc
  simp only [host, turn, if_true, Bool.false_eq_true, if_false]
  split_ifs
  all_goals first | exact .pure ⟨rfl, u⟩ | skip
  all_goals
    rw [serve_seq, serve_seq]
    exact (t.stores_up key hC b _ _ u).bind fun _ _ e => .pure ⟨rfl, e⟩
end Team

theorem upperDigits : UpperDigits := fun t Q key g α P φ k ε J => by
  rw [Team.runs_normal, Team.runs_normal]
  refine mean_mono _ fun υ _ => mean_mono _ fun h _ => ?_
  have S : MoulinCores.Sim (fun a b : (t.F.Home × t.G.Func) × Common.Tab (ZV t.F t.C t.C') => a.1.1 = b.1.1 ∧ Up a.1.2 b.1.2 ∧ a.2 = b.2)
      (Common.under (ro ν) (t.onFunc Q key true υ)) (Common.under (ro ν) (t.onFunc Q key false υ)) := by
    rintro c ⟨⟨h, f⟩, T⟩ ⟨⟨_, f'⟩, _⟩ ⟨rfl, u, rfl⟩
    exact Coupled.map ((t.onFunc_up Q key υ J.sets.2 c h u _ _ T).mono (fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2, e.2⟩) le_rfl le_rfl)
  let ψ (r : α × (t.F.Home × t.G.Func) × Common.Tab (ZV t.F t.C t.C')) := ind (φ r.1 r.2.1.1.desk.book.signed)
  have := S.run P (s := (({}, first h), t.filledHash g)) (t := (({}, first h), t.filledHash g))
    ⟨rfl, ⟨_, _, fun _ => 0, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨0, by rw [mul_zero, add_zero]; rfl⟩, fun _ _ _ => rfl, nofun⟩, rfl⟩ ψ ψ
    (fun _ => ind_le_one _) fun a b e => by simp only [ψ, e.1, e.2.1, le_refl]
  rw [one_mul, add_zero] at this
  exact (mean_lawWith_serve _ _ _ _ _ fun r => ψ (r.1.1, r.1.2, r.2)).trans_le
    (this.trans_eq (mean_lawWith_serve _ _ _ _ _ fun r => ψ (r.1.1, r.1.2, r.2)).symm)

end KeyMoves.OnEngine
