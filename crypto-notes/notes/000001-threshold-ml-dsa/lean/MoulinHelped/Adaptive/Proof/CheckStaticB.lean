import MoulinHelped.Adaptive.Proof.CheckDefs
import MoulinHelped.Adaptive.Proof.CheckStaticA
/-! # Worlds that differ in streams which no run reads -/
open MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable [Bad] {G : Setup} {ρ : Task G → Plan} {w : World G} {I : SessionId G} {T T₀ : Table G} {v c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

theorem echo_parties (hw : w.Sane ρ) (hc : w.runs[c]? = some a) (hn : a.transcript.task.receivers = ∅) :
    ∀ y ∈ a.log, y.1.echo ⊆ a.transcript.task.parties := fun y hy => by
  have f := hw.runs c a hc
  have hi : a.party ∈ a.transcript.task.parties := by simpa [hn] using (mem_sdiff.1 f.task.2).1
  refine (Echoes.party (P := ρ a.transcript.task) hi hn).sent a.transcript.gots y.1 ?_
  have := f.sent
  rw [steps] at this
  rw [← this]
  exact List.mem_map.2 ⟨y, List.mem_reverse.2 hy, rfl⟩
/-- The world with the one table T. -/
abbrev retab (w : World G) (I : SessionId G) (T : Table G) : World G := { w with tables := [(I, T)] }
section
variable (ht : w.tables = [(I, T₀)]) (ho : ∀ b ∈ w.runs, b.transcript.sid = some I → (retab w I T).own b = w.own b)
include ht ho
theorem retab_own : ∀ b ∈ w.runs, (retab w I T).own b = w.own b := fun b hb => by
  rcases e : b.transcript.sid with _ | J
  · simp [World.own, e]
  by_cases hJ : J = I
  · exact ho b hb (hJ ▸ e)
  · have : (J == I) = false := by simpa using hJ
    simp [World.own, e, ht, List.lookup, this]
theorem retab_holds : (retab w I T).holds = w.holds := by
  funext d j
  unfold World.holds
  rw [show (retab w I T).peerRun d j = w.peerRun d j from rfl]
  rcases e : w.peerRun d j with _ | b
  · rfl
  · exact retab_own ht ho b (List.mem_of_find?_eq_some e)
theorem retab_sane (hw : w.Sane ρ) : (retab w I T).Sane ρ := by
  have hi : (retab w I T).index = w.index := by funext d; simp [World.index, ht]
  refine ⟨⟨fun c a ha => ?_, ⟨hw.count.1, ?_, hw.count.2.2⟩, by simp, hw.tags, hw.passed⟩, fun a ha y hy => ?_⟩
  · have f := hw.runs c a ha
    exact ⟨f.task, f.nonce, fun h => ⟨(f.mate h).1, hi ▸ (f.mate h).2⟩, f.sent, f.wait, f.kept, f.length, f.tested, f.early⟩
  · have := hw.count.2.1
    rw [ht] at this
    exact this
  · rw [retab_own ht ho a ha]; exact hw.seen a ha y hy
theorem retab_safe (h : w.Safe ρ I v) : (retab w I T).Safe ρ I v := by
  have hp : (retab w I T).points ρ = w.points ρ := by funext d b j; simp only [World.points, retab_holds ht ho]
  have hq : (retab w I T).pointsK = w.pointsK := by funext d b j; simp only [World.pointsK, retab_holds ht ho]
  have hd : (retab w I T).dealt ρ = w.dealt ρ := by funext d b; simp only [World.dealt, hp]
  have he : (retab w I T).err ρ = w.err ρ := by funext d b j; simp only [World.err, hp]
  have hP : (retab w I T).dealtP ρ = w.dealtP ρ := by funext d b n; simp only [World.dealtP, hd]
  refine h.imp id fun ⟨a, hL, hb⟩ => ⟨a, hL, fun ⟨y, hy, e⟩ => hb ⟨y, hy, ?_⟩⟩
  have h1 : (retab w I T).coinP ρ = w.coinP ρ := by funext d n; simp only [World.coinP, hP]
  have h2 : (retab w I T).coinQ ρ = w.coinQ ρ := funext fun d => congrArg (fun f : Transcript G → Bool → Vals => (wide (f d false)).2) hd
  have h3 : (retab w I T).badP ρ = w.badP ρ := by
    have hF : (retab w I T).FitP ρ = w.FitP ρ := by funext d; unfold World.FitP; rw [he]
    have hR : (retab w I T).rootsP ρ = w.rootsP ρ := by funext d; unfold World.rootsP; rw [he]
    funext d l γ n
    unfold World.badP
    rw [hF, hR, hP]
  have h4 : (retab w I T).badQ ρ = w.badQ ρ := by funext d; unfold World.badQ World.FitQ World.rootsQ; rw [he]
  rwa [hq, h1, h2, h3, h4] at e
end
/-- Surroundings with fixed draws. -/
def given (T : Table G) (u : ℕ → Pair) : Mode G Id where
  table _ := T
  dither _ _ := u
  takes _ _ := true
  firstCommit _ _ _ := fun _ => 0
  enter _ := .quiet
  online
    | .ora z => (Moulin.Proof.Box.Ora.law z).support_nonempty.some | .look => ([], [], []) | .next .. => .quiet | .sign .. => .quiet
    | .fastSign .. => .quiet | .fastNext .. => .quiet | .peek .. => .other
theorem settle_is_go {m : Type → Type} [Monad m] (μ : Mode G m) (nd : ∀ κ, k ≠ .done κ) : w.settle μ c a k = pure (go w c a k) := by
  cases k with
  | send s k => rfl
  | fail => rfl
  | done κ => exact absurd rfl (nd κ)
  | ask x k => exact x.elim
omit [Bad] in
theorem dith_off {u} (hu : u ∈ (dith a).support) (h : ¬ Draws a) : u = a.own.2 := by
  rw [dith, if_neg h] at hu
  exact (PMF.mem_support_pure_iff _ _).1 hu
/-- The reply is a move from the world with the table T, or from the world with no table. -/
theorem moves_go (hc : w.runs[c]? = some a) (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
    (hh : w.hears c r p = some (.inr k)) (nd : ∀ κ, k ≠ .done κ) (ht : w.tables = [] ∨ w.tables = [(I, T)]) {u} (hu : u ∈ (dith a).support) :
    Moves ρ w (.reply c r p) (go (retab w I T) c (heard a r p u) k) := by
  refine ⟨given T u, ?_⟩
  have hd : w.drawn (given T u) ⟨a.transcript.task, r :: a.transcript.past⟩ = retab w I T := by
    rcases ht with ht | ht
    · simp only [World.drawn, hI, ht, List.lookup, Option.isSome_none, Bool.false_eq_true, if_false]; rfl
    · simp only [World.drawn, hI, ht, List.lookup, beq_self_eq_true, Option.isSome_some, if_true]
      show w = _
      rw [retab, ← ht]
  rw [answer_reply_id _ hc hh, hd, settle_is_go _ nd]
  by_cases h : Draws a
  · rw [if_pos h]; rfl
  · rw [if_neg h, ← dith_off hu h]; rfl
theorem host_go {U : Above G} {aim : Aim G} (s : U.σ) (hc : w.runs[c]? = some a)
    (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hh : w.hears c r p = some (.inr k))
    (nd : ∀ κ, k ≠ .done κ) (hl : (w.tables.lookup I).isSome) : Stop.host ρ U aim (.reply c r p) (w, s) =
      (dith a).map fun u => ((go w c (heard a r p u) k).1, (go w c (heard a r p u) k).2, s) := by
  simp only [Stop.host, step, answer_reply ρ _ w hc hh, World.drawn, hI, if_pos hl, pure_bind, settle_is_go _ nd, dith]
  by_cases h : Draws a
  · simp only [if_pos h]
    show PMF.map _ (PMF.bind (PMF.map _ _) _) = _
    rw [PMF.bind_map, PMF.map_bind]
    exact (congrArg _ (funext fun u => PMF.pure_map _ _)).trans (PMF.bind_pure_comp _ _)
  · simp only [if_neg h, pure_bind]
    show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map, PMF.pure_map]
end MoulinHelped.Adaptive.Chk
