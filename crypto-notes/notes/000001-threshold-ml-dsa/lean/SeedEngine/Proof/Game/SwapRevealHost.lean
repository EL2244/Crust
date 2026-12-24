import SeedEngine.Proof.Game.SwapKeeps
/-! The answers of the helper when it reveals values. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
namespace Reveal
variable {s : Vault G} {rid : G.Dg} {B : G.Record} {S : Finset G.Spot} {v : G.Seen} {zc : ℕ → G.K.Λ} {ask : Finset G.Place}

/-- The answer and the public state after the values `m` are revealed. -/
def revealed (s : Vault G) (T : Tape G) (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (zc : ℕ → G.K.Λ) (ask : Finset G.Place)
    (m : G.Msg) : G.Msg × Vault G × Tape G :=
  (m, plug (s.shown rid S v zc ask m fun b =>
    if b then T.tab (.coin rid true (m (.coin true))) ≠ none else T.tab (.coin rid false (m (.coin false))) ≠ none) blankΩ,
    wipe (wipe T))

/-- The true replies of the places `S`. -/
def trueMsg (s : Vault G) (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (zc : ℕ → G.K.Λ) : G.Msg := fun y =>
  match s.F.records rid with
  | some B => if h : y ∈ S ∧ ∃ j x, B.priv j = some x then actual B.req.prog (s.world rid B) (privs B h.2) v zc y else 0
  | none => 0

/-- What the functionality shows. -/
def shownBy (s : G.Func) (rid : G.Dg) (places : Finset G.Place) : G.Replies := fun p =>
  match s.records rid with
  | some B =>
    if h : B.Joined ∧ p ∈ places ∧ B.req.prog.round p ≤ B.stage + 1 ∧ (B.req.prog.Loose p ∨ ∃ how, B.req.prog.Opens p how) ∧
        ∃ j x, B.priv j = some x then
      let x := h.2.2.2.2.choose_spec.choose
      B.req.prog.truth (B.hand (s.streams B.req.prog rid)) (B.privs x) (B.run (s.streams B.req.prog rid) x) p
    else 0
  | none => 0

/-- Shown values at the asked places, and fresh values at the others. -/
def drawnMsg (a : G.Replies) (S : Finset G.Spot) (ask : Finset G.Place) (u : G.Msg) : G.Msg := fun y =>
  if y ∈ S then (match y with | .prog p => if p ∈ ask then a p else u (.prog p) | y => u y) else 0

theorem host_true (ω : Omega G) (T : Tape G) :
    pubHost X M true ω (.inr (.reveal rid S v zc ask)) (s, T) =
      .pure (revealed s T rid S v zc ask (trueMsg (plug s ω) rid S v zc)) := by
  simp only [pubHost, vault₀, reveals, if_true, pure_bind, lawWith_call_seq, tape', tape, PMF.pure_map, PMF.pure_bind,
    lawWith_pure]
  rfl

theorem host_false (ω : Omega G) (T : Tape G) :
    pubHost X M false ω (.inr (.reveal rid S v zc ask)) (s, T) =
      ((unif G.Msg).map (drawnMsg (shownBy (plug s ω).F rid ask) S ask)).bind
        fun m => .pure (revealed s T rid S v zc ask m) := by
  have e : lift (adversary M (.show rid ask) (plug s ω).F) = pure (shownBy (plug s ω).F rid ask, (plug s ω).F) := rfl
  simp only [pubHost, vault₀, reveals, e, Bool.false_eq_true, if_false, pure_bind, bind_assoc, lawWith_sample_seq,
    lawWith_call_seq, tape', tape, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.map_bind, PMF.bind_map]
  rfl

theorem shown_empty (m : G.Msg) (hit : Bool → Prop) : s.shown rid ∅ v zc ask m hit = s := by
  simp [Vault.shown]

theorem reveal_empty (hs : Inv X M s) (T : Tape G) (hl : ∃ ω, Left M (plug s ω)) (hr : ∃ ω, Right M (plug s ω)) (ok) :
    Link X M (s, T) ok (fun ω => pubHost X M true ω (.inr (.reveal rid ∅ v zc ask)) (s, T))
      fun ω => pubHost X M false ω (.inr (.reveal rid ∅ v zc ask)) (s, T) := by
  refine Linked.static hl hr fun ω ω' _ _ _ => ?_
  have e1 : trueMsg (plug s ω) rid ∅ v zc = 0 := funext fun y => by
    unfold trueMsg; split <;> simp
  have e2 : drawnMsg (shownBy (plug s ω').F rid ask) ∅ ask = fun _ => 0 := funext fun u => funext fun y => by simp [drawnMsg]
  rw [host_true, host_false, e1, e2]
  refine ⟨by simp [PMF.bind_map, comp_def], fun r hr => ?_⟩
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  simp only [revealed, shown_empty]
  exact (Follows.of_records hs hs.tables (fun _ => rfl) rfl).keeps hs
end Reveal

end SeedEngine.Proof.Game.Swap
