import Nunatak.Engine.Proof.Prf
import Nunatak.Engine.Proof.GlueCalls
/-! # The engine's claims from their parts

`Realizes` follows from the two ends of the PRF term and the core of the simulation. `Unforgeable` follows from it and the
unforgeability of the protocol with ideal preprocessing, once the simulator makes no more signing requests than the forger that
it runs: it passes steps 1 and 2 of signing on one for one, and its asks of the ideal preprocessing are no signing requests. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Nunatak.Engine
open Classical Common Nunatak.Protocol
variable {F : Field₂} {M : EtaMac}

/-- **The engine realizes the ideal preprocessing**, given the core of the simulation. -/
theorem realizes_of (core : Core) : Realizes := by
  intro _ H expandA F M Fpr strong c B
  have h1 := prf_first (.plain H expandA) c Fpr strong B
  have h2 := prf_second (.plain H expandA) c Fpr strong B
  have h3 := core H expandA F M Fpr strong c B
  simp only [Common.Channels.prfMany, badGame] at h3 ⊢
  rw [h1]
  linarith

/-! ## The simulator's signing requests -/
section Requests
variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat)

/-- The mark of the signing requests among the simulator's calls. -/
abbrev isReq : W.Q ⊕ Protocol.Ask M → Bool := Sum.elim (fun _ => false) Protocol.Ask.isRequest

theorem toIdeal_isRequest {n : ℕ → Option ℕ} {x y : Protocol.Ask M} (h : toIdeal n x = some y) :
    y.isRequest = x.isRequest := by
  cases x <;> simp only [toIdeal, Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq] at h
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := h; rfl)
    | (subst h; rfl)

set_option maxHeartbeats 4000000 in
theorem plant_calls (rq : Request) (sd : Sid) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M)
    (pieceN : Party → ModPair) (z : SimState F M) : (plant W c a rq sd known hidden pieceN z).Calls (isReq W) 0 := by
  unfold plant
  repeat' (first
    | refine calls_bind0 ?_ fun _ => ?_
    | refine Prog.Calls.map ?_
    | refine Prog.Calls.ite ?_ ?_
    | refine calls_mapM0 _ (fun _ => ?_) _
    | refine calls_foldlM0 _ (fun _ _ => ?_) _ _
    | split
    | simp only []
    | exact Prog.Calls.call_zero rfl _
    | exact Prog.Calls.sample _ _
    | exact Prog.Calls.pure _ _)

set_option maxHeartbeats 4000000 in
theorem late_calls (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (zr : RState F M) (z : SimState F M) :
    (late W c seedP rq sd zr z).Calls (isReq W) 0 := by
  unfold late
  repeat' (first
    | refine calls_bind0 ?_ fun _ => ?_
    | refine Prog.Calls.map ?_
    | refine Prog.Calls.ite ?_ ?_
    | refine calls_mapM0 _ (fun _ => ?_) _
    | refine calls_foldlM0 _ (fun _ _ => ?_) _ _
    | split
    | simp only []
    | exact Prog.Calls.call_zero rfl _
    | exact Prog.Calls.sample _ _
    | exact Prog.Calls.pure _ _)

set_option maxHeartbeats 4000000 in
/-- The simulator's hook asks for no signing request but in its step of signing, once for a signing request. -/
theorem quiet_planted (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (pieceN : Party → ModPair) :
    Quiet (Hook.planted W c a Fpr key pieceN) (isReq W) where
  ora y z := by
    rcases y with q | q
    · exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
    · simp only [Hook.planted, fromTable]
      repeat' (first
        | exact plant_calls W c a _ _ _ _ _ _
        | refine calls_bind0 ?_ fun _ => ?_
        | refine Prog.Calls.map ?_
        | refine Prog.Calls.ite ?_ ?_
        | refine calls_mapM0 _ (fun _ => ?_) _
        | refine calls_foldlM0 _ (fun _ _ => ?_) _ _
        | split
        | simp only []
        | exact Prog.Calls.call_zero rfl _
        | exact Prog.Calls.sample _ _
        | exact Prog.Calls.pure _ _)
  src p rq sd z := by
    simp only [Hook.planted, drawHidden]
    repeat' (first
      | refine calls_bind0 ?_ fun _ => ?_
      | refine Prog.Calls.map ?_
      | refine Prog.Calls.ite ?_ ?_
      | refine calls_mapM0 _ (fun _ => ?_) _
      | refine calls_foldlM0 _ (fun _ _ => ?_) _ _
      | split
      | simp only []
      | exact Prog.Calls.call_zero rfl _
      | exact Prog.Calls.sample _ _
      | exact Prog.Calls.pure _ _)
  sign x z := by
    simp only [Hook.planted]
    split
    · rename_i y hy
      refine Prog.Calls.bind_le (b := 0) (Prog.Calls.call _) (fun _ => Prog.Calls.pure _ 0) ?_
      simp [toIdeal_isRequest hy]
    · exact Prog.Calls.pure _ _
  settle sP rq sd zr z := by
    simp only [Hook.planted]
    split
    · exact Prog.Calls.pure _ _
    · exact calls_bind0 (late_calls W c _ _ _ _ _) fun _ => Prog.Calls.pure _ _
end Requests

/-- **The simulator makes as many signing requests as the forger that it runs.** -/
theorem sim_requests [EarlyRule] {W : World} {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {B : Forger F M W} {N : ℕ}
    (h : B.Requests N) : (sim W c Fpr B).Requests N := by
  intro y
  simp only [sim]
  refine Prog.Calls.bind_le (a := N) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) (by omega)
  have hp : (B.rest y.2.2.2).Calls signReq N := h y.2.2.2
  simpa using Prog.Calls.serve (k := 1)
    (fun q zs => (quiet_planted W c y.1.1 Fpr y.2.2.1 y.2.1).step y.1.1.2 c y.2.1 q zs) hp _

/-- **Unforgeability of the protocol with its engine**, from the realization and the protocol's own unforgeability. -/
theorem unforgeable_of (r : Realizes) (pu : Protocol.Unforgeable) : Unforgeable := by
  intro _ H expandA F M Fpr c N L B hN hL
  have h1 := r H expandA F M Fpr false c B
  have h2 := pu H expandA M c N L (sim (.plain H expandA) c Fpr B) (sim_requests hN) hL
  simp only at h1 h2 ⊢
  linarith

/-- **Strong unforgeability of the protocol with its engine**, from the realization and the protocol's own strong
unforgeability. -/
theorem strongUnforgeable_of (r : Realizes) (ps : Protocol.StrongUnforgeable) : StrongUnforgeable := by
  intro _ H expandA F M Fpr c N L B hN hL
  have h1 := r H expandA F M Fpr true c B
  have h2 := ps H expandA M c N L (sim (.plain H expandA) c Fpr B) (sim_requests hN) hL
  simp only at h1 h2 ⊢
  linarith
end Nunatak.Engine
