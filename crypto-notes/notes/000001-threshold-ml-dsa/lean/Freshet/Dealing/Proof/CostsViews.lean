import Freshet.Dealing.Statement.Costs
import Freshet.Dealing.Proof.CostsTools
import Freshet.Dealing.Proof.Counts
import Common.Tools.Calls
/-! # The moves of the reduction that are neither calls nor votes (proof of `ViewsMoves`)

The first layer marks each view whose polynomials it gave to the views game, and each session once its keys and once its
nonces went there. The potential `owed` counts the moves that the marks still allow, so these moves cost nothing more. A
request for a table adds at most `K` moves `entry`. The second layer adds calls of `G` alone. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
open Freshet.Core.Counts (Within within_pure within_bind' within_map within_budget_mono within_weaken within_sample_seq)

variable {G : Setting} {α : Type} {σ : Fin G.U}
/-- The moves of the views game that are neither calls nor votes. -/
abbrev rest (m : VMove G) : Bool := !(m.isH || m.isG || m.isVote)
/-- The moves `deal`, `key` and `table` that the reduction may still make, over all sessions. -/
def owed (sm : Sim G) : ℕ :=
  (∑ σ, ∑ v, if sm.dealtV σ v then 0 else 1) + (∑ σ, if sm.keyed σ then 0 else G.K) + ∑ σ, if sm.tabled σ then 0 else G.K
/-- A new mark lowers the sum over the unmarked places by its term. -/
theorem sum_mark {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → Bool} {i : ι} (h : ¬ f i = true) (c : ℕ) :
    (∑ x, if update f i true x then 0 else c) + c = ∑ x, if f x then 0 else c := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have : ∑ x ∈ univ.erase i, (if update f i true x then 0 else c) = ∑ x ∈ univ.erase i, (if f x then 0 else c) :=
    Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [update_self, this, h, if_true, Bool.false_eq_true, if_false]
  omega

/-! ## Leaves -/
theorem liftV_p (m : VMove G) : Paid rest owed (liftV m) (rest m).toNat := Paid.lift (Prog.Calls.call m)
theorem liftV_one (m : VMove G) : Paid rest owed (liftV m) 1 := (liftV_p m).mono (Bool.toNat_le _)
theorem getL_p : Paid rest owed (getL : SM G (LState G)) 0 := Paid.map (Paid.get _)
theorem modifyL_p (f : LState G → LState G) : Paid rest owed (modifyL f) 0 := Paid.modify (fun _ => by exact le_rfl) _
theorem draw_p (p : PMF α) : Paid rest owed (draw p : SM G α) 0 := Paid.lift (Prog.Calls.sample _ _)
theorem ownRead_p (z : Point G) : Paid rest owed (ownRead z) 0 := Paid.fn fun sm => by
  simp only [ownRead]; split
  · exact within_pure ⟨Nat.le_add_left _ _, trivial⟩
  · exact within_sample_seq fun _ => within_pure ⟨Nat.le_add_left _ _, trivial⟩
theorem ownWrite_p (z : Point G) (v : z.Ans) : Paid rest owed (ownWrite z v) 0 := modifyL_p _
theorem hidV_p (i : HidIdx G) : Paid rest owed (hidV i) 0 := draw_p _
theorem ask_p (z : Point G) : Paid rest owed (ask z) 0 := by
  cases z
  case h x => exact liftV_p (.hash x)
  case g z => exact liftV_p (.oracle z)
  case coins => exact Paid.bind0 getL_p fun _ => Paid.pure ..
  all_goals exact ownRead_p _
theorem runO_p (p : O G α) : Paid rest owed (runO p) 0 := Paid.fn fun sm =>
  serve_paid (o' := fun _ => false) (k := 0) (fun z s => by simpa using (ask_p z).out s) (Prog.Calls.none p 0) sm

/-! ## Steps with none of these moves -/
theorem syncV_p (κ : Fin G.U) : Paid rest owed (syncV κ) 0 := modifyL_p _
theorem ensureRowsV_p (κ : Fin G.U) (i : Party G) : Paid rest owed (ensureRowsV κ i) 0 := by
  unfold ensureRowsV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem ensureAllRowsV_p (κ : Fin G.U) : Paid rest owed (ensureAllRowsV κ) 0 := by
  unfold ensureAllRowsV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact ensureRowsV_p ..
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem ensureLotV_p (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : Paid rest owed (ensureLotV κ A i a) 0 := by
  unfold ensureLotV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem ensureMasterV_p (κ : Fin G.U) (A : Mat) (i : Party G) : Paid rest owed (ensureMasterV κ A i) 0 := by
  unfold ensureMasterV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact ensureLotV_p ..
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem drawHoldingV_p  : Paid rest owed (drawHoldingV : SM G (Holding G)) 0 := by
  unfold drawHoldingV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem drawSentV_p (κ : Fin G.U) (l : Party G) : Paid rest owed (drawSentV κ l) 0 := by
  unfold drawSentV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact drawHoldingV_p
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem showSpareV_p (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G)
    (acc : Party G → Lot G → Option (Pair × Op × Op)) : Paid rest owed (showSpareV κ a i b acc) 0 := by
  unfold showSpareV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact ensureLotV_p ..
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem markTarget_p (κ : Fin G.U) (e : Party G × Lot G) : Paid rest owed (markTarget κ e) 0 := by
  unfold markTarget
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem ensurePlacesV_p (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : Paid rest owed (ensurePlacesV κ a π w) 0 := by
  unfold ensurePlacesV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact ensureLotV_p ..
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem nonceOne_p (κ : Fin G.U) (π : Plan G) (v : Fin G.V) (x : Pad G.b × (G.C → Share G)) : Paid rest owed (nonceOne κ π v x) 0 := by
  unfold nonceOne
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact markTarget_p ..
    | ((with_reducible refine Paid.modify (fun _ => ?_) _); exact le_rfl)
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem runAct_p (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (x : Ask G) : Paid rest owed (runAct a κ l x) 0 := by
  unfold runAct
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact syncV_p ..
    | with_reducible exact runO_p ..
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only

/-! ## Steps that the potential pays -/
theorem keyOne_p (a : Rho × Mat) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : Paid rest owed (keyOne a κ π k) 1 := by
  unfold keyOne
  split
  · exact Paid.pure ..
  · refine Paid.bind0 (markTarget_p ..) fun _ => Paid.bind0 (ensurePlacesV_p ..) fun _ => Paid.bind0 getL_p fun _ => ?_
    split
    · refine Paid.bindL (liftV_one _) fun _ => ?_
      split
      · exact Paid.bind0 (ownWrite_p ..) fun _ => Paid.modify (fun _ => by exact le_rfl) _
      · exact Paid.pure ..
    · exact Paid.pure ..
theorem nonceKey_p (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : Paid rest owed (nonceKey κ π k) 1 := by
  unfold nonceKey
  refine Paid.bindL (liftV_one _) fun _ => ?_
  split
  · exact Paid.forM fun _ => nonceOne_p ..
  · exact Paid.pure ..
theorem loop_keys {g : Fin G.K → SM G PUnit} (h : ∀ k, Paid rest owed (g k) 1) :
    Paid rest owed ((List.finRange G.K).forM g) G.K := (Paid.forN h).mono (by simp)
theorem ensureKeyed_p (a : Rho × Mat) : Paid rest owed (ensureKeyed a σ) 0 := by
  unfold ensureKeyed
  refine Paid.get_bind fun sm => ?_
  split
  · exact (Paid.pure ..).out sm
  · rename_i hk
    split
    · exact (Paid.pure ..).out sm
    · refine within_budget_mono ((loop_keys fun k => keyOne_p a σ _ k).out { sm with keyed := update sm.keyed σ true }) ?_
      have := sum_mark hk G.K
      simp only [owed]
      omega
theorem ensureTabled_p (a : Rho × Mat) : Paid rest owed (ensureTabled a σ) 0 := by
  unfold ensureTabled
  refine Paid.bind0 (ensureKeyed_p a) fun _ => Paid.get_bind fun sm => ?_
  split
  · exact (Paid.pure ..).out sm
  · rename_i hk
    split
    · exact (Paid.pure ..).out sm
    · rename_i π _
      have loops : Paid rest owed ((List.finRange G.K).forM (fun k => nonceKey σ π k) >>= fun _ =>
          (List.finRange G.V).forM fun v => if v.val < π.size then ensurePlacesV σ a π (.inr v) else pure ()) G.K :=
        Paid.bindL (loop_keys fun k => nonceKey_p σ π k) fun _ => Paid.forM fun v =>
          Paid.ite (ensurePlacesV_p σ a π (.inr v)) (Paid.pure ..)
      refine within_budget_mono (loops.out { sm with tabled := update sm.tabled σ true }) ?_
      have := sum_mark hk G.K
      simp only [owed]
      omega
theorem owed_dealt {sm : Sim G} {v : Fin G.V} (h : ¬ sm.dealtV σ v = true) :
    owed { sm with dealtV := update sm.dealtV σ (update (sm.dealtV σ) v true) } + 1 = owed sm := by
  have e := sum_mark h 1
  have : ∑ τ ∈ univ.erase σ, (∑ x, if update sm.dealtV σ (update (sm.dealtV σ) v true) τ x then 0 else 1) =
      ∑ τ ∈ univ.erase σ, ∑ x, (if sm.dealtV τ x then 0 else 1) :=
    Finset.sum_congr rfl fun τ hτ => by rw [update_of_ne (Finset.ne_of_mem_erase hτ)]
  simp only [owed]
  rw [← Finset.add_sum_erase _ _ (mem_univ σ), ← Finset.add_sum_erase _ (fun τ => ∑ x, if sm.dealtV τ x then 0 else 1) (mem_univ σ),
    this]
  simp only [update_self]
  omega
theorem ensureDealtV_p (v : Fin G.V) : Paid rest owed (ensureDealtV σ v) 0 := by
  unfold ensureDealtV
  refine Paid.get_bind fun sm => ?_
  split
  · exact (Paid.pure ..).out sm
  · rename_i hk
    split
    · exact (Paid.pure ..).out sm
    · have e := owed_dealt hk
      exact ⟨show 1 ≤ _ by omega, fun _ => ⟨show owed { sm with dealtV := _ } ≤ 0 + owed sm - 1 by omega, trivial⟩⟩
theorem ensureSessionV_p : Paid rest owed (ensureSessionV σ) 0 := by
  unfold ensureSessionV
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact ensureAllRowsV_p ..
    | with_reducible exact ensureDealtV_p ..
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem afterTable_p (κ : Fin G.U) (l : Party G) (ex : Bytes) : Paid rest owed (afterTable κ l ex) G.K := by
  unfold afterTable
  refine Paid.bind0 getL_p fun _ => ?_
  dsimp only
  split
  · exact Paid.bind0 (ask_p _) fun _ => loop_keys fun _ => Paid.bindL (liftV_one _) fun _ => Paid.pure ..
  · exact Paid.pure ..
theorem simNotarize_p (l : Party G) (v : Fin G.V) (M : Bytes) : Paid rest owed (simNotarize σ l v M) 0 := by
  unfold simNotarize
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact ensureSessionV_p
    | with_reducible exact syncV_p ..
    | exact liftV_p (.notarize ..)
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only
theorem digest_p (pk : PK) (m : Bytes) : Paid rest owed (digest (fun x => (ask (.h x) : SM G Out)) pk m) 0 :=
  Paid.digest (fun x => ask_p (.h x)) _ _
theorem challengeOf_p (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    Paid rest owed (challengeOf (fun x => (ask (.h x) : SM G Out)) mu w1) 0 := Paid.challengeOf (fun x => ask_p (.h x)) _ _
theorem simFinalize_p (a : Rho × Mat) (l : Party G) (v : Fin G.V) (M : Bytes) (φ : Row G) (listed : Finset (Party G))
    (chks : Party G → Fin 32 → Fin 256) : Paid rest owed (simFinalize a σ l v M φ listed chks) 0 := by
  unfold simFinalize
  repeat' first
    | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
    | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
    | with_reducible exact hidV_p _ | with_reducible exact ask_p _
    | with_reducible exact ensureSessionV_p
    | with_reducible exact syncV_p ..
    | with_reducible exact ensureTabled_p ..
    | exact liftV_p (.finalize ..)
    | with_reducible exact digest_p ..
    | with_reducible exact challengeOf_p ..
    | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
    | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
    | intro _ | split | dsimp only

/-- **A request to an honest process** adds at most `K` moves. -/
theorem simAct_p (a : Rho × Mat) (l : Party G) (x : Ask G) : Paid rest owed (simAct a σ l x) G.K := by
  cases x
  case notarize v M => exact (simNotarize_p l v M).zero _
  case finalize v M φ listed chks => exact (simFinalize_p a l v M φ listed chks).zero _
  case table entries =>
    unfold simAct
    refine Paid.bind0 ensureSessionV_p fun _ => Paid.bind0 (ensureTabled_p a) fun _ => Paid.bind0 getL_p fun _ =>
      Paid.bind0 (runAct_p ..) fun _ => Paid.ite (Paid.pure ..) (Paid.bindL (afterTable_p ..) fun _ => Paid.pure ..)
  all_goals
    refine Paid.zero ?_ _
    unfold simAct; dsimp only
    repeat' first
      | with_reducible exact Paid.pure .. | with_reducible exact Paid.get _ | with_reducible exact getL_p
      | with_reducible exact modifyL_p _ | with_reducible exact draw_p _ | with_reducible exact ownWrite_p ..
      | with_reducible exact hidV_p _ | with_reducible exact ask_p _
      | with_reducible exact ensureSessionV_p
      | with_reducible exact ensureKeyed_p ..
      | with_reducible exact ensureTabled_p ..
      | with_reducible exact drawSentV_p ..
      | with_reducible exact showSpareV_p ..
      | with_reducible exact ensureMasterV_p ..
      | with_reducible exact runAct_p ..
      | with_reducible apply Paid.bind0 | with_reducible apply Paid.map | with_reducible apply Paid.forM
      | with_reducible apply Paid.foldlM | with_reducible apply Paid.ite | with_reducible apply Paid.dite
      | intro _ | split | dsimp only
theorem simHost_p (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (sm : Sim G) :
    Within rest (Left owed) (simHost a sk x sm) (G.K * (!x.isHash).toNat + owed sm) := by
  have asks : ∀ (z : Point G) (n : ℕ), Within rest (Left owed)
      ((fun r : z.Ans × Sim G => (some r.1, r.2)) <$> (ask z).run sm) (n + owed sm) := fun z n =>
    within_map (((ask_p z).zero n).out sm)
  cases x with
  | call z =>
    simp only [simHost]
    split
    · exact within_pure ⟨Nat.le_add_left _ _, trivial⟩
    · split
      · exact asks _ _
      · exact within_pure ⟨Nat.le_add_left _ _, trivial⟩
    · exact asks _ _
  | submit κ i sub =>
    simp only [simHost]
    refine within_pure ⟨?_, trivial⟩
    split <;> exact Nat.le_add_left _ _
  | ask κ l x =>
    simp only [simHost, Move.isHash, Bool.not_false, Bool.toNat_true, Nat.mul_one]
    split
    · exact within_pure ⟨Nat.le_add_left _ _, trivial⟩
    · exact (simAct_p a l x).out sm
  | sign i m =>
    simp only [simHost]
    split
    · rw [← bind_pure_comp]
      exact within_keep ((hashes_none (fun _ => rfl) _).mono (Nat.zero_le _)) sm fun _ => le_rfl
    · exact within_pure ⟨Nat.le_add_left _ _, trivial⟩

theorem viewsMoves : ViewsMoves := fun G 𝒜 qm h2 a => by
  have e : owed (Sim.empty : Sim G) = G.U * (G.K * G.L + 2 * G.K) := by simp [owed, Sim.empty, Setting.V]; ring
  refine behind_le (o' := rest) (fun _ e => e) (fun _ _ e => e) (fun _ _ _ _ _ => le_rfl) ?_
  unfold playing
  refine Prog.Calls.bind_le (a := G.N * 0) (Prog.Calls.each fun _ => hashes_none (fun _ => rfl) _) (fun k => Prog.Calls.bind (b := 0)
    (calls_of_within (serve_paid (simHost_p a _) (h2 _) .empty)) fun _ => Prog.Calls.pure _ 0) ?_
  rw [e]; omega
end Freshet.Dealing
