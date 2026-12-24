import AllLive.Witness.Played
/-! # Each step of the game answers

The coordinator of `Played` reads a refused request as zero, and on its path all values are zero, so `Played` also holds in a game that refuses
Flag or Respond. The coordinator here gives up at a refusal. -/
noncomputable section
namespace AllLive.Witness
open Classical Common Common.Hop Function
open Rime.Live (fine)
open Rime.Live.Sign (ev_mem mem_unif ev_map)
open Finset hiding image
open Shared.Games.Roster.Core.Wit
attribute [local irreducible] Rime.gaussianSample pack unpack Row.Passes Rime.cells Row.choose Row.accept w1Encode
  Common.sampleInBall fine load commit reveal flag respond deal

/-- An honest coordinator that outputs no signature unless each party loads, commits, reveals, accepts attempt `k` and responds to it. -/
def strict (r : Row) (k : Fin r.K) : Adversary (plain r) := fun _ => do
  (← send (.deal fun _ => (0 : Dig))).elim (pure nothing) fun d => do
    let l ← each r.N fun i => send (.load i (d.2 i))
    let c ← each r.N fun i => send (.commit i)
    let sum := ∑ i, ((c i).getD 0).2
    let sd ← each r.N fun i => send (.reveal i [] [] (fun j => ((c j).getD 0).1) sum)
    let b ← each r.N fun i => send (.flag i fun j => (sd j).getD 0)
    let z ← each r.N fun i => (·.bind (· k)) <$> send (.respond i {k})
    let A ← read' (.expandA d.1.rho); let gid ← read' (.group d.1); let t := scaleUp d.1.t1 + modq d.1.t0
    let pads ← each r.N fun j => read' (.commitPad gid j ((sd j).getD 0) k)
    let mu ← digest hash ⟨d.1.rho, A, d.1.t1⟩ (format [] [])
    let X := Rime.cells A r.hid (r.opened (sum k - ∑ j, pads j))
    let ch ← each 8 fun j => challengeOf hash mu (X.w1 j)
    pure (if ∀ i, l i ∧ (c i).isSome ∧ (sd i).isSome ∧ (b i).any (· k) ∧ (z i).isSome then ((r.choose t X fun j => (ch j).2).bind fun j =>
      Rime.combine A t (X.w1 j) (ch j).1 (ch j).2 (Rime.shiftOf X.shift + ∑ i, (z i).getD 0)).elim nothing fun s => ([], [], s) else nothing)
/-- A whole session, with no step refused, gives a signature that the verifier accepts. The chance is positive and no more. -/
def Answered : Prop := 0 < (signed (plain stock3of5)).chance (strict stock3of5 ⟨0, by decide⟩)

theorem run_strict : Runs zeros host (strict row ⟨0, by decide⟩ (shown (G := G₀) seedOf)) (at' .start)
    (([], [], sig₀), at' (state (stages 5 (.flagged flagged₀) .spent) 5)) := by
  have deal : Runs zeros host (send (.deal fun _ => (0 : Dig))) (at' .start) (some (dealt₀.record, dealt₀.parcels), at' (loaded 0)) := by
    refine runs_send ?_
    simp only [answer, State.start, Bool.false_eq_true, if_false]
    erw [ev_map, ev_deal _ (seedOf_injective (by decide))]; rfl
  refine deal.bind (.bind (.each (a := fun _ => true) (fun k => at' (loaded k)) run_load) ?_)
  refine .bind (.each (a := fun _ => some (0, 0)) (fun k => at' (state ((stages 0 (.committed committed₀) .spent).take k) 0)) run_commit) ?_
  simp only [Option.getD_some, sum_const_zero]
  refine .bind (.each (a := fun _ => some 0) (fun k => at' (state (stages k (.committed committed₀) (.revealed committed₀ session₀)) k)) run_reveal) ?_
  refine .bind (.each (a := fun _ => some fun _ => true) (fun k => at' (state (stages k (.revealed committed₀ session₀) (.flagged flagged₀)) 5)) run_flag) ?_
  refine .bind (.each (a := fun _ => some 0) (fun k => at' (state (stages k (.flagged flagged₀) .spent) 5))
    fun i => .map _ (run_respond i _)) ?_
  refine .bind (runs_matrix ..) (.bind (runs_group ..) (.bind (.each (a := fun _ => 0) (fun _ => _) fun _ => runs_pad ..) ?_))
  refine .bind (.bind (runs_hash ..) (.bind (runs_hash ..) .pure)) (.bind (.each (a := fun _ => (take 48 fine, sampleInBall fine)) (fun _ => _)
    fun _ => .bind (runs_hash ..) (.bind (runs_hash ..) .pure)) ?_)
  have t : scaleUp dealt₀.record.t1 + modq dealt₀.record.t0 = 0 := by funext p; simp [dealt₀, head₀, scaleUp, modq]
  exact .pure' ((if_pos fun _ => by simp).trans (ends t (by simp) sum_const_zero))
theorem answered : Answered := by
  rw [Answered, signed_eq]
  refine chance_pos zeros_mem
    ⟨(shown (G := G₀) seedOf, at' .start), _, ⟨_, mem_unif _, _, mem_unif _, rfl⟩, path_iff.2 (run_strict ▸ ev_mem zeros _), ?_⟩
  refine path_true (.bind (.call (.bind (can_accepts 0 ?_ (shift_small _) ?_ ?_ fun p hp => .pure (decide_eq_true ⟨hp, fun u => ?_⟩)))))
  · have a (c) : (Mat.app 0 sig₀.z - scale c fun i => (((0 : Vec 6 (Fin 1024)) i).val * 2 ^ 13 : Fq)) = 0 := by
      funext i; simp [Mat.app, scale, ringMul]
    funext i; exact (congrArg (fun v : Vec 6 Fq => useHint false (v i)) (a _)).trans hint_zero
  · exact congrArg (take 48) (zeros_hash _).symm
  · simp [weight, sig₀]
  · obtain ⟨i, -, hi⟩ := u 0
    exact hi (by fin_cases i <;> decide)
end AllLive.Witness
