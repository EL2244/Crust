import GyreHelped.Engine.Proof.Carry.Step.RoundShare
/-! # Round 1 in the planted run

The signer sends its share of the packed digits plus its pad. In the middle game the bare layer sends its share plus the same pad,
and the simulator adds the offset of the share, which gives the same value. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ}
  {π : State p L} {ω₁ : Table p L} {x : Draws p L n} {s : State p L} {w : MidState p L}

/-- A move that answers nothing and changes nothing, on both sides. -/
theorem twin_nothing {α : Type} (hb : Beside expandA sl gp x s w) (P : State p L → Prop) :
    TwinD (fun (y : Option α × State p L) (y' : Option α × MidState p L) => P y.2 → y.1 = y'.1 ∧ Beside expandA sl gp x y.2 y'.2)
      (pure (none, s) : Act p L Empty (fun _ => Unit) _)
      (pure (none, ({ w.1 with gcache := fun _ => none } : SimState p L), w.2)) := by
  refine twin_pure fun _ => ⟨rfl, ?_⟩
  have := keep_still hb rfl rfl rfl (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ h => h
  rwa [← hb.sim] at this ⊢

/-- **Round 1 in the planted run.** -/
theorem round1_planted (hL : Linked H expandA sl gp n π ω₁ x) {a : Name p} {j : Fin p.N} (msg : Bytes)
    (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π) (hb : Beside expandA sl gp x s w)
    (hpl : s.born[gp]? = some a.1.rid.run) :
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y.1 = y'.1 ∧ Beside expandA sl gp x y.2 y'.2)
      (hostReal H expandA sl (shiftOf expandA sl gp π ω₁ x) ω₁ (.round1 a j msg) s)
      (midHost H expandA sl gp x (.round1 a j msg) w) := by
  have none := twin_nothing (α := Fin 308 → Fq) hb fun s' => Later H expandA sl ω₁ s' π
  obtain rfl := hb.sim
  rw [hostReal_eq, midHost, midAnswer]
  simp only [answerWith, simAnswer, if_pos hpl]
  rcases ht : w.1.s.took a j with _ | named
  · exact none
  rcases hd : a.pub with _ | ⟨_ | _, d⟩
  · exact none
  swap
  · exact none
  dsimp only
  by_cases hc : j ∉ p.Cs ∧ w.1.s.msg1 a j = Option.none
  swap
  · rw [if_neg hc, if_neg hc]; exact none
  rw [if_pos hc, if_pos hc]
  obtain ⟨-, share, v3, hrec, hv, hsh⟩ := planted_lane hL hr hl hb hpl ht hd
  have hj : j ∈ a.1.req.signers := ((Reached.core hr).takes _ _ _ (took_mem ht)).2.1
  simp only [via_bind, via_pure, serve_seq, serve_pure, serve_shareOf, bind_map_left, map_bind,
    bare_round1 H expandA _ _ _ _ _ msg hrec ⟨hj, hc⟩, bind_assoc, pure_bind, map_pure]
  refine twin_bind (twin_shareOf _ a j named) fun u own e => twin_bind (TwinD.refl' _) fun pads _ e' => twin_pure fun _ => ?_
  subst e e'
  refine ⟨?_, ?_⟩
  · rw [hsh]
    simp only [Option.map_some, onSigners, Prod.snd_add, Prod.fst_add]
    congr 1
    abel
  · refine keep_round hb ?_ ?_ ?_ hrec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals rfl
    · exact (update_self a _ w.1.s.msg1).symm
    · exact hv
    · exact fun b hb => ⟨update_of_ne hb _ _, rfl⟩
    · exact fun _ _ h => h
end GyreHelped.Engine.Rounds
