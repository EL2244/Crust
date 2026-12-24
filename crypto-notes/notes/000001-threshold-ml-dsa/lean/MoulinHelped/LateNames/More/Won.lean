import MoulinHelped.LateNames.Main
import MoulinHelped.LateNames.More.Statement
import MoulinHelped.Witness.Runs.MoreAll
import Common.Threshold.Proof.Serve
/-! # The game with late names can be won -/
open Common.Hop Moulin.Base
noncomputable section
namespace MoulinHelped.Witness.Late
open Classical Finset Function MoulinHelped Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}
abbrev μP : Mode G (StateT (State G) X) := modeProbed realHooks fun _ _ _ => pure 0
theorem walk_leaves {Z β : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V β} {a} {P : β → Prop} (h : Walk g p a) (l : Leaves P p) : P a := by
  induction h with
  | ret => exact l
  | draw b _ _ ih => exact ih (l b)
  | ask _ ih => exact ih (l _)
theorem lv_all {Z β : Type} {V : Z → Type} {P : β → Prop} (p : Prog Z V β) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem lv_bind {Z β γ : Type} {V : Z → Type} {P : γ → Prop} (p : Prog Z V β) (k : β → Prog Z V γ) (h : Leaves (fun a => Leaves P (k a)) p) : Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem early_eq (x : Move G) (z : GameState G) (e : x.Early z.1) (h : ∀ c r, x ≠ .online (.peek c r)) : hostLate μP x z = host μR x z :=
  (LateNames.same_when_early G X μP x z e).trans (by rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd rfl (h _ _))
theorem one (g : Oracles) (x : Move G) (z : GameState G) (r : x.Reply) (z' : GameState G) (h : Walk g (host μR x z) (r, z')) :
    z' = z ∨ ∃ (x' : Move G) (r' : x'.Reply), Walk g (hostLate μP x' z) (r', z') := by
  by_cases pk : ∃ c q, x = .online (.peek c q)
  · obtain ⟨c, q, rfl⟩ := pk
    refine .inl (walk_leaves (P := fun y => y.2 = z) h ?_)
    show Leaves _ ((State.answer realHooks (.peek c q) z.2 >>= fun x => pure ((x.1, z.1), x.2)) >>= fun r => pure (r.1.1, r.1.2, r.2))
    refine lv_bind _ _ (lv_bind _ _ ?_)
    unfold State.answer
    dsimp only
    split
    · exact lv_bind _ _ (lv_all _ fun _ => rfl)
    · exact rfl
  have np : ∀ c q, x ≠ .online (.peek c q) := fun c q e => pk ⟨c, q, e⟩
  by_cases ea : x.Early z.1
  · exact .inr ⟨x, r, early_eq x z ea np ▸ h⟩
  cases x with
  | reply c q p =>
    simp only [Move.Early, not_forall] at ea
    obtain ⟨a, e, n, -⟩ := ea
    have e : z.1.runs[c]? = some a := e
    refine .inr ⟨.reply c q { p with named := fun _ => none }, r, ?_⟩
    rw [early_eq _ z (fun b _ _ _ => by funext j; simp [renamed]) (fun _ _ e => by cases e)]
    have : answer Task.plan (μR (G := G)) (.reply c q { p with named := fun _ => none }) z.1 = answer Task.plan μR (.reply c q p) z.1 := by
      unfold answer; simp only [e, n, one_ne_zero, if_false]; rfl
    unfold host at h ⊢; rw [this]; exact h
  | _ => exact absurd trivial ea
theorem carried (g : Oracles) {z : Play G} {xs : List (Move G)} {z' : Play G} (h : Path Task.plan g z xs z') (hz : z.2.2 = false) :
    ∃ ys, Walk g ((moves ys).serve (hostLate (μP (G := G))) (z.1, z.2.1)) ((), (z'.1, z'.2.1)) := by
  induction h with
  | nil z => exact ⟨[], .ret _⟩
  | cons x z r y xs z' hy _ ih =>
    obtain ⟨hy2, hw⟩ := step_walk g hy hz
    obtain ⟨ys, hw'⟩ := ih hy2
    rcases one g x _ r _ hw with e | ⟨x', r', k⟩
    · exact ⟨ys, e ▸ hw'⟩
    · exact ⟨x' :: ys, Four.Wit.Walk.Under.bind (O := g) (h := hostLate (μP (G := G))) (f := fun _ => moves ys) (Four.Wit.Walk.Under.call k) hw'⟩
theorem late_pos {α : Type} (last : α → State G → X Bool) (A : Adversary G α) (g : Oracles)
    (hg : ∀ z, g z ∈ (Ora.law z).support) {a : α} {z' : GameState G}
    (hA : Walk g ((A ()).serve (hostLate (μP (G := G))) GameState.init) (a, z')) (hl : Walk g (last a z'.2) true) :
    0 < (gameLate last).chance A := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Walk.lazy hg ?_ _ nofun)) (PMF.apply_ne_top _ _)
  simp only [Game.play, gameLate, Game.on, raise_lower, play]
  exact (Walk.pure _).bind (hA.bind hl)
open More in
theorem won : LateNames.Won := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := key_table quad_ok mkq quad_make_ok rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hz⟩, hk⟩ := key_reached quad_ok mkq rfl quad_make_ok (card_pos.1 (by rw [quad_hon_card]; norm_num))
    (by rw [quad_hon_card]; decide) (by decide) hδ hT
  obtain ⟨j, hj⟩ := hk.holds.1
  obtain ⟨-, -, -, c, -, -, hc⟩ := hk.holds.2.2
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (hc j hj)
  obtain ⟨ys, hw⟩ := carried _ hz rfl
  refine ⟨quad, fun _ => (fun _ => Win.key no 0) <$> moves ys, quad_ok, rfl, late_pos _ _ _ Moulin.Proof.Chain.table_mem (Four.Wit.Walk.Under.map (fun _ => Win.key no 0) hw) ?_⟩
  have k : Walk Moulin.Proof.Chain.table (adversaryWins false (.key no 0) s) true :=
    walk_of_mem_fixed _ _ (by rw [show fixed _ _ = _ from (wins_at _ hno hk.holds.2.2 false).1]; simp)
  have k' := k.map (· && decide (KeyOnly.Counts true (.key no 0)))
  have e : (true && decide (KeyOnly.Counts true (.key no 0))) = true := by simp [KeyOnly.Counts]
  rw [e] at k'
  exact k'
end MoulinHelped.Witness.Late
