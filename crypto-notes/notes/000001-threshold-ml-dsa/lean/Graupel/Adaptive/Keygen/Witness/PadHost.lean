import Graupel.Adaptive.Keygen.Witness.PadSums
import Graupel.Adaptive.Keygen.Witness.Claims
/-! # The layer of pads over the game, for a fixed table of pads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Padding
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure sure_all)
open Graupel.Keygen.Whole (Names View Reply Message Padded honest)
open Graupel.Keygen.Whole.Relay (sure_each sure_pos sure_neg mem_honest Moves)
open Graupel.Release (Entry)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {d : Keygen.Whole.Drawn} {u : Party → Keygen.Whole.Held} {g : (z : Ask) → z.Ans}
  {α : Type} {U : Pads.Edge → Padded}

theorem sure_forall {Z ι : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {S : ι → Prop} {P : ι → α → Prop}
    (h : ∀ i, S i → Sure g p (P i)) : Sure g p fun a => ∀ i, S i → P i a := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b fun i s => h i s b m
  | ask z k ih => exact ih _ h
variable (T N D F d u) in
abbrev game := answers T N D F (own T N) (model F T N) d u
theorem sure_kept {P} (q : Pads.Under T N D F α) (t : Pads.Edge → Option Padded) (s)
    (h : ∀ U, (∀ z y, t z = some y → U z = y) → Sure g ((q.via (table T N D F U)).serve (game T N D F d u) s) P) :
    Sure g ((q.serve (keeps fun _ => unif Padded) t).serve (game T N D F d u) s) fun r => P (r.1.1, r.2) := by
  induction q generalizing t s with
  | ret a => exact h (fun z => (t z).getD 0) fun z y e => by rw [e]; rfl
  | draw p k ih => exact fun b m => ih b t s fun U e => h U e b m
  | ask x k ih =>
    rcases x with x | z
    · exact sure_bind.2 ((sure_forall fun U e => sure_bind.1 (h U e)).mono fun r a => ih r.1 t r.2 a)
    · show Sure g (Prog.serve _ (keeps _ (.inr z) t >>= _) s) _
      simp only [keeps]
      rcases e : t z with _ | y
      · intro y _
        show Sure g (Prog.serve _ (Prog.serve _ (k y) _) s) _
        refine ih y _ s fun U a => (a z y (by simp)) ▸ h U fun z' y' e' => a z' y' ?_
        have n : z' ≠ z := fun c => by rw [c, e] at e'; cases e'
        simp [n, e']
      · exact ih y t s fun U a => (a z y e) ▸ h U a
variable (T N D F d u U) in
/-- The layer and the game as one host. -/
def served (x : Pads.Call T N F) (s : Pads.Cover × Bool × Stand T N D F) : Code (x.Ans T N D F × Pads.Cover × Bool × Stand T N D F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((Pads.answer T N D F Pads.Cover.fell x s.1).via (table T N D F U)).serve (game T N D F d u) s.2
theorem sure_padded {p : Actor T N D F α} {s} {P : α × Bool × Stand T N D F → Prop}
    (h : ∀ U, Sure g (p.serve (served T N D F d u U) (.start 0, s)) fun r => P (r.1, r.2.2)) :
    Sure g ((padded T N D F p).serve (game T N D F d u) s) P := by
  have nest (U) (p : Actor T N D F α) (k s) (h : Sure g (p.serve (served T N D F d u U) (k, s)) fun r => P (r.1, r.2.2)) :
      Sure g (((p.serve (Pads.answer T N D F Pads.Cover.fell) k).via (table T N D F U)).serve (game T N D F d u) s) fun r => P (r.1.1, r.2) := by
    induction p generalizing k s with
    | ret a => exact h
    | draw q f ih => exact fun b m => ih b k s (h b m)
    | ask x f ih =>
      show Sure g (Prog.serve _ (Prog.via _ (Pads.answer T N D F Pads.Cover.fell x k >>= _)) s) _
      rw [via_bind]
      exact sure_serve_bind.2 ((sure_map.1 (sure_bind.1 h)).mono fun r a => ih _ _ _ a)
  unfold padded aside
  rw [serve_map]
  refine sure_map.2 (sure_kept (P := P) _ _ _ fun U _ => ?_)
  rw [via_map, serve_map]
  exact sure_map.2 (nest U p _ _ (h U))

/-! ## Single calls -/
variable {k : Pads.Cover} {s : Bool × Stand T N D F}
def isReply : Call T N F ⊕ Names → Bool | .inl (.reply ..) | .inl (.move (.step ..)) => true | _ => false
theorem fall_exact (i : Party) : Sure g (game T N D F d u (.inl (.fall i)) s) fun r =>
    fallen T N F r.2.2.2.2.1 = if r.1.isSome then insert i (fallen T N F s.2.2.2.1) else fallen T N F s.2.2.2.1 := by
  obtain ⟨b, ω, s, w, l⟩ := s
  refine sure_map.2 ?_
  by_cases n : N ≤ i.val
  · exact sure_pos n rfl
  refine sure_neg n (sure_map.2 (Small.sure_query (sure_pure.2 ?_)))
  by_cases k : (model F T N).corruptible w.log i ∧ ¬ w.log.Corrupt i
  · rw [if_pos k]; exact Small.fallen_add
  · rw [if_neg k]; rfl
theorem sure_and {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P Q : α → Prop} (a : Sure g p P) (b : Sure g p Q) :
    Sure g p fun x => P x ∧ Q x :=
  (sure_forall (S := fun _ : Bool => True) (P := fun c x => if c then P x else Q x) fun | true, _ => a | false, _ => b).mono
    fun _ h => ⟨h true trivial, h false trivial⟩
/-- A program with falls, an end of the engine and calls of oracles moves the set of fallen parties alone. -/
theorem sure_up {p : Player T N D F α} {P} (none : Law.Calls isReply p 0)
    (sync : k.fallen = fallen T N F s.2.2.2.1) (h : Sure g (p.serve (game T N D F d u) s) P) :
    Sure g ((up T N D F p).serve (served T N D F d u U) (k, s)) fun r =>
      P (r.1, r.2.2) ∧ r.2.1 = { k with fallen := fallen T N F r.2.2.2.2.2.1 } := by
  induction p generalizing k s with
  | ret a => exact ⟨h, by rw [← sync]⟩
  | draw q f ih => exact fun b m => ih b (none b m) sync (h b m)
  | ask x f ih =>
    have h := sure_bind.1 h
    have next (r s) := ih r (k := k) (s := s) (Law.calls_mono (none.2 r) (by omega))
    rcases x with (x | z | _ | i) | σ
    · refine sure_bind.2 (sure_map.2 (sure_bind.2 ((sure_and h (Q := fun r => fallen T N F r.2.2.2.2.1 = fallen T N F s.2.2.2.1) ?_).mono
        fun r a => next _ _ (sync.trans a.2.symm) a.1)))
      obtain ⟨b, ω, s, w, l⟩ := s
      refine sure_map.2 ?_
      rcases x with z | _ | i | ⟨_, x⟩
      · exact sure_pos trivial rfl
      · exact absurd none.1 (by simp [isReply])
      · exact sure_neg id rfl
      · exact x.elim
    · exact next _ _ sync h
    · exact absurd none.1 (by simp [isReply])
    · refine sure_bind.2 (sure_map.2 (sure_bind.2 ((sure_and h (fall_exact i)).mono fun r a => ?_)))
      refine (ih r.1 (k := if r.1.isSome then k.fell i else k) (Law.calls_mono (none.2 _) (by omega)) ?_ a.1).mono fun z b => ⟨b.1, b.2.trans ?_⟩
      · rw [a.2]; split_ifs; exacts [congrArg (insert i) sync, sync]
      · split_ifs <;> rfl
    · exact next _ _ sync h
theorem sure_look {z P} (h : P (if z.1.1 ∈ k.fallen ∨ z.1.2 ∈ k.fallen then some (U z + if z.2.1 = 23 then k.moved z.1 else 0) else none, k, s)) :
    Sure g ((look T N D F z).serve (served T N D F d u U) (k, s)) P := by
  refine sure_bind.2 (sure_map.2 ?_)
  simp only [Pads.answer]
  by_cases c : z.1.1 ∈ k.fallen ∨ z.1.2 ∈ k.fallen
  · rw [if_pos c] at h ⊢; exact h
  · rw [if_neg c] at h ⊢; exact h
theorem sure_shown {j : Party} (m : j ∈ k.fallen) (zero : k.moved = 0) (ι v) :
    Sure g ((shown T N D F j ι v).serve (served T N D F d u U) (k, s)) (· = (side N (-1) (fun p => U (p, ι, v)) j, k, s)) := by
  unfold shown
  rw [serve_map]
  refine sure_map.2 ((sure_each (I := fun _ x => x = (k, s)) (P := fun i y _ => y = if i.val < N ∧ i ≠ j then
    (if j < i then 1 else -1 : ℤ) • U ((min j i, max j i), ι, v) else 0) ?_ rfl).mono ?_)
  · rintro i _ rfl
    split_ifs with a b
    · rw [serve_map]; refine sure_map.2 (sure_look ?_)
      rw [if_pos (.inl (by rwa [min_eq_left b.le])), zero]; simp
    · rw [serve_map]; refine sure_map.2 (sure_look ?_)
      rw [if_pos (.inr (by rwa [max_eq_left (not_lt.1 b)])), zero]; simp
    · exact ⟨rfl, rfl, fun _ _ _ => id⟩
  · rintro ⟨y, _⟩ ⟨rfl, e⟩
    simp only [side, sum_filter, show y = _ from funext e]
theorem sure_views' {p : Keygen.Whole.Code α} {P : α → Prop} (h : Sure (still g) p P) :
    Sure g (((p.via fun | .inl z => Pads.game T N D F (.move (.oracle (.inl z))) | .inr z => Pads.game T N D F (.stream z)).via
      (table T N D F U)).serve (game T N D F d u) s) fun y => P y.1 ∧ y.2 = s := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih =>
    rcases z with z | z
    exacts [sure_bind.2 (sure_map.2 (sure_pos trivial (ih _ h))), ih _ h]
/-- A reply, where v' is the view that it gives if the party is honest. -/
theorem sure_reply {i x O a} {P} (Q : View → Prop) (moves : ∀ p, (k.view i).take (k.round i) x = some p → Sure (still g) p Q)
    (skip : (k.view i).take (k.round i) x = none → P (none, k, s))
    (h : ∀ v', Q v' → let ι := k.round i + 1; let y := side N (-1) (fun p => U (p, ι, v') + if ι = 23 then k.moved p else 0) i
      Sure g (game T N D F d u (.inl (.reply i x O y.2.2.2)) s) fun r => P (r.1.map (Pads.covered k i ι y), r.1.elim k fun _ => { k with
        round := update k.round i ι, view := update k.view i v', check := if ι = 30 then update k.check i y.2.2.2 else k.check }, r.2)) :
    Sure g ((up T N D F (ask T N D F (.reply i x O a))).serve (served T N D F d u U) (k, s)) P := by
  refine sure_bind.2 (sure_map.2 ?_)
  simp only [Pads.answer]
  rcases e : (k.view i).take (k.round i) x with _ | p
  · exact skip e
  simp only [Option.elim_some, via_bind, total_via, pure_bind]
  refine sure_serve_bind.2 ((sure_views' (moves p e)).mono ?_)
  rintro ⟨v', _⟩ ⟨q, rfl⟩
  refine sure_bind.2 ((h v' q).mono ?_)
  rintro ⟨_ | m, _⟩ b <;> exact b
theorem hidden : Hidden := fun T N D E F _ _ _ _ i j ι v two lt => Small.trial_one fun g d u ω x K => sure_padded fun U => by
  refine sure_serve_bind.2 (sure_look ?_)
  rw [if_neg (by simp [Pads.Cover.start])]
  have zero := Small.none_fallen (T := T) (N := N) (F := F) (ω := ω) (x := x) (K := K)
  refine sure_serve_bind.2 ((sure_up (p := ask T N D F (.fall i)) (P := fun r => i ∈ fallen T N F r.2.2.2.2.1) ⟨le_rfl, fun _ => trivial⟩
    zero.symm (sure_ask (Small.sure_falls zero lt (notMem_empty _) two (Small.fallen_add ▸ mem_insert_self ..)))).mono ?_)
  rintro ⟨_, k, s⟩ ⟨m, e⟩
  dsimp only at m e
  subst e
  refine sure_serve_bind.2 (sure_look ?_)
  rw [if_pos (.inl m)]
  exact ⟨rfl, rfl⟩
end Graupel.Adaptive.Keygen.Control.Padding
