import Nilas.Proof.SharedTop
import Nilas.Proof.SharedLevel
import Nilas.Proof.Steps.Rows
import Nilas.Proof.URows
/-! # Machines corrupt from the start, and the figures at the rows -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ}
variable (M : Threshold.Model (scheme P I n)) (C : Finset (Fin n))

theorem bind_congr_leaves {Q α β : Type} {R : Q → Type} {E : α → Prop} {p : Prog Q R α} (l : Leaves E p)
    {f f' : α → Prog Q R β} (h : ∀ a, E a → f a = f' a) : p.bind f = p.bind f' := by
  induction p with
  | ret a => exact h a l
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (l b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (l r))
theorem answer_taken (x) (g : Threshold.Config (scheme P I n)) (h : ∀ i ∈ C, g.log.Corrupt i) :
    Leaves (fun y => ∀ i ∈ C, y.2.log.Corrupt i) (M.answer x g) := by
  cases x with
  | oracle x => exact leaves_mapped _ fun _ => h
  | step i run x =>
    unfold Threshold.Model.answer
    dsimp only
    split_ifs
    · exact leaves_after _ fun c => leaves_after _ fun y j hj => List.mem_cons_of_mem _ (h j hj)
    · exact h
  | corrupt i =>
    simp only [Threshold.Model.answer]
    split_ifs
    · exact fun j hj => List.mem_cons_of_mem _ (h j hj)
    · exact h
  | ideal c x => exact x.elim
theorem answer_early (x) (g : Threshold.Config (scheme P I n)) (h : ∀ i ∈ C, g.log.Corrupt i) :
    (early M C).answer x g = M.answer x g := by
  cases x with
  | corrupt i =>
    have e : ((early M C).corruptible g.log i ∧ ¬ g.log.Corrupt i) = (M.corruptible g.log i ∧ ¬ g.log.Corrupt i) :=
      propext ⟨fun c => ⟨c.1.resolve_left fun m => c.2 (h i m), c.2⟩, fun c => ⟨.inr c.1, c.2⟩⟩
    simp only [Threshold.Model.answer, e]
  | _ => rfl
theorem serve_early {α : Type} (p : Prog (Threshold.Move (scheme P I n)) Threshold.Move.Reply α)
    (g : Threshold.Config (scheme P I n)) (h : ∀ i ∈ C, g.log.Corrupt i) :
    p.serve (early M C).answer g = p.serve M.answer g := by
  induction p generalizing g with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b g h)
  | ask x k ih =>
    show ((early M C).answer x g).bind _ = (M.answer x g).bind _
    rw [answer_early M C x g h]
    exact bind_congr_leaves (answer_taken M C x g h) fun y hy => ih y.1 y.2 hy
theorem serve_taking (l : List (Fin n)) (nd : l.Nodup) (sub : ∀ i ∈ l, i ∈ C) (pub st z) :
    (taking l).serve (early M C).answer ⟨⟨pub, []⟩, st, z⟩ =
      pure (fun i => if i ∈ l then some (st i) else none, ⟨⟨pub, l.map .corrupt⟩, st, z⟩) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, nd⟩ := List.nodup_cons.1 nd
    rw [taking, serve_seq, ih nd fun j hj => sub j (by simp [hj]), pure_bind, serve_map]
    erw [serve_call]
    simp only [Threshold.Model.answer]
    rw [if_pos ⟨.inl (sub i (by simp)), by simpa [Threshold.Log.Corrupt] using hi⟩]
    refine congrArg (fun f => (pure (f, _) : Code I.PK P.b _)) (funext fun j => ?_)
    by_cases c : j = i
    · subst c; simp
    · simp [update_of_ne c, c]
theorem play_early {α : Type} (A : Forger P I n α) : (early M C).play ∅ (seizing C A) = M.play C A := by
  unfold Threshold.Model.play
  refine congrArg _ (funext fun ⟨pub, st, z⟩ => ?_)
  simp only [seizing, Finset.toList_empty, List.map_nil, serve_seq,
    serve_taking M C C.toList C.nodup_toList fun _ h => Finset.mem_toList.1 h, pure_bind, Finset.mem_toList]
  refine (serve_early M C _ _ fun i hi => List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩).trans ?_
  congr
theorem calls_taking {o : Threshold.Move (scheme P I n) → Bool} {k : ℕ} (h : ∀ i, (o (.corrupt i)).toNat ≤ k) (l : List (Fin n)) :
    (taking l).Calls o (l.length * k) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    exact Prog.Calls.bind_le ih (fun _ => ((Prog.Calls.call _).mono (h i)).map) (by simp [Nat.succ_mul])
theorem starts : Starts := by
  intro P I _ n M C A
  refine ⟨?_, fun qS U w h i => ⟨?_, ?_, leaves_after _ fun _ => (h _).2.2⟩, fun q h i => ?_⟩
  · unfold adv Threshold.Model.adv Threshold.Model.game
    rw [play_early]; rfl
  · exact Prog.Calls.bind_le (calls_taking (k := 1) (fun _ => le_rfl) _) (fun _ => (h _).1) (by simp; omega)
  · exact Prog.Calls.bind_le (calls_taking (k := 0) (fun _ => le_rfl) _) (fun _ => (h _).2.1) (by simp)
  · exact Prog.Calls.bind_le (calls_taking (k := 0) (fun _ => le_rfl) _) (fun _ => h _) (by simp)
theorem atRows_of (hS : Simulates) : AtRows := by
  intro w hw T L n q qS U m M C A hA hq hN hU 𝒜
  obtain ⟨e, mv, cq⟩ := starts _ _ n M C A
  obtain ⟨cnt, le⟩ := carriesCounted_of hS _ _ n q (qS + C.card) U m (2 * L + 4) (early M C) (seizing C A)
    (Rows.stock_bounded L) (mv qS U m hA) (cq q hq)
  have small : ((calls (rowParams w T) n (q + (T + 2) * (qS + C.card)) (qS + C.card) m (2 * L + 4) : ℕ) : ℝ) ^ 2 / 2 ^ 513 ≤
      1 / 2 ^ 257 := by
    have h : ((calls (rowParams w T) n (q + (T + 2) * (qS + C.card)) (qS + C.card) m (2 * L + 4) : ℕ) : ℝ) ≤ 2 ^ 128 := by
      exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (513 : ℕ) = 128 * 2 + 257 from rfl, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) (by positivity)
  rw [e]
  refine ⟨le.trans (add_le_add (Steps.atRows Steps.bound_all w hw T L n _ _ U m _ cnt hN hU) small), fun nd =>
    le.trans (add_le_add ?_ small)⟩
  have := Nilas.U.atRows_of Nilas.U.bound_all w hw T L n 1 _ _ U m 𝒜 cnt (fun i =>
    Hop.leaves_bind (leaves_served (leaves_after _ fun _ => nd _) _ _) fun _ h _ k => List.nodup_iff_count_le_one.1 h k) hN hU
  simpa only [Nat.cast_one, one_mul] using this
theorem levelsAtRows_of (hS : Simulates) : LevelsAtRows := fun w hw T L n q qS U M C A h hA hq hN hU l =>
  ((levelFour _ _ n M C A).2 h l).trans (atRows_of hS w hw T L n q qS U 1 M C (single A) hA hq hN hU).1
end Nilas.Shared
