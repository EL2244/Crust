import Ogive.Witness.PairsRun
/-! # The link string in each block of two pairs -/
noncomputable section
namespace Ogive.Witness
open Classical Function Common Common.Hop Pairs
open Rime.Live.Sign (ev ev_map ev_ite ev_bind)
variable {slots : Bool} {Γ : Setting}

theorem commit_link (g : (z : Ora (.pairs slots) Γ) → z.Ans) (pid : Hash) (A : Mat) (i : Γ.Party) (k : Pairs.Keeper slots Γ) (a K) (P : Pairs.Pool slots Γ) (r)
    (h : k.pools pid = some P) (e : (Hop.eval g (Pairs.commit pid A i k a K)).1 = some r) :
    r.2.2 = Hop.eval g (link pid P.S (mateOf P.p)) + Hop.eval g (F (f := .pairs slots) (.link i (P.S (mateOf P.p)) pid)) ∧
    ((Hop.eval g (Pairs.commit pid A i k a K)).2.pools pid).map (·.more.string) = some P.more.string := by
  have key : ∀ y, (Hop.eval g (Ogive.commit A i k pid a K)).1 = some y →
      (Hop.eval g (Ogive.commit A i k pid a K)).2.pools pid = some { P with next := a + K } := by
    intro y
    unfold Ogive.commit
    rw [h]
    by_cases c : 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J
    · simp only [Option.filter, c, and_self, decide_true, if_true, Option.elim, Hop.eval_bind]
      split
      · simp only [Hop.eval_bind, Hop.eval_pure]
        split
        · intro _; simp [Keeper.setBlock, Keeper.setPool]
        · intro n; cases n
      · intro n; cases n
    · simp [Option.filter, c]
  unfold Pairs.commit at e ⊢
  simp only [Hop.eval_bind] at e ⊢
  rcases hr : Hop.eval g (Ogive.commit A i k pid a K) with ⟨_ | y, k'⟩
  · rw [hr] at e; simp at e
  · have := key y (by rw [hr])
    rw [hr] at this e
    simp only at this
    simp only [this, Hop.eval_bind, Hop.eval_pure, Option.some.injEq] at e ⊢
    subst e
    simp
theorem later_open (pid : Hash) (i : Γ.Party) (k : Pairs.Keeper slots Γ) (a K cm sum) (P : Pairs.Pool slots Γ) (x y : Key)
    (h : k.pools pid = some P) (hs : P.more.string = some y) : Pairs.open pid i k a K cm sum x =
      if x = y then (fun r => (r.1, if r.1.isSome then r.2.setPool pid P else r.2)) <$> Ogive.open i k pid a K cm sum
      else pure (none, k.setBlock (pid, a) none) := by
  obtain ⟨S, p, t, J, n, ⟨z⟩⟩ := P
  cases hs
  by_cases e : x = y
  · subst e; simp [Pairs.open, h, Option.filter]
  · simp [Pairs.open, h, Option.filter, e, Ne.symm e]
theorem eval_ev {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) : Hop.eval g p = ev g p := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact ih _
  | ask _ _ ih => exact ih _
namespace Run4
/-- The keeper after the first Commit, the first Open and the second Commit. -/
def L₁ : Pairs.Keeper false Run4.Γ := ((K₀ 0).setPool 0 (pool 0 1 none)).setBlock (0, 0) (some (.committed 1))
def L₂ : Pairs.Keeper false Run4.Γ := (L₁.setBlock (0, 0) (some (.opened 1 0 0 0))).setPool 0 (pool 0 1 (some 0))
def L₃ : Pairs.Keeper false Run4.Γ := (L₂.setPool 0 (pool 0 2 (some 0))).setBlock (0, 1) (some (.committed 1))
theorem c1 : ev zeros (Pairs.commit 0 0 (S 0) (K₀ 0) 0 1) = (some (0, 0, 0), L₁) := by
  simp only [Pairs.commit, ev_bind, ev_commit (S 0) (K₀ 0) 0 1 (P := pool 0 0 none) (by simp [K₀, Keeper.keep, Keeper.empty]) (by simp [pool]),
    Keeper.setBlock, Keeper.setPool, update_self]
  simp [pool, link, stream, low, keyed, L₁, Keeper.setBlock, Keeper.setPool]
theorem o1 : ev zeros (Pairs.open 0 (S 0) L₁ 0 1 0 0 0) = (some 0, L₂) := by
  have h : L₁.pools 0 = some (pool 0 1 none) := by simp [L₁, Keeper.setPool, Keeper.setBlock]
  simp only [Pairs.open, h, Option.filter, pool]
  rw [if_pos (by simp), Option.elim_some, ev_map, ev_open _ _ _ 1 h (by simp [L₁, Keeper.setPool, Keeper.setBlock])]; rfl
theorem c2 : ev zeros (Pairs.commit 0 0 (S 0) L₂ 1 1) = (some (0, 0, 0), L₃) := by
  have h : L₂.pools 0 = some (pool 0 1 (some 0)) := by simp [L₂, Keeper.setPool, Keeper.setBlock]
  have hK : 1 ≤ 1 ∧ 1 ≤ 64 ∧ (pool 0 1 (some 0)).next ≤ 1 ∧ 1 + 1 ≤ (pool 0 1 (some 0)).J := by simp [pool]
  have v : ev zeros (each 64 fun t => each (Form.pairs false).groups fun g => if t.val < 1 ∧ (Form.pairs false).Holds (pool 0 1 (some 0)).p g then
      drawn (Γ := toy 4) 0 0 (pool 0 1 (some 0)).S (pool 0 1 (some 0)).toss (1 + t) g else pure 0).run = some 0 :=
    ev_oEach _ fun t => ev_oEach _ fun g => by split_ifs; exacts [ev_drawn .., rfl]
  have c : ev zeros (Ogive.commit 0 (S 0) L₂ 0 1 1) =
      (some 0, (L₂.setPool 0 { pool 0 1 (some 0) with next := 1 + 1 }).setBlock (0, 1) (some (.committed 1))) := by
    simp only [Ogive.commit, h, Option.filter, decide_eq_true hK, if_true, Option.elim_some, ev_bind, ev_H, low, pads_zero, v, Rime.Live.Sign.ev_pure, Pi.zero_apply]
    erw [show (fun _ : Fin 64 => row.part (Form.pairs false) 0 (pool 0 1 (some 0)).p + 0) = 0 from funext fun _ => by rw [part_zero, add_zero]; rfl, below_zero]; rfl
  simp only [Pairs.commit, ev_bind, c, Keeper.setBlock, Keeper.setPool, update_self]
  simp [pool, link, stream, low, keyed, L₃, Keeper.setBlock, Keeper.setPool]
theorem o2 : (ev zeros (Pairs.open 0 (S 0) L₃ 1 1 0 0 0)).1 = some 0 := by
  have h : L₃.pools 0 = some (pool 0 2 (some 0)) := by simp [L₃, Keeper.setPool, Keeper.setBlock]
  have b : L₃.blocks (0, 1) = some (.committed 1) := by simp [L₃, Keeper.setPool, Keeper.setBlock]
  have o : ev zeros (Ogive.open (S 0) L₃ 0 1 1 0 0) = (some 0, L₃.setBlock (0, 1) (some (.opened 1 0 0 0))) := by
    simp [Ogive.open, h, b, sdOf, low, keyed, below_zero, ev_ite]; rfl
  rw [later_open _ _ _ _ _ _ _ _ _ _ h rfl, if_pos rfl, ev_map, o]
end Run4
theorem relinks : Relinks := by
  refine ⟨fun _ _ pid i k P a K h => ⟨fun g A r e => commit_link g pid A i k a K P r h e, fun cm sum x y => later_open pid i k a K cm sum P x y h⟩,
    Run4.Γ, zeros, 0, 0, Run4.S 0, Run4.pool 0 0 none, 1, 0, 0, 0, rfl, ?_⟩
  have c1 := Run4.c1
  unfold Run4.K₀ at c1
  simp only [eval_ev, c1, Run4.o1, Run4.c2, Run4.o2]
  simp
end Ogive.Witness
