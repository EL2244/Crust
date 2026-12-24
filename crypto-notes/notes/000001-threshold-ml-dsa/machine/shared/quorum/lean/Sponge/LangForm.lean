import Sponge.LangStatic
import Lang.WfExpr
/-! The table is well formed. -/
namespace Threshold.Lang
open Sponge (lanesOf)
open Kp
variable {π : Sponge.St → Sponge.St}

/-- Calls of keccak_f have a head that suits the table, and a literal result. -/
def Stmt.named : Stmt → Bool
  | .seq a b | .ite _ a b => a.named && b.named
  | .for _ _ _ b => b.named
  | .call h b res .. => if h.name = "keccak_f" then h.nargs == 0 && decide (25 < h.vars.length) && (List.range 26).all (fun j => (h.var j).w == .u64) &&
      decide (0 < h.params.length) && (h.arr 0).w == .u64 && h.writable 0 && (res matches .lit _) else b.named
  | _ => true
variable {h : Head} {sc : List Nat}
theorem bits_le (w : W) : w.bits ≤ 64 := by cases w <;> decide
theorem lane_lt (x : Sponge.St) (j : Nat) : rd (lanesOf x) j < 2 ^ 64 := by
  have h := Sponge.lanes_lanesOf x
  generalize lanesOf x = A at h ⊢
  exact h.2 j
theorem narrower_64 (e : Expr) : narrower h e .u64 = .ok () := need_ok.2 (decide_eq_true (bits_le _))
theorem hit_wf (hs : ∀ j < 25, sc.contains j = true) (x : Sponge.St) : (hit x).wf h sc = .ok () := by
  have : ∀ l : List Nat, (∀ j ∈ l, j < 25) → let e := l.foldr (fun j => Expr.bin .and .u8 (.bin .eq .u64 (.var j) (.lit (rd (lanesOf x) j)))) (.lit 1)
      e.wf h sc = .ok () ∧ e.width h = .u8 := fun l hl => by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons j l ih =>
      obtain ⟨a, b⟩ := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
      refine ⟨?_, rfl⟩
      simp only [List.foldr_cons, Expr.wf, bind_ok, exists_unit, need_ok, narrower, Op.isShift, Bool.false_eq_true, if_false, a, b,
        decide_eq_true_eq, true_and]
      exact ⟨⟨hs j (hl j List.mem_cons_self), lane_lt .., bits_le _, bits_le _⟩, Nat.le_refl _, Nat.le_refl _⟩
  exact (this _ fun _ => List.mem_range.1).1
theorem pick_wf (hs : ∀ j < 25, sc.contains j = true) (i : Nat) (l : List Sponge.St) : (pick π i l).wf h sc = .ok () := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [pick, Expr.wf, bind_ok, exists_unit, need_ok, hit_wf hs, ih, decide_eq_true_eq, true_and, and_true]
    exact lane_lt ..
theorem table_wf (h1 : 25 < h.vars.length) (h2 : ∀ j < 26, (h.var j).w = .u64) (h3 : 0 < h.params.length) (h4 : (h.arr 0).w = .u64)
    (h5 : h.writable 0 = true) : ∃ sc, (table π).wf h false [] [] = .ok sc := by
  have arr : isArr h 0 = .ok () := need_ok.2 (decide_eq_true (by omega))
  have lit : ∀ j < 25, ∀ sc, (Expr.lit j).wf h sc = .ok () := fun j hj _ => need_ok.2 (decide_eq_true (by omega))
  have sets : ∀ (l : List Nat) sc, (∀ j ∈ l, j < 25) → ∃ sc', (l.foldr (fun j => .seq (.set j (.get 0 (.lit j)))) Stmt.skip).wf h false [] sc = .ok sc' ∧
      ∀ j, j ∈ l ∨ j ∈ sc → j ∈ sc' := fun l => by
    induction l with
    | nil => exact fun sc _ => ⟨sc, rfl, fun j k => k.resolve_left nofun⟩
    | cons j l ih =>
      intro sc hl
      have hj := hl j List.mem_cons_self
      obtain ⟨sc', a, b⟩ := ih (if sc.contains j then sc else j :: sc) fun i hi => hl i (List.mem_cons_of_mem _ hi)
      refine ⟨sc', ?_, fun i k => b i ?_⟩
      · simp only [List.foldr_cons, Stmt.wf, Expr.wf, bind_ok, exists_unit, assign, need_ok, pure_ok, arr, true_and]
        refine ⟨_, ⟨decide_eq_true (by omega), ?_, rfl⟩, a⟩
        simp only [Expr.width, h4, h2 j (by omega)]
        simp; omega
      · rcases k with k | k
        · rcases List.mem_cons.1 k with rfl | k
          · right; split
            · exact List.contains_iff_mem.1 ‹_›
            · exact List.mem_cons_self
          · exact .inl k
        · right; split
          · exact k
          · exact List.mem_cons_of_mem _ k
  obtain ⟨sc, a, b⟩ := sets (List.range 25) [] fun _ => List.mem_range.1
  have hs : ∀ j < 25, sc.contains j = true := fun j hj => List.contains_iff_mem.2 (b j (.inl (List.mem_range.2 hj)))
  have puts : ∀ l : List Nat, (∀ j ∈ l, j < 25) →
      (l.foldr (fun j => .seq (.put 0 (.lit j) (pick π j (MM.univ _)))) Stmt.skip).wf h false [] sc = .ok sc := fun l hl => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldr_cons, Stmt.wf]
      refine bind_ok.2 ⟨sc, ?_, ih fun i hi => hl i (List.mem_cons_of_mem _ hi)⟩
      simp only [Stmt.wf, Slice.wf, bind_ok, exists_unit, need_ok, pure_ok, arr, lit j (hl j List.mem_cons_self), pick_wf hs, h4, h5,
        narrower_64, beq_self_eq_true, Bool.or_true, and_self]
  refine ⟨sc, bind_ok.2 ⟨[], ?_, bind_ok.2 ⟨sc, a, puts _ fun _ => List.mem_range.1⟩⟩⟩
  simp only [Stmt.wf, bind_ok, exists_unit, need_ok, pure_ok, lit 0 (by omega), h2 25 (by omega), true_and]
  simp [h1]
theorem on_wf (c : Stmt) : ∀ {h top ix sc sc'}, c.named = true → c.wf h top ix sc = .ok sc' → (c.on π).wf h top ix sc = .ok sc' := by
  induction c with
  | seq a b iha ihb =>
    intro h top ix sc sc' n e
    simp only [Stmt.named, Bool.and_eq_true] at n
    obtain ⟨u, e1, e2⟩ := bind_ok.1 e
    exact bind_ok.2 ⟨u, iha n.1 e1, ihb n.2 e2⟩
  | ite c a b iha ihb =>
    intro h top ix sc sc' n e
    simp only [Stmt.named, Bool.and_eq_true] at n
    simp only [Stmt.wf, Stmt.on, withBody, bind_ok] at e ⊢
    obtain ⟨u, e0, v, e1, w, e2, e3⟩ := e
    exact ⟨u, e0, v, iha n.1 e1, w, ihb n.2 e2, e3⟩
  | «for» i lo hi b ih =>
    intro h top ix sc sc' n e
    simp only [Stmt.wf, Stmt.on, withBody, bind_ok] at e ⊢
    obtain ⟨u, e0, v, e1, w, e2, z, e3, e4⟩ := e
    exact ⟨u, e0, v, e1, w, e2, z, ih n e3, e4⟩
  | call g b res x args arrs ih =>
    intro h top ix sc sc' n e
    rw [Stmt.on, withBody, Stmt.wf.eq_def]
    rw [Stmt.wf.eq_def] at e
    dsimp only at e ⊢
    obtain ⟨u, e0, e⟩ := bind_ok.1 e
    obtain ⟨v, e1, e⟩ := bind_ok.1 e
    obtain ⟨w, e2, e⟩ := bind_ok.1 e
    rw [Stmt.named.eq_def] at n
    dsimp only at n
    split <;> rename_i k <;> simp only [k, if_true, if_false] at n
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at n
      obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩ := n
      obtain ⟨z, hz⟩ := table_wf (π := π) n2 n3 n4 n5 n6
      refine bind_ok.2 ⟨u, e0, bind_ok.2 ⟨z, by rw [n1]; exact hz, bind_ok.2 ⟨w, ?_, e⟩⟩⟩
      cases res <;> first | exact e2 | cases n7
    · exact bind_ok.2 ⟨u, e0, bind_ok.2 ⟨v, ih n e1, bind_ok.2 ⟨w, e2, e⟩⟩⟩
  | _ => exact fun _ e => e
theorem start_named : (sponge_start.call none [] []).named = true := by decide +kernel
theorem absorb_named : (sponge_absorb.call none [] []).named = true := by decide +kernel
theorem squeeze_named : (sponge_squeeze.call none [] []).named = true := by decide +kernel
theorem hasher_named (d : Dom) (k : Nat) : (hasher d k).body.named = true := by
  have : ∀ n j, (absorbs d k n j).named = true := fun n => by
    induction n with
    | zero => exact fun _ => squeeze_named
    | succ n ih => exact fun _ => Bool.and_eq_true_iff.2 ⟨absorb_named, ih _⟩
  refine Bool.and_eq_true_iff.2 ⟨rfl, ?_⟩
  split
  · exact Bool.and_eq_true_iff.2 ⟨start_named, this ..⟩
  · exact this ..
end Threshold.Lang
