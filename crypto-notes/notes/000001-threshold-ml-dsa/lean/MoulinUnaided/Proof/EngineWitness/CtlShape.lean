import Moulin.Proof.Engine.SoundLaneSum
import MoulinUnaided.Proof.EngineWitness.CtlPlot
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} {β : Type} {D : Scene G} {sh : Form → Fq} {ε : Fq}

def lay : Layout G := ⟨1, [(0, 0)], fun p => (0, ⟨p.elim (·.val) (5895 + ·.val), by cases p <;> simp <;> omega⟩),
  fun _ _ => False, fun _ _ => .step false false [one (.inr (0, 0))] fun _ => .done (some ⟨[], []⟩)⟩
theorem lay_fits {t : Moulin.Engine.Task G} (ht : t.to = none) : (lay (G := G)).Fits t where
  pairs := by simp [lay]
  norm a := by
    have e (k : Fin 176) : ∑ k', (lay (G := G)).mat k k' * a k' = if k = 0 then 2 * a 0 else 0 := by
      rw [sum_eq_single 0 (fun b _ hb => by simp [Layout.mat, lay, hb.symm]) (by simp)]
      by_cases h : k = 0 <;> simp [Layout.mat, lay, h, eq_comm]
      norm_num
    have := single_le_sum (f := fun k => a k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)
    simp only [e, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_eq', mem_univ, if_true]
    nlinarith [sq_nonneg (a 0)]
  base := ⟨fun p p' h => by
    have := congrArg (·.2.val) h
    rcases p with p | p <;> rcases p' with p' | p' <;> simp [lay] at this ⊢ <;> omega, fun _ => Nat.one_pos⟩
  shown _ _ := False.elim
  within _ _ := ⟨by simp, fun f hf v hv => by
    obtain rfl := List.mem_singleton.1 hf
    obtain rfl : v = .inr (0, 0) := by_contra fun h => hv (Pi.single_eq_of_ne h _)
    exact Nat.one_pos, fun _ => trivial⟩
  lists _ _ := ⟨rfl, by rw [ht]; rfl, fun _ _ => rfl⟩
def Lone (D : Scene G) : Prop := D.L = lay
theorem Lone.not_shown (h : Lone D) (p : Fin 192) (c : Cell) : ¬ D.L.Shown D.t p c := by rw [h]; exact id
theorem Lone.prog (h : Lone D) : Ctl.prog D = .step false false [one (.inr (0, 0))] fun _ => .done (some ⟨[], []⟩) := by
  unfold Ctl.prog; rw [h]; rfl
theorem forged_step (toss say : Bool) (v : List Form) (k : Heard G → Rounds G β) (h : Heard G) :
    forged sh ε (.step toss say v k) h = let vals := bump ε (v.map sh)
      let h' : Heard G := ⟨if toss then 0 else h.g, if say then fun _ => vec vals else h.y, vals⟩
      ((forged sh 0 (k h') h').1, (forged sh 0 (k h') h').2.1, v.zip vals ++ (forged sh 0 (k h') h').2.2) := rfl
theorem forged_some (h : Lone D) (h0 : Heard G) : (forged sh ε (prog D) h0).1.isSome := by rw [h.prog]; rfl
theorem forged_seen (h : Lone D) (h0 : Heard G) :
    (forged sh ε (prog D) h0).2.2 = [(one (.inr (0, 0)), sh (one (.inr (0, 0))) + ε)] := by rw [h.prog]; rfl
theorem forged_within {ok : Form → Prop} {p : Rounds G β} {n : ℕ} (h : p.Within ok n) (h0 : Heard G) :
    ∀ y ∈ (forged sh ε p h0).2.2, ok y.1 := by
  induction p generalizing n h0 ε with
  | done b => intro y hy; simp [forged] at hy
  | step toss say v k ih =>
    intro y hy
    rw [forged_step] at hy
    rcases List.mem_append.1 hy with hy | hy
    exacts [h.2.1 _ (List.of_mem_zip hy).1, ih _ (h.2.2 _) _ y hy]
theorem map_laneOf {M : Type} [AddCommGroup M] [Module Fq M] (h : Lone D) (φ : Form × Fq →ₗ[Fq] M) (c : Coin2)
    (seen : List (Form × Fq)) (l : Fin 3) :
    φ (laneOf D c seen l) = ∑ i : Fin 2097152, c.2 l (.inr i) • φ (seen.getD i 0) := by
  unfold laneOf
  rw [filter_false_of_mem fun x _ => h.not_shown x.1 x.2, sum_empty, zero_add, map_sum]
  exact sum_congr rfl fun i _ => φ.map_smul _ _
theorem getD_prop {α : Type} {p : α → Prop} {l : List α} {d : α} (hd : p d) (h : ∀ y ∈ l, p y) (i : ℕ) : p (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact hd
  | some y => exact h y (List.mem_of_getElem? e)
theorem sum_first {n : ℕ} [NeZero n] (w : Fin n → Fq) (a : ℕ → Fq) (h : ∀ i, a (i + 1) = 0) :
    ∑ i : Fin n, w i • a i = w 0 * a 0 := by
  rw [sum_eq_single 0 (fun i _ hi => ?_) (by simp)]
  · rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => hi (Fin.ext e) : i.val ≠ 0)
    rw [hm, h, smul_zero]
theorem lane_forged (h : Lone D) (hL : D.L.Fits D.t) (tot : Var → Fq) (c : Coin2)
    (l : Fin 3) : let y := laneOf D c (forged (fun f => f.on tot + f.2) ε (prog D) ⟨0, 0, []⟩).2.2 l
    y.2 - y.1.2 = y.1.on tot + c.2 l (.inr 0) * ε ∧ ∀ v, y.1.1 v ≠ 0 → InRun D.L v := by
  intro y
  have hin := forged_within (sh := fun f => f.on tot + f.2) (ε := ε) (p := prog D) (hL.within _ _) ⟨0, 0, []⟩
  have e := forged_seen (sh := fun f => f.on tot + f.2) (ε := ε) h ⟨0, 0, []⟩
  generalize one (.inr (0, 0)) = f at e
  refine ⟨?_, fun v hv => by_contra fun hn => hv ?_⟩
  · have := map_laneOf h (Sound.gapOn tot) c (forged (fun f => f.on tot + f.2) ε (prog D) ⟨0, 0, []⟩).2.2 l
    rw [sum_first _ (fun i => Sound.gapOn tot (List.getD _ i 0)) fun i => by
      rw [e, List.getD_cons_succ, List.getD_nil, map_zero]] at this
    rw [e, List.getD_cons_zero, ← e] at this
    have h1 : y.2 - (y.1.on tot + y.1.2) = c.2 l (.inr 0) * (f.on tot + f.2 + ε - (f.on tot + f.2)) := this
    linear_combination h1
  · refine (map_laneOf h (Sound.evAt v) c _ l).trans (sum_eq_zero fun i _ => ?_)
    rw [getD_prop (p := fun y => Sound.evAt v y = 0) (map_zero _) (fun y hy => by_contra fun h0 => hn (hin y hy v h0)) i,
      smul_zero]
end MoulinUnaided.Engine.Witness.Ctl
