import Spec.Shrincs
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! The bound on queries can be met: SHRINCS's verifier makes at most 2,822. -/
open Sylvanite Comp Classical
noncomputable section
namespace Upgrade.ManyKeys.Witness
open Scheme
variable {V : Type} {S : Scheme V}

def size : S.P → ℕ
  | .given _ => 0
  | .hash _ k => ∑ i, size (k i) + 1

theorem cost_each {Q R α w} : ∀ {n} {f : Fin n → Comp Q R α} {k : Fin n → ℕ}, (∀ i, (f i).Cost w (k i)) →
    (each f).Cost w (∑ i, k i)
  | 0, _, _, _ => .pure _ _
  | _ + 1, _, k, h => (h 0).bind' (m := ∑ i : Fin _, k i.succ)
      (fun _ => (cost_each fun i => h i.succ).bind (m := 0) fun _ => .pure _ _) (Fin.sum_univ_succ _).ge
theorem cost_eval (v) : ∀ pl : S.P, (eval v pl).QBound (size pl)
  | .given _ => .pure _ _
  | .hash _ k => (cost_each fun i => cost_eval v (k i)).bind fun _ => Cost.ask (w := fun _ => 1) _
theorem cost_obind {Q R α β w n m} {c : OptionT (Comp Q R) α} {f : α → OptionT (Comp Q R) β} (h : c.run.Cost w n)
    (k : ∀ a, (f a).run.Cost w m) : (c >>= f).run.Cost w (n + m) :=
  h.bind fun a => by cases a; exacts [.pure _ _, k _]

theorem size_chain (k c d j) (h : ∀ i, S.ar (S.step k c i) = 1) : size (chain (S := S) k c d j) ≤ j := by
  unfold chain
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.induction_succ]
    split_ifs
    · exact Nat.zero_le _
    · simpa [size, h] using ih
theorem size_climb : ∀ (l) (x : S.P), size (climb l x) = size x + l.length
  | [], _ => rfl
  | ⟨t, i⟩ :: l, x => by
    rw [climb, size_climb, size, Finset.sum_eq_single i (fun j _ h => by rw [ite_eq_right h]; rfl) (by simp), ite_eq_left rfl,
      List.length_cons]
    omega

variable [Inhabited V]
theorem cost_root (pl : S.P) (ord pad x) : (root pl ord pad x).run.QBound (size pl) := by
  simp only [root]; split_ifs
  exacts [(cost_eval ..).bind (m := 0) fun _ => .pure _ _, .pure _ _]
theorem cost_layer (k x l) (h : ∀ c i, S.ar (S.step k c i) = 1) :
    (layer k x l).run.QBound (1 + (S.ar (S.ends k) * S.len k + 1 + (S.path k).length)) := by
  refine cost_obind ?_ fun y => (cost_root ..).mono ?_
  · cases l.1 <;> simp only [digits] <;> split_ifs
    exacts [.pure _ _, .pure _ _, cost_obind (m := 0) ((Cost.ask (w := fun _ => 1) _).bind (m := 0) fun _ => .pure _ _)
      fun _ => by split_ifs <;> exact .pure _ _, .pure _ _]
  · rw [plan, size_climb, size]
    gcongr
    exact (Finset.sum_le_sum fun c _ => size_chain k c _ _ (h c)).trans (by simp)
theorem cost_layers {a} (h : ∀ k x l, (layer (S := S) (.inl k) x l).run.QBound a) :
    ∀ ks x ls, (layers (S := S) ks x ls).run.QBound (ks.length * a)
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => .pure _ _
  | _ :: ks, _, _ :: ls => (cost_obind (h ..) fun y => cost_layers h ks y ls).mono (by simp [add_mul, add_comm])

open Shrincs
theorem size_fors {n tries} (t k i) : ∀ z, size (S := scheme n tries) (forsPlan t k i z) = z + 1
  | 0 => by simp [forsPlan, size]
  | z + 1 => by
    rw [forsPlan, size, Finset.sum_eq_single (fin 2 (i / 2 ^ z)) (fun j _ h => by rw [ite_eq_right h]; rfl) (by simp),
      ite_eq_left rfl, size_fors]
theorem length_xmss (l t) : ∀ m z i, (xmssPath l t m z i).length = m
  | 0, _, _ => rfl
  | m + 1, _, _ => congrArg (· + 1) (length_xmss l t m ..)
theorem length_fxmss : ∀ m z i, (fxmssPath m z i).length = m
  | 0, _, _ => rfl
  | m + 1, _, _ => congrArg (· + 1) (length_fxmss m ..)

theorem verify_cost {n tries} (pk m σ) : (verify (S := scheme n tries) pk m σ).QBound 2822 := by
  cases σ with
  | stateless r o ls =>
    refine (Cost.ask (w := fun _ => 1) _).bind (m := 2821) fun d => Cost.bind (m := 0) ?_ fun _ => .pure _ _
    rw [ite_eq_left trivial]
    refine (cost_obind (cost_root ..) fun y => cost_layers (S := scheme n tries) (a := 536) (fun ⟨l, t, k⟩ x l' => ?_) ..).mono ?_
    · exact (cost_layer (S := scheme n tries) _ x l' fun _ _ => rfl).mono (by simp [length_xmss, Tw.ar])
    · simp [size, size_fors, hypertree, Tw.ar]
  | stateful p r l =>
    refine (Cost.ask (w := fun _ => 1) _).bind (m := 2821) fun d => Cost.bind (m := 0) ?_ fun _ => .pure _ _
    exact (cost_layer _ _ l fun _ _ => rfl).mono (by simp [length_fxmss, Tw.ar]; omega)

variable {U : Type} {n : ℕ} {tree : U → _}
theorem check_cost (f : Forgery fun u => shrincs n (tree u)) : (check f).Cost cost 2822 :=
  (Cost.ask (w := cost) _).bind' (fun _ => Cost.bind (m := 0)
    (Cost.subst (w := fun _ => 1) (fun _ => Cost.ask (w := cost) _) (verify_cost ..)) fun _ => .pure _ _) le_rfl
/-- An attacker with `q` queries meets the premise of the theorems with `q + 2822`. -/
theorem play_cost {A : Attacker fun u => shrincs n (tree u)} {q} (h : A.Cost cost q) : (play A).Cost cost (q + 2822) :=
  h.bind check_cost
theorem qplay_cost {G} {A : QProg (fun u => shrincs n (tree u)) G (Forgery _)} {q} (h : A.Cost (Quantum.weight 1 cost) q) :
    (qplay A).Cost (Quantum.weight 1 cost) (q + 2822) :=
  h.bind fun f => Cost.subst (fun _ => Cost.ask (w := Quantum.weight 1 cost) _) (check_cost f)

end Upgrade.ManyKeys.Witness
