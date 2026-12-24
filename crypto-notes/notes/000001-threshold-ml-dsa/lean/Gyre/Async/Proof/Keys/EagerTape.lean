import Gyre.Async.Proof.Signing.EagerDist
import Gyre.Async.Proof.Signing.EagerTape
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Coupling.Eager
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
open Gyre.Async.Base.Eager (mean_update valOn valOn_unif nextAt nextOn_congr Fresh exists_leaf)
open Common (mean ind)
open scoped ENNReal
variable {α ι σ Qu : Type} {Re : Qu → Type} {H : Bytes → Common.Out} [DecidableEq ι] {T : Finset ι}

abbrev Tapes (T : Finset ι) := T → Fin 137077 → Fq
def read (t : Tapes T) (i : ι) (u : ℕ) : Fq := nth (table T t i) u
def AgreeFrom (i : ι) (u : ℕ) (t t' : Tapes T) : Prop := ∀ j w, j ≠ i ∨ u ≤ w → read t j w = read t' j w

theorem read_update (t : Tapes T) (i : T) (u : Fin 137077) (b : Fq) (j : ι) (w : ℕ) :
    read (Function.update t i (Function.update (t i) u b)) j w = if j = i ∧ w = u then b else read t j w := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨u, hu⟩ := u
  unfold read table nth
  by_cases hj : j = i
  · subst hj
    simp only [hi, dif_pos, Function.update_self, true_and]
    by_cases hw : w = u
    · subst hw
      simp [hu]
    · rw [if_neg hw]
      split_ifs with h
      · exact Function.update_of_ne (fun e => hw (congrArg Fin.val e)) _ _
      · rfl
  · rw [if_neg fun e => hj e.1]
    by_cases hT : j ∈ T
    · simp only [hT, dif_pos]
      rw [Function.update_of_ne fun e => hj (congrArg Subtype.val e)]
    · simp only [hT, dif_neg, not_false_eq_true]

theorem mean_one (i : T) (u : Fin 137077) (G : Tapes T → ℝ≥0∞) : mean (Common.unif (Tapes T)) G =
    mean (Common.unif Fq) fun b => mean (Common.unif (Tapes T)) fun t => G (Function.update t i (Function.update (t i) u b)) := by
  rw [mean_update i G, mean_update u]
  refine congrArg _ (funext fun b => ?_)
  rw [mean_update i fun t => G (Function.update t i (Function.update (t i) u b))]
  simp only [Function.update_self, Function.update_idem]

theorem mean_block {i : ι} (hi : i ∈ T) (m : ℕ) : ∀ u, u + m ≤ 137077 → ∀ Ψ : (Fin m → Fq) → Tapes T → ℝ≥0∞,
    (∀ v t t', AgreeFrom i (u + m) t t' → Ψ v t = Ψ v t') →
    mean (Common.unif (Tapes T)) (fun t => Ψ (fun j => read t i (u + j)) t) =
      mean (Common.unif (Fin m → Fq)) fun v => mean (Common.unif (Tapes T)) (Ψ v) := by
  induction m with
  | zero =>
    intro u _ Ψ _
    have e : ∀ v : Fin 0 → Fq, v = Fin.elim0 := fun v => funext fun j => j.elim0
    simp only [e, mean_const]
  | succ m ih =>
    intro u hu Ψ hΨ
    rw [mean_one ⟨i, hi⟩ ⟨u, by omega⟩, ← mean_unif_congr (Fin.consEquiv fun _ : Fin (m + 1) => Fq),
      mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [← ih (u + 1) (by omega) (fun v => Ψ (Fin.consEquiv (fun _ : Fin (m + 1) => Fq) (b, v)))
      fun v t t' e => hΨ _ t t' (by rwa [show u + (m + 1) = u + 1 + m by omega])]
    refine congrArg _ (funext fun t => ?_)
    rw [hΨ _ _ t fun j w hw => by rw [read_update, if_neg]; rintro ⟨rfl, rfl⟩; simp at hw]
    refine congrArg (Ψ · t) (funext fun j => ?_)
    rw [read_update]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.consEquiv]
    · rw [if_neg (by simp)]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_succ, Fin.val_succ]
      congr 1
      omega

theorem mean_nextOn {i : ι} (hi : i ∈ T) (Φ : List Fq × Arith.Circ Fq α × ℕ → Tapes T → ℝ≥0∞)
    (hΦ : ∀ r t t', AgreeFrom i r.2.2 t t' → Φ r t = Φ r t') (c : Arith.Circ Fq α) :
    ∀ u, u ≤ 137077 → Fresh c (137077 - u) → mean (Common.unif (Tapes T)) (fun t => Φ (nextOn H (read t i) c u) t) =
      valOn H (fun r => mean (Common.unif (Tapes T)) (Φ r)) (nextAt c u) := by
  induction c with
  | ret a => exact fun _ _ _ => rfl
  | coin n k ih => exact fun _ _ hc => hc.elim
  | ask x k ih =>
    intro u hu hc
    cases x with
    | fresh n =>
      have h1 := hc.1
      simp only [nextOn, nextAt]
      rw [valOn_unif, mean_block hi n u (by omega) (fun v t => Φ (nextOn H (read t i) (k v) (u + n)) t) fun v t t' e => by
        have := nextOn_congr (H := H) (sup := read t i) (sup' := read t' i) (k v) (u + n) fun w hw => e i w (.inr hw)
        rw [← this.1]
        exact hΦ _ t t' fun j w hw => e j w (hw.imp id this.2.trans)]
      exact congrArg _ (funext fun v => ih v _ (by omega) (by rw [← Nat.sub_sub]; exact hc.2 v))
    | hash y => exact ih _ u hu (hc _)
    | reveal n v => rfl
    | multiply n x y l => rfl

def logged (h : (x : Qu) → σ → Coin.P (Re x × σ)) (x : Qu) (z : σ × List (Qu × σ)) : Coin.P (Re x × σ × List (Qu × σ)) :=
  h x z.1 >>= fun r => pure (r.1, r.2, (x, z.1) :: z.2)
def Names (h : (x : Qu) → σ → Coin.P (Re x × σ)) (ok : Qu → σ → Prop) : Coin.Prog Qu Re α → σ → Prop
  | .ret _, _ => True
  | .coin _ k, s => ∀ i, Names h ok (k i) s
  | .ask x k, s => ok x s ∧ ∀ r, Arith.Leaf (h x s) r → Names h ok (k r.1) r.2
variable {h : (x : Qu) → σ → Coin.P (Re x × σ)} {ok : Qu → σ → Prop}

theorem leaf_logged {x : Qu} {k : Re x → Coin.Prog Qu Re α} {s : σ} {l : List (Qu × σ)} {y : α × σ × List (Qu × σ)} :
    Arith.Leaf ((Coin.Prog.ask x k).serve (logged h) (s, l)) y ↔
      ∃ r, Arith.Leaf (h x s) r ∧ Arith.Leaf ((k r.1).serve (logged h) (r.2, (x, s) :: l)) y := by
  simp only [serve_ask, logged, bind_assoc, leaf_bind, pure_def, ret_bind]

theorem log_grows (p : Coin.Prog Qu Re α) :
    ∀ (s : σ) (l : List (Qu × σ)) y, Arith.Leaf (p.serve (logged h) (s, l)) y → l ⊆ y.2.2 := by
  induction p with
  | ret a => intro s l y hy; rw [leaf_pure.1 hy]
  | coin n k ih => intro s l y hy; obtain ⟨i, hi⟩ := Base.leaf_coin.1 hy; exact ih i s l y hi
  | ask x k ih =>
    intro s l y hy
    obtain ⟨r, -, hr⟩ := leaf_logged.1 hy
    exact List.Subset.trans (List.subset_cons_self _ l) (ih _ _ _ y hr)

theorem names_of_log (p : Coin.Prog Qu Re α) : ∀ (s : σ) (l : List (Qu × σ)),
    (∀ y, Arith.Leaf (p.serve (logged h) (s, l)) y → ∀ x ∈ y.2.2, ok x.1 x.2) → Names h ok p s := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | coin n k ih => exact fun s l e i => ih i s l fun y hy => e y (.coin i hy)
  | ask x k ih =>
    intro s l e
    refine ⟨?_, fun r hr => ih _ _ _ fun y hy => e y (leaf_logged.2 ⟨r, hr, hy⟩)⟩
    obtain ⟨y, hy⟩ := exists_leaf ((Coin.Prog.ask x k).serve (logged h) (s, l))
    obtain ⟨r, -, hr⟩ := leaf_logged.1 hy
    exact e y hy (x, s) (log_grows _ _ _ y hr (List.mem_cons_self ..))
end Gyre.Async.Coupling.Eager
