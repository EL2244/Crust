import Sylvanite.Spec.Lemmas.Math.Privacy.Close
/-!
Expectation lemmas for distributions; monad laws, `run`/`sim`/`subst`/`eval` equations and query-cost bounds for
oracle computations `Comp`; and facts on the lazily sampled random oracle `ro`.
-/
open PMF ENNReal
namespace Sylvanite
open Privacy

/-! ### Expectations -/
section Ex
variable {α β : Type*}

theorem ex_bind (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (p.bind k) f = Ex p fun a => Ex (k a) f := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem ex_pure (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  rw [Ex, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply]

theorem ex_map (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [PMF.map, ex_bind]; simp only [Function.comp_def, ex_pure]

theorem ex_add (p : PMF α) (f g : α → ℝ≥0∞) :
    Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  simp only [Ex, mul_add, ENNReal.tsum_add]

theorem ex_const (p : PMF α) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  rw [Ex, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem ex_mul_const (p : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    Ex p (fun a => f a * c) = Ex p f * c := by
  simp only [Ex, ← mul_assoc, ENNReal.tsum_mul_right]

theorem ex_mono (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) :
    Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases ha : a ∈ p.support
    · gcongr; exact h a ha
    · simp [(p.apply_eq_zero_iff a).2 ha]

theorem ex_congr (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = g a) :
    Ex p f = Ex p g :=
  le_antisymm (ex_mono p fun a ha => (h a ha).le) (ex_mono p fun a ha => (h a ha).ge)

theorem ex_le_of_le (p : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ c) :
    Ex p f ≤ c := (ex_mono p h).trans (ex_const p c).le

open Classical in
theorem pr_eq_ex (p : PMF α) (E : α → Prop) : Pr p E = Ex p fun a => if E a then 1 else 0 := by
  rw [Pr_eq_tsum, Ex]; exact tsum_congr fun a => by split_ifs <;> simp

theorem pr_bind_ex (p : PMF α) (k : α → PMF β) (E : β → Prop) :
    Pr (p.bind k) E = Ex p fun a => Pr (k a) E := Pr_bind p k E

theorem bind_congr_support (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(p.apply_eq_zero_iff a).2 ha]

theorem map_congr_support (p : PMF α) {f g : α → β} (h : ∀ a ∈ p.support, f a = g a) :
    p.map f = p.map g :=
  bind_congr_support p fun a ha => by simp [h a ha]

theorem pr_eq_zero {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, ¬ E a) : Pr p E = 0 :=
  le_antisymm ((Pr_mono p (F := fun _ => False) h).trans (Pr_false p).le) zero_le

end Ex

namespace Comp
variable {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {α β γ σ τ : Type}

/-! ### Monad laws -/

@[simp] theorem pure_def (a : α) : (Pure.pure a : Comp Q R α) = pure a := rfl
@[simp] theorem pure_bind' (a : α) (f : α → Comp Q R β) : pure a >>= f = f a := rfl
@[simp] theorem query_bind (q : Q) (k : R q → Comp Q R α) (f : α → Comp Q R β) :
    query q k >>= f = query q fun r => k r >>= f := rfl
@[simp] theorem sample_bind (p : PMF γ) (k : γ → Comp Q R α) (f : α → Comp Q R β) :
    sample p k >>= f = sample p fun r => k r >>= f := rfl
theorem map_def (f : α → β) (c : Comp Q R α) : f <$> c = c >>= fun a => pure (f a) := rfl

@[simp] theorem bind_pure' (c : Comp Q R α) : c >>= pure = c := by
  induction c with
  | pure a => rfl
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

theorem bind_assoc' (c : Comp Q R α) (f : α → Comp Q R β) (g : β → Comp Q R γ) :
    c >>= f >>= g = c >>= fun a => f a >>= g := by
  induction c with
  | pure a => rfl
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

instance : LawfulMonad (Comp Q R) := LawfulMonad.mk' _
  (id_map := fun c => bind_pure' c) (pure_bind := fun _ _ => rfl) (bind_assoc := bind_assoc')

theorem ask_bind (q : Q) (k : R q → Comp Q R α) : ask q >>= k = query q k := rfl
/-! ### `run` -/
section run
variable (h : ∀ q, σ → PMF (R q × σ))

@[simp] theorem run_pure (a : α) (s : σ) : (pure a : Comp Q R α).run h s = PMF.pure (a, s) := rfl
@[simp] theorem run_query (q : Q) (k : R q → Comp Q R α) (s : σ) :
    (query q k).run h s = (h q s).bind fun o => (k o.1).run h o.2 := rfl
@[simp] theorem run_sample (p : PMF β) (k : β → Comp Q R α) (s : σ) :
    (sample p k).run h s = p.bind fun b => (k b).run h s := rfl
@[simp] theorem run_ask (q : Q) (s : σ) : (ask q).run h s = h q s := by simp [ask]
@[simp] theorem run_coin (p : PMF α) (s : σ) :
    (coin p : Comp Q R α).run h s = p.map fun a => (a, s) := rfl

@[simp] theorem run_bind (c : Comp Q R α) (f : α → Comp Q R β) (s : σ) :
    (c >>= f).run h s = (c.run h s).bind fun o => (f o.1).run h o.2 := by
  induction c generalizing s with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

@[simp] theorem run_map (f : α → β) (c : Comp Q R α) (s : σ) :
    (f <$> c).run h s = (c.run h s).map fun o => (f o.1, o.2) := by
  rw [map_def, run_bind]; rfl

/-- A property of the first state that each query preserves holds at the end. -/
theorem run_inv (I : σ → Prop) (hI : ∀ q s, I s → ∀ o ∈ (h q s).support, I o.2)
    (c : Comp Q R α) (s : σ) (hs : I s) : ∀ o ∈ (c.run h s).support, I o.2 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact hs
  | query q k ih =>
    intro o ho
    simp only [run_query, mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    exact ih _ _ (hI q s hs a ha) o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, mem_support_bind_iff] at ho
    obtain ⟨a, -, ho⟩ := ho
    exact ih _ _ hs o ho
end run

/-! ### `sim` and `subst` -/
section sim
variable (h : ∀ q, σ → Comp Q' R' (R q × σ)) (g : ∀ q, Comp Q' R' (R q))

@[simp] theorem sim_pure (a : α) (s : σ) : (pure a : Comp Q R α).sim h s = pure (a, s) := rfl
@[simp] theorem sim_query (q : Q) (k : R q → Comp Q R α) (s : σ) :
    (query q k).sim h s = h q s >>= fun o => (k o.1).sim h o.2 := rfl
@[simp] theorem sim_sample (p : PMF β) (k : β → Comp Q R α) (s : σ) :
    (sample p k).sim h s = sample p fun b => (k b).sim h s := rfl
@[simp] theorem sim_ask (q : Q) (s : σ) : (ask q).sim h s = h q s := by
  simp [ask]
@[simp] theorem sim_coin (p : PMF α) (s : σ) :
    (coin p : Comp Q R α).sim h s = (fun a => (a, s)) <$> coin p := rfl

@[simp] theorem sim_bind (c : Comp Q R α) (f : α → Comp Q R β) (s : σ) :
    (c >>= f).sim h s = c.sim h s >>= fun o => (f o.1).sim h o.2 := by
  induction c generalizing s with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

@[simp] theorem sim_map (f : α → β) (c : Comp Q R α) (s : σ) :
    (f <$> c).sim h s = (fun o => (f o.1, o.2)) <$> c.sim h s := by
  rw [map_def, sim_bind]; rfl

@[simp] theorem subst_pure (a : α) : (pure a : Comp Q R α).subst g = pure a := rfl
@[simp] theorem subst_query (q : Q) (k : R q → Comp Q R α) :
    (query q k).subst g = g q >>= fun r => (k r).subst g := rfl
@[simp] theorem subst_sample (p : PMF β) (k : β → Comp Q R α) :
    (sample p k).subst g = sample p fun b => (k b).subst g := rfl
@[simp] theorem subst_ask (q : Q) : (ask q).subst g = g q := by simp [ask]
@[simp] theorem subst_coin (p : PMF α) : (coin p : Comp Q R α).subst g = coin p := rfl

@[simp] theorem subst_bind (c : Comp Q R α) (f : α → Comp Q R β) :
    (c >>= f).subst g = c.subst g >>= fun a => (f a).subst g := by
  induction c with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

@[simp] theorem subst_map (f : α → β) (c : Comp Q R α) :
    (f <$> c).subst g = f <$> c.subst g := by
  rw [map_def, subst_bind]; rfl

theorem subst_ask_id (c : Comp Q R α) : c.subst ask = c := by
  induction c with
  | pure a => simp
  | query q k ih => simp [ih, ask_bind]
  | sample p k ih => simp [ih]

theorem subst_subst (g' : ∀ q, Comp Q'' R'' (R' q)) (c : Comp Q R α) :
    (c.subst g).subst g' = c.subst fun q => (g q).subst g' := by
  induction c with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

theorem sim_subst (h' : ∀ q, τ → Comp Q'' R'' (R' q × τ)) (c : Comp Q R α) (t : τ) :
    (c.subst g).sim h' t = c.sim (fun q t => (g q).sim h' t) t := by
  induction c generalizing t with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

theorem subst_sim (g' : ∀ q, Comp Q'' R'' (R' q)) (c : Comp Q R α) (s : σ) :
    (c.sim h s).subst g' = c.sim (fun q s => (h q s).subst g') s := by
  induction c generalizing s with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

theorem run_subst (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q R α) (t : τ) :
    (c.subst g).run h' t = c.run (fun q t => (g q).run h' t) t := by
  induction c generalizing t with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

/-- The handler that results from running `h` against `h'`. -/
noncomputable def compose (h : ∀ q, σ → Comp Q' R' (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ))
    (q : Q) (s : σ × τ) : PMF (R q × σ × τ) :=
  ((h q s.1).run h' s.2).map fun o => (o.1.1, o.1.2, o.2)

theorem run_sim (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q R α) (s : σ) (t : τ) :
    (c.sim h s).run h' t = (c.run (compose h h') (s, t)).map fun o => ((o.1, o.2.1), o.2.2) := by
  induction c generalizing s t with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simp [ih, compose, PMF.map_bind, PMF.bind_map, Function.comp_def]
  | sample p k ih => simp [ih, PMF.map_bind]

theorem sim_sim (h' : ∀ q, τ → Comp Q'' R'' (R' q × τ)) (c : Comp Q R α) (s : σ) (t : τ) :
    (c.sim h s).sim h' t = (fun o => ((o.1, o.2.1), o.2.2)) <$>
      c.sim (fun q (s : σ × τ) => (fun o => (o.1.1, o.1.2, o.2)) <$> (h q s.1).sim h' s.2) (s, t) := by
  induction c generalizing s t with
  | pure a => rfl
  | query q k ih => simp [ih]
  | sample p k ih => simp only [sim_sample, ih]; rfl
end sim

/-! ### `eval` -/
section eval
variable (H : ∀ q, R q)
@[simp] theorem eval_pure (a : α) : (pure a : Comp Q R α).eval H = PMF.pure a := rfl
@[simp] theorem eval_query (q : Q) (k : R q → Comp Q R α) :
    (query q k).eval H = (k (H q)).eval H := rfl
@[simp] theorem eval_sample (p : PMF β) (k : β → Comp Q R α) :
    (sample p k).eval H = p.bind fun b => (k b).eval H := rfl
@[simp] theorem eval_ask (q : Q) : (ask q).eval H = PMF.pure (H q) := rfl
@[simp] theorem eval_coin (p : PMF α) : (coin p : Comp Q R α).eval H = p := by simp [coin]

@[simp] theorem eval_bind (c : Comp Q R α) (f : α → Comp Q R β) :
    (c >>= f).eval H = (c.eval H).bind fun a => (f a).eval H := by
  induction c with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

@[simp] theorem eval_map (f : α → β) (c : Comp Q R α) : (f <$> c).eval H = (c.eval H).map f := by
  rw [map_def, eval_bind]; rfl

theorem eval_eq_run (c : Comp Q R α) (s : σ) :
    c.run (fun q s => PMF.pure (H q, s)) s = (c.eval H).map fun a => (a, s) := by
  induction c with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih, PMF.map_bind]

theorem eval_sim (H' : ∀ q, R' q) (h : ∀ q, σ → Comp Q' R' (R q × σ)) (c : Comp Q R α) (s : σ) :
    (c.sim h s).eval H' = c.run (fun q s => (h q s).eval H') s := by
  induction c generalizing s with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

theorem eval_subst_of (H' : ∀ q, R' q) (g : ∀ q, Comp Q' R' (R q))
    (hg : ∀ q, (g q).eval H' = PMF.pure (H q)) (c : Comp Q R α) :
    (c.subst g).eval H' = c.eval H := by
  induction c with
  | pure a => simp
  | query q k ih => simp [ih, hg]
  | sample p k ih => simp [ih]

theorem Det.eval_pure {c : Comp Q R α} (hc : c.Det) : ∃ a, c.eval H = PMF.pure a := by
  induction hc with
  | pure a => exact ⟨a, rfl⟩
  | query q k _ ih => exact ih (H q)
end eval

theorem Det.bind {c : Comp Q R α} (hc : c.Det) {f : α → Comp Q R β} (hf : ∀ a, (f a).Det) :
    (c >>= f).Det := by
  induction hc with
  | pure a => exact hf a
  | query q k _ ih => exact Det.query _ _ ih

theorem Det.ask (q : Q) : (ask q : Comp Q R _).Det := Det.query _ _ fun _ => Det.pure _

theorem Det.map {c : Comp Q R α} (hc : c.Det) (f : α → β) : (f <$> c).Det :=
  hc.bind fun _ => Det.pure _

theorem Det.subst {c : Comp Q R α} (hc : c.Det) {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, (g q).Det) :
    (c.subst g).Det := by
  induction hc with
  | pure a => exact Det.pure a
  | query q k _ ih => exact (hg q).bind ih

/-! ### Costs -/
namespace Cost
variable {w : Q → ℕ} {w' : Q' → ℕ}

theorem mono {c : Comp Q R α} {n m : ℕ} (h : Cost w c n) (hnm : n ≤ m) : Cost w c m := by
  induction h generalizing m with
  | pure a n => exact Cost.pure a m
  | query q k n _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [add_assoc]; exact Cost.query _ _ _ fun r => ih r (Nat.le_add_right _ _)
  | sample p k n _ ih => exact Cost.sample _ _ _ fun b => ih b hnm

theorem query' {q : Q} {k : R q → Comp Q R α} {n m : ℕ} (h : ∀ r, Cost w (k r) n)
    (hm : w q + n ≤ m) : Cost w (Comp.query q k) m := (Cost.query q k n h).mono hm

theorem mono_weight {v : Q → ℕ} (hv : ∀ q, v q ≤ w q) {c : Comp Q R α} {n : ℕ} (h : Cost w c n) :
    Cost v c n := by
  induction h with
  | pure a n => exact Cost.pure a n
  | query q k n _ ih => exact query' ih (Nat.add_le_add_right (hv q) _)
  | sample p k n _ ih => exact Cost.sample _ _ _ ih

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} {n m : ℕ} (h : Cost w c n)
    (hf : ∀ a, Cost w (f a) m) : Cost w (c >>= f) (n + m) := by
  induction h with
  | pure a n => exact (hf a).mono (Nat.le_add_left _ _)
  | query q k n _ ih => exact query' ih (by omega)
  | sample p k n _ ih => exact Cost.sample _ _ _ ih

theorem bind' {c : Comp Q R α} {f : α → Comp Q R β} {n m k : ℕ} (h : Cost w c n)
    (hf : ∀ a, Cost w (f a) m) (hk : n + m ≤ k) : Cost w (c >>= f) k := (h.bind hf).mono hk

theorem map {c : Comp Q R α} {n : ℕ} (h : Cost w c n) (f : α → β) : Cost w (f <$> c) n :=
  h.bind (m := 0) fun _ => Cost.pure _ _

theorem ask (q : Q) : Cost w (ask q : Comp Q R _) (w q) :=
  query' (n := 0) (fun _ => Cost.pure _ _) le_rfl

theorem coin (p : PMF α) (n : ℕ) : Cost w (coin p : Comp Q R _) n :=
  Cost.sample _ _ _ fun _ => Cost.pure _ _

theorem zero (c : Comp Q R α) : Cost (fun _ => 0) c 0 := by
  induction c with
  | pure a => exact Cost.pure _ _
  | query q k ih => exact query' ih le_rfl
  | sample p k ih => exact Cost.sample _ _ _ ih

theorem of_query {q : Q} {k : R q → Comp Q R α} {n : ℕ} (h : Cost w (Comp.query q k) n) :
    w q ≤ n ∧ ∀ r, Cost w (k r) (n - w q) := by
  cases h with
  | query _ _ n h => exact ⟨Nat.le_add_right _ _, by simpa using h⟩

theorem of_sample {p : PMF β} {k : β → Comp Q R α} {n : ℕ} (h : Cost w (Comp.sample p k) n) :
    ∀ b, Cost w (k b) n := by
  cases h with
  | sample _ _ _ h => exact h

theorem add {v : Q → ℕ} {c : Comp Q R α} {n m : ℕ} (h : Cost w c n) (h' : Cost v c m) :
    Cost (fun q => w q + v q) c (n + m) := by
  induction h generalizing m with
  | pure a n => exact Cost.pure _ _
  | query q k n _ ih =>
    have := h'.of_query
    exact query' (fun r => ih r (this.2 r)) (by have := this.1; omega)
  | sample p k n _ ih => exact Cost.sample _ _ _ fun b => ih b (h'.of_sample b)

theorem smul (a : ℕ) {c : Comp Q R α} {n : ℕ} (h : Cost w c n) :
    Cost (fun q => a * w q) c (a * n) := by
  induction h with
  | pure a n => exact Cost.pure _ _
  | query q k n _ ih => exact query' ih (mul_add _ _ _).ge
  | sample p k n _ ih => exact Cost.sample _ _ _ ih

theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hh : ∀ q s, Cost w' (h q s) (w q))
    {c : Comp Q R α} {n : ℕ} (hc : Cost w c n) (s : σ) : Cost w' (c.sim h s) n := by
  induction hc generalizing s with
  | pure a n => exact Cost.pure _ _
  | query q k n _ ih => exact (hh q s).bind fun o => ih o.1 o.2
  | sample p k n _ ih => exact Cost.sample _ _ _ fun b => ih b s

theorem subst {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, Cost w' (g q) (w q))
    {c : Comp Q R α} {n : ℕ} (hc : Cost w c n) : Cost w' (c.subst g) n := by
  induction hc with
  | pure a n => exact Cost.pure _ _
  | query q k n _ ih => exact (hg q).bind ih
  | sample p k n _ ih => exact Cost.sample _ _ _ ih

end Cost
end Comp

/-! ### The lazy oracle -/
section ro
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α β : Type} (D : ∀ q, PMF (R q))
open Sylvanite.Comp

@[simp] theorem Log.get_nil (q : Q) : Log.get ([] : Log Q R) q = none := rfl
@[simp] theorem Log.get_cons_self (q : Q) (r : R q) (L : Log Q R) :
    Log.get (⟨q, r⟩ :: L) q = some r := List.dlookup_cons_eq _ _ _
theorem Log.get_cons_ne {q q' : Q} (h : q ≠ q') (r : R q') (L : Log Q R) :
    Log.get (⟨q', r⟩ :: L) q = L.get q := List.dlookup_cons_ne _ _ h
theorem Log.mem_of_get {L : Log Q R} {q : Q} {r : R q} (h : L.get q = some r) :
    (⟨q, r⟩ : Σ q, R q) ∈ L := List.of_mem_dlookup h
theorem Log.get_eq_none {L : Log Q R} {q : Q} : L.get q = none ↔ q ∉ L.keys :=
  List.dlookup_eq_none
theorem Log.get_of_mem {L : Log Q R} (hL : L.NodupKeys) {q : Q} {r : R q}
    (h : (⟨q, r⟩ : Σ q, R q) ∈ L) : L.get q = some r := List.mem_dlookup hL h

theorem ro_of_some {L : Log Q R} {q : Q} {r : R q} (h : L.get q = some r) :
    ro D q L = PMF.pure (r, L) := by simp [ro, h]
theorem ro_of_none {L : Log Q R} {q : Q} (h : L.get q = none) :
    ro D q L = (D q).map fun r => (r, ⟨q, r⟩ :: L) := by simp [ro, h]

theorem mem_support_ro {L : Log Q R} {q : Q} {o : R q × Log Q R} (ho : o ∈ (ro D q L).support) :
    (L.get q = some o.1 ∧ o.2 = L) ∨
      (L.get q = none ∧ o.1 ∈ (D q).support ∧ o.2 = ⟨q, o.1⟩ :: L) := by
  cases h : L.get q with
  | some r => rw [ro_of_some D h] at ho; simp at ho; subst ho; simp
  | none =>
    rw [ro_of_none D h, mem_support_map_iff] at ho
    obtain ⟨r, hr, rfl⟩ := ho; exact Or.inr ⟨rfl, hr, rfl⟩

/-- `L'` answers everything that `L` answers, in the same way. -/
def Log.Le (L L' : Log Q R) : Prop := ∀ q r, L.get q = some r → L'.get q = some r

theorem Log.Le.refl (L : Log Q R) : L.Le L := fun _ _ h => h
theorem Log.Le.trans {L L' L'' : Log Q R} (h : L.Le L') (h' : L'.Le L'') : L.Le L'' :=
  fun q r e => h' q r (h q r e)
theorem Log.Le.cons {L : Log Q R} {q : Q} (h : L.get q = none) (r : R q) :
    L.Le (⟨q, r⟩ :: L) := fun q' r' e => by
  rw [Log.get_cons_ne _ _ _, e]; rintro rfl; simp [h] at e
theorem ro_get {L : Log Q R} {q : Q} {o : R q × Log Q R} (ho : o ∈ (ro D q L).support) :
    o.2.get q = some o.1 := by
  rcases mem_support_ro D ho with ⟨h, e⟩ | ⟨-, -, e⟩ <;> rw [e]
  · exact h
  · simp
theorem ro_le {L : Log Q R} {q : Q} {o : R q × Log Q R} (ho : o ∈ (ro D q L).support) :
    L.Le o.2 := by
  rcases mem_support_ro D ho with ⟨h, e⟩ | ⟨h, -, e⟩ <;> rw [e]
  · exact .refl _
  · exact .cons h _
theorem run_ro_nodup (c : Comp Q R α) (L : Log Q R) (hL : L.NodupKeys) :
    ∀ o ∈ (c.run (ro D) L).support, o.2.NodupKeys :=
  run_inv _ (fun L : Log Q R => L.NodupKeys) (fun q L h o ho => by
    rcases mem_support_ro D ho with ⟨-, e⟩ | ⟨h', -, e⟩ <;> rw [e]
    · exact h
    · exact List.nodupKeys_cons.2 ⟨Log.get_eq_none.1 h', h⟩) c L hL

/-! ### Replaying on a table -/
namespace Log
@[simp] theorem evalLog_pure (L : Log Q R) (a : α) : L.evalLog (.pure a) = some a := rfl
@[simp] theorem evalLog_query (L : Log Q R) (q : Q) (k : R q → Comp Q R α) :
    L.evalLog (.query q k) = (L.get q).bind fun r => L.evalLog (k r) := rfl
@[simp] theorem evalLog_sample (L : Log Q R) (p : PMF β) (k : β → Comp Q R α) :
    L.evalLog (.sample p k) = none := rfl
end Log

end ro
end Sylvanite
