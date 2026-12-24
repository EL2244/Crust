import HelpersCores.Wire.Statement.Layer
import Common.Channels.Proof.Pads
/-! # Families of hosts, and the streams of one row -/
set_option linter.unusedSectionVars false
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.Channels
open scoped ENNReal

section Family
variable {ι Q σ σ₀ σ₁ α : Type} {R : Q → Type}
/-- A bound for each instance in any context holds for all instances side by side. -/
theorem family_le {h₀ : ι → (x : Q) → σ₀ → PMF (R x × σ₀)} {h₁ : ι → (x : Q) → σ₁ → PMF (R x × σ₁)} {s₀ : σ₀} {s₁ : σ₁}
    (one : ∀ i A, win (h₀ i) A s₀ ≤ win (h₁ i) A s₁) (A : Prog (ι × Q) (fun x => R x.2) Prop) :
    win (family h₀) A (fun _ => s₀) ≤ win (family h₁) A fun _ => s₁ := by
  let H (x : Q) : ι × (σ₀ ⊕ σ₁) → PMF (R x × ι × (σ₀ ⊕ σ₁))
    | (i, .inl s) => (h₀ i x s).map fun r => (r.1, i, .inl r.2)
    | (i, .inr s) => (h₁ i x s).map fun r => (r.1, i, .inr r.2)
  have side {τ : Type} (h : ι → (x : Q) → τ → PMF (R x × τ)) (e : τ → σ₀ ⊕ σ₁) (he : ∀ i x s, H x (i, e s) = (h i x s).map fun r => (r.1, i, e r.2))
      (s : ι → τ) : win (family h) A s = win (par H) A fun i => (i, e (s i)) := by
    rw [win, win, ← lawWith_abs (h := family h) (h' := par H) (fun s i => (i, e (s i))) (fun x s => ?_) A s, mean_map]
    simp only [family, par, he, PMF.map_comp, comp_def]
    exact congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (funext fun i => apply_update (fun i t => (i, e t)) s x.1 r.2 i))
  rw [side h₀ .inl (fun _ _ _ => rfl), side h₁ .inr fun _ _ _ => rfl]
  have := par_switch H (fun i => (i, .inl s₀)) (fun i => (i, .inr s₁)) (fun _ => 0) 0 0 (fun _ _ _ => .inr rfl) (fun i A s n _ _ => by
    rw [win_alone H i call (h₀ i) (fun a => (i, .inl a)) (fun x a => by rw [lawWith_call]),
      win_alone H i call (h₁ i) (fun a => (i, .inr a)) (fun x a => by rw [lawWith_call]), add_zero]
    exact one i _) A le_rfl (spent_zero A)
  simpa using this
theorem win_serve {Q' τ : Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (P : Prog Q R Prop) (s : σ) (t : τ) :
    win g (Prod.fst <$> P.serve k s) t = win (under g k) P (s, t) := by rw [win, win, mean_lawWith_map, mean_lawWith_serve]
theorem win_abs {τ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {I : σ → Prop}
    (e : ∀ x s, I s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (keeps : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2)
    (P : Prog Q R Prop) {s : σ} (hs : I s) : win h P s = win h' P (abs s) := by
  induction P generalizing s with
  | ret a => rw [win_ret, win_ret]
  | draw l k ih => simp only [win_draw, ih _ hs]
  | ask x k ih => rw [win_ask, win_ask, ← e x s hs, mean_map]; exact mean_congr _ fun r hr => ih r.1 (keeps x s hs r hr)
end Family

variable {Id U : Type} [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U]
open Shape (Last others)
theorem resample (k : Id) (F : (Id → U) → ℝ≥0∞) : mean (unif (Id → U)) F = mean (unif U) fun v => mean (unif (Id → U)) fun u => F (update u k v) := by
  let e : U × (Id → U) ≃ U × (Id → U) := ⟨fun p => (p.2 k, update p.2 k p.1), fun p => (p.2 k, update p.2 k p.1), fun p => by simp, fun p => by simp⟩
  refine .symm ((mean_unif_prod fun p : U × (Id → U) => F (e p).2).symm.trans ?_)
  rw [mean_unif_equiv e fun p => F p.2, mean_unif_prod]
  dsimp only
  exact mean_const _ _

/-- The calls on the streams of a row. -/
inductive Turn (Id : Type) | touch | total | part (j : Id)
variable (H : Finset Id)
def Turn.read (ω : Id → U) : Turn Id → U | .touch => 0 | .total => ∑ j ∈ H, ω j | .part j => if j ∈ H then ω j else 0
/-- All streams are drawn at the first call. -/
def rowReal (x : Turn Id) (T : Option (Id → U)) : PMF (U × Option (Id → U)) :=
  T.elim ((unif (Id → U)).map fun ω => (x.read H ω, some ω)) fun ω => .pure (x.read H ω, T)
/-- The sum, drawn at its first use. -/
def sumOf (s : Option U) : PMF U := s.elim (unif U) .pure
/-- Parts are uniform, but for the last one, which makes up the sum. -/
def rowMid : Turn Id → Option U × (Id → Option U) → PMF (U × Option U × (Id → Option U))
  | .touch, c => .pure (0, c)
  | .total, c => (sumOf c.1).map fun v => (v, some v, c.2)
  | .part j, c => if j ∉ H ∨ c.2 j ≠ none then .pure ((c.2 j).getD 0, c) else
      if Last c.2 H j then (sumOf c.1).map fun v => (v - others c.2 H j, some v, update c.2 j (some (v - others c.2 H j)))
      else (unif U).map fun o => (o, c.1, update c.2 j (some o))

variable {H}
def pin (p : Id → Option U) (u : Id → U) (k : Id) : U := (p k).getD (u k)
theorem pin_free {p : Id → Option U} {i : Id} (h : p i = none) (u : Id → U) (v : U) : pin p (update u i v) = update (pin p u) i v := by
  funext k; by_cases e : k = i <;> simp [pin, e, h]
theorem pin_put (p : Id → Option U) (i : Id) (u : Id → U) (v : U) : pin (update p i (some v)) u = update (pin p u) i v := by
  funext k; by_cases e : k = i <;> simp [pin, e]
variable (H) in
def closeTo (v : U) (j : Id) (w : Id → U) : Id → U := update w j (v - ∑ k ∈ H.erase j, w k)
theorem closeTo_self (v : U) (j : Id) (w : Id → U) (m : U) : closeTo H v j (update w j m) = closeTo H v j w := by
  rw [closeTo, closeTo, update_idem, sum_update_of_notMem (notMem_erase j H)]
theorem closeTo_indep {p : Id → Option U} {i j : Id} (hi : i ∈ H) (hj : j ∈ H) (pi : p i = none) (pj : p j = none) (v : U) (F : (Id → U) → ℝ≥0∞) :
    mean (unif _) (fun u => F (closeTo H v j (pin p u))) = mean (unif _) fun u => F (closeTo H v i (pin p u)) := by
  by_cases ne : i = j
  · rw [ne]
  have swap (w : Id → U) (m : U) : closeTo H v j (update w i m) = closeTo H v i (update w j (v - ∑ k ∈ (H.erase j).erase i, w k - m)) := by
    rw [closeTo, closeTo, update_comm ne, sum_update_of_mem (mem_erase.2 ⟨ne, hi⟩), sum_update_of_mem (mem_erase.2 ⟨Ne.symm ne, hj⟩),
      sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_right_comm (a := i)]
    congr 1
    · congr 1; abel
    · abel
  rw [resample i, resample j fun u => F (closeTo H v i (pin p u)), mean_comm, mean_comm (unif U)]
  refine mean_congr _ fun u _ => ?_
  simp only [pin_free pi, pin_free pj, swap]
  exact mean_unif_equiv (Equiv.subLeft _) fun m => F (closeTo H v i (update (pin p u) j m))
variable (H) in
/-- The streams behind a state. -/
def behind (c : Option U × (Id → Option U)) : PMF (Option (Id → U)) := (unif (Id → U)).map fun u =>
  some (c.1.elim (pin c.2 u) fun v => if h : ∃ j ∈ H, c.2 j = none then closeTo H v h.choose (pin c.2 u) else pin c.2 u)
theorem mean_behind {v : U} {p : Id → Option U} {j : Id} (hj : j ∈ H) (h : p j = none) (F) :
    mean (behind H (some v, p)) F = mean (unif _) fun u => F (some (closeTo H v j (pin p u))) := by
  have ex : ∃ j ∈ H, p j = none := ⟨j, hj, h⟩
  simp only [behind, mean_map, Option.elim_some, dif_pos ex]
  exact closeTo_indep hj ex.choose_spec.1 h ex.choose_spec.2 v fun z => F (some z)
theorem others_eq {p : Id → Option U} {j : Id} (h : Last p H j) (u : Id → U) : ∑ k ∈ H.erase j, pin p u k = others p H j :=
  sum_congr rfl fun k hk => by obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (h k hk); simp [pin, e]

theorem real_start (A : Prog (Turn Id) (fun _ => U) Prop) : win (rowReal H) A none = mean (unif (Id → U)) fun ω => win (rowReal H) A (some ω) := by
  induction A with
  | ret a => simp only [win_ret, mean_const]
  | draw l k ih => simp only [win_draw, ih]; exact mean_comm ..
  | ask x k _ => simp only [win_ask, rowReal, Option.elim, mean_map, mean_pure]
theorem row_le (ne : H.Nonempty) (A : Prog (Turn Id) (fun _ => U) Prop) : win (rowReal H) A none ≤ win (rowMid H) A (none, fun _ => none) := by
  let I (c : Option U × (Id → Option U)) := (∀ k, c.2 k ≠ none → k ∈ H) ∧ ((∀ k ∈ H, c.2 k ≠ none) → c.1 = some (∑ k ∈ H, (c.2 k).getD 0))
  refine le_of_eq ((real_start A).trans (Eq.trans ?_ (kernel_eq (rowReal H) (rowMid H) (behind H) I (fun x c hc => ?_) A ind
    ⟨fun _ h => absurd rfl h, fun h => absurd rfl (h _ ne.choose_spec)⟩)))
  · rw [behind, mean_map]; rfl
  obtain ⟨s, p⟩ := c
  have full (m : U) {j} (hj : j ∈ H) (last : Last p H j) : ¬ ∃ k ∈ H, update p j (some m) k = none := fun ⟨k, hk, e⟩ => by
    by_cases z : k = j
    · simp [z] at e
    · exact last k (mem_erase.2 ⟨z, hk⟩) (by rwa [update_of_ne z] at e)
  have inside (j m) (hj : j ∈ H) (k) (e : update p j (some m) k ≠ none) : k ∈ H := by
    by_cases z : k = j
    exacts [z ▸ hj, hc.1 k (by rwa [update_of_ne z] at e)]
  cases x with
  | touch => exact ⟨fun F => by simp only [behind, mean_map, rowReal, rowMid, Option.elim_some, mean_pure, Turn.read], by simpa [rowMid] using hc⟩
  | total =>
    refine ⟨fun F => ?_, fun r hr => ?_⟩
    swap
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine ⟨hc.1, fun all => ?_⟩
      have := hc.2 all
      simp only [show s = _ from this, sumOf, Option.elim_some, PMF.mem_support_pure_iff] at hv
      rw [hv]
    by_cases ex : ∃ j ∈ H, p j = none
    · obtain ⟨j, hj, h⟩ := ex
      have sum (v) (w : Id → U) : ∑ k ∈ H, closeTo H v j w k = v := by
        rw [closeTo, sum_update_of_mem hj, sdiff_singleton_eq_erase, sub_add_cancel]
      cases s with
      | some v => simp only [rowMid, sumOf, Option.elim_some, mean_map, mean_pure, mean_behind hj h, rowReal, Turn.read, sum]
      | none =>
        simp only [rowMid, sumOf, Option.elim_none, mean_map, mean_behind hj h]
        simp only [behind, mean_map, Option.elim_none, rowReal, Option.elim_some, mean_pure, Turn.read]
        rw [resample j, mean_comm, mean_comm (unif U)]
        refine mean_congr _ fun u _ => ?_
        rw [← mean_unif_equiv (Equiv.subRight (∑ k ∈ H.erase j, pin p u k))]
        refine mean_congr _ fun v _ => ?_
        rw [pin_free h, Equiv.subRight_apply, ← closeTo, sum]
    · have all (k) (hk : k ∈ H) : p k ≠ none := fun e => ex ⟨k, hk, e⟩
      obtain rfl : s = some (∑ k ∈ H, (p k).getD 0) := hc.2 all
      simp only [rowMid, sumOf, Option.elim_some, mean_map, mean_pure, behind, dif_neg ex, rowReal, Turn.read]
      refine mean_congr _ fun u _ => congrArg (fun m => F (m, _)) (sum_congr rfl fun k hk => ?_)
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (all k hk); simp [pin, e]
  | part j =>
    simp only [rowMid]
    split_ifs with c last
    · refine ⟨fun F => ?_, by simpa using hc⟩
      simp only [mean_pure, behind, mean_map, rowReal, Option.elim_some, Turn.read]
      refine mean_congr _ fun u _ => congrArg (fun m => F (m, _)) ?_
      cases e : p j with
      | none => simp [c.resolve_right (by simp [e])]
      | some m =>
        rw [if_pos (hc.1 j (by simp [e]))]
        cases s with
        | none => simp [pin, e]
        | some v =>
          simp only [Option.elim_some]; split_ifs with ex
          · rw [closeTo, update_of_ne fun z => by simpa [← z, e] using ex.choose_spec.2]; simp [pin, e]
          · simp [pin, e]
    all_goals
      obtain ⟨hj, h⟩ : j ∈ H ∧ p j = none := by simpa using c
    · refine ⟨fun F => ?_, fun r hr => ?_⟩
      · cases s with
        | some v =>
          simp only [sumOf, Option.elim_some, mean_map, mean_pure, mean_behind hj h, rowReal, Turn.read, if_pos hj]
          simp only [behind, mean_map, Option.elim_some, dif_neg (full _ hj last), pin_put, closeTo, update_self, others_eq last]
        | none =>
          simp only [sumOf, Option.elim_none, mean_map, behind, Option.elim_some, dif_neg (full _ hj last), pin_put, rowReal, mean_pure, Turn.read, if_pos hj]
          rw [resample j, ← mean_unif_equiv (Equiv.subRight (others p H j))]
          simp only [pin_free h, update_self, Equiv.subRight_apply]
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        refine ⟨inside j _ hj, fun _ => congrArg some ?_⟩
        dsimp only
        rw [← add_sum_erase _ _ hj, sum_congr rfl fun k hk => show (update p j _ k).getD 0 = (p k).getD 0 by rw [update_of_ne (mem_erase.1 hk).1]]
        simp [others]
    · obtain ⟨i, hi, hn⟩ : ∃ i ∈ H.erase j, p i = none := by simpa [Last, and_assoc] using last
      obtain ⟨ne', hi⟩ := mem_erase.1 hi
      refine ⟨fun F => ?_, fun r hr => ?_⟩
      · cases s with
        | some v =>
          rw [mean_behind hi hn, resample j, mean_map]
          refine mean_congr _ fun m _ => ?_
          rw [mean_behind (p := update p j (some m)) hi (by rwa [update_of_ne ne'])]
          simp only [pin_free h, pin_put, rowReal, Option.elim_some, mean_pure, Turn.read, if_pos hj, closeTo, update_of_ne ne'.symm, update_self]
        | none =>
          simp only [mean_map, behind, Option.elim_none, pin_put, rowReal, Option.elim_some, mean_pure, Turn.read, if_pos hj]
          rw [resample j]
          simp only [pin_free h, update_self]
      · obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact ⟨inside j _ hj, fun all => absurd ((update_of_ne ne' ..).trans hn) (all i hi)⟩
end HelpersCores.Wire
