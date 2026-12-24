import Graupel.Adaptive.Keygen.Statement.Keyed
import Graupel.Keygen.Links.Proof.KeysTables
/-! # Tables under other names, and keys that are hidden until they are shown -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed
open Classical Function Common
open Graupel.Keygen.Links.Tables (pass pass_le Clash under_some under_none)
open Common.Channels (mean_lawWith_ret mean_lawWith_draw mean_lawWith_ask)
open scoped ENNReal
variable {Q Z Z' α σ κ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

/-! ## Tables -/
/-- A program that keeps the whole table itself. -/
theorem kept_eq {O τ : Type} {RO : O → Type} (g : (y : O) → τ → PMF (RO y × τ)) (p : Prog Z V α) (T : Tab V) (e : τ) :
    lawWith g ((p.via fun z => call (R := Two RO V) (Sum.inr z)).serve (keeps ν) T) e = (lawWith (ro ν) p T).map (·, e) := by
  rw [serve_via, lawWith_serve]
  have := lawWith_abs (h := ro ν) (h' := Common.under g fun x s => (call (R := Two RO V) (Sum.inr x)).serve (keeps ν) s) (·, e) (fun x T => by
    rw [Common.under, serve_call]
    cases m : T x
    · rw [ro_none ν m]; simp only [keeps, m, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · rw [ro_some ν m]; simp only [keeps, m, lawWith_pure, PMF.pure_map]) p T
  erw [← this, PMF.map_comp]
  rfl
/-- A table that is read through a map of its points. -/
theorem renamed (f : Z → Z') (φ : (z : Z) → V' (f z) → V z) (hφ : ∀ z, (ν' (f z)).map (φ z) = ν z) (p : Prog Z V Prop) :
    mean (lawWith (ro ν') (p.via fun z => .ask (f z) fun v => .ret (φ z v)) fun _ => none) (fun r => ind r.1) ≤
      mean (lawWith (ro ν) p fun _ => none) fun r => ind (r.1 ∨ Clash f r.2) := by
  let g : (x : Empty) → Unit → PMF (Nothing x × Unit) := fun e => e.elim
  have := pass_le (ν := ν) (ν' := ν') ⟨Unit, .pure (), g⟩ f φ hφ (p.via fun z => call (R := Two Nothing V) (Sum.inr z)) ()
  have e := kept_eq (ν := ν') g (p.via fun z => .ask (f z) fun v => .ret (φ z v)) (fun _ => none) ()
  have e' := kept_eq (ν := ν) g p (fun _ => none) ()
  rw [via_via] at e
  erw [aside, mean_lawWith_map, via_via, e, e', mean_map, mean_map] at this
  exact this
/-- The two parts of a joint table. -/
def halves (T : Tab (Two V V')) : Tab V' × Tab V := (fun z => T (.inr z), fun z => T (.inl z))
theorem ro_left (z : Z) (T : Tab (Two V V')) : (ro (laws ν ν') (.inl z) T).map (fun r => (r.1, halves r.2)) =
    (ro ν z (halves T).2).map fun r => (r.1, (halves T).1, r.2) := by
  cases m : T (.inl z)
  · rw [ro_none _ m, ro_none ν (show (halves T).2 z = none from m), PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => congrArg (v, ·) (@Keygen.Links.Tables.split_inl _ _ _ _ (fun _ _ => propDecidable _) T z (some v)))
  · rw [ro_some _ m, ro_some ν (show (halves T).2 z = some _ from m), PMF.pure_map, PMF.pure_map]
theorem ro_right (z : Z') (T : Tab (Two V V')) : (ro (laws ν ν') (.inr z) T).map (fun r => (r.1, halves r.2)) =
    (ro ν' z (halves T).1).map fun r => (r.1, r.2, (halves T).2) := by
  cases m : T (.inr z)
  · rw [ro_none _ m, ro_none ν' (show (halves T).1 z = none from m), PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => congrArg (v, ·) (@Keygen.Links.Tables.split_inr _ _ _ _ (fun _ _ => propDecidable _) T z (some v)))
  · rw [ro_some _ m, ro_some ν' (show (halves T).1 z = some _ from m), PMF.pure_map, PMF.pure_map]
theorem law_left (p : Prog Z V α) (T : Tab (Two V V')) :
    (lawWith (ro (laws ν ν')) (p.via fun z => call (R := Two V V') (.inl z)) T).map (fun r => (r.1, halves r.2)) =
      (lawWith (ro ν) p (halves T).2).map fun r => (r.1, (halves T).1, r.2) := by
  rw [lawWith_via]
  refine (lawWith_abs halves (h' := fun z u => (ro ν z u.2).map fun r => (r.1, u.1, r.2)) (fun z T => ?_) p T).trans ?_
  · rw [lawWith_call]; exact ro_left z T
  · exact (lawWith_abs (h := ro ν) (fun t => ((halves T).1, t)) (fun _ _ => rfl) p _).symm

/-! ## Calls and results along all paths -/
/-- All calls meet G and all results meet P. -/
def Keeps (G : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Keeps G P (k b)
  | .ask x k => G x ∧ ∀ r, Keeps G P (k r)
section
variable {G : Q → Prop} {β : Type} {P P' : α → Prop} {P'' : β → Prop} {p : Prog Q R α}
theorem Keeps.bind {f : α → Prog Q R β} (h : Keeps G P p) (hf : ∀ a, P a → Keeps G P'' (f a)) : Keeps G P'' (p >>= f) := by
  show Keeps G P'' (p.bind f)
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Keeps.map {f : α → β} (h : Keeps G P p) (hf : ∀ a, P a → P'' (f a)) : Keeps G P'' (f <$> p) := h.bind hf
theorem Keeps.mono (h : Keeps G P p) (e : ∀ a, P a → P' a) : Keeps G P' p := by simpa using h.map (f := id) e
theorem Keeps.ite {c : Prop} {_ : Decidable c} {q : Prog Q R α} (h : c → Keeps G P p) (h' : ¬ c → Keeps G P q) : Keeps G P (ite c p q) := by
  split_ifs with e; exacts [h e, h' e]
theorem Keeps.each : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, Keeps G (fun _ => True) (f i)) → Keeps G (fun _ => True) (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => (h 0).bind fun _ _ => (Keeps.each fun i => h i.succ).bind fun _ _ => trivial
theorem Keeps.via {Q' : Type} {R' : Q' → Type} {G' : Q' → Prop} {g : (x : Q) → Prog Q' R' (R x)} (h : Keeps G P p)
    (e : ∀ x, G x → Keeps G' (fun _ => True) (g x)) : Keeps G' P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (e x h.1).bind fun r _ => ih r (h.2 r)
theorem Keeps.serve {Q' : Type} {R' : Q' → Type} {G' : Q' → Prop} {I : σ → Prop} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Keeps G P p)
    (e : ∀ x s, G x → I s → Keeps G' (fun r => I r.2) (g x s)) {s : σ} (hs : I s) : Keeps G' (fun r => P r.1 ∧ I r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw l k ih => exact fun b => ih b (h b) hs
  | ask x k ih => exact (e x s h.1 hs).bind fun r m => ih r.1 (h.2 r.1) m
theorem keeps_all (p : Prog Q R α) : Keeps (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem keeps_leaves (h : Leaves P p) : Keeps (fun _ => True) P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem Keeps.and (h : Keeps G P p) {G' : Q → Prop} (h' : Keeps G' P' p) : Keeps G (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
end
/-- The points of the table meet G after a program whose calls meet G. -/
theorem Keeps.table {G : Z → Prop} {P : α → Prop} {p : Prog Z V α} (h : Keeps G P p) {T : Tab V} (hT : ∀ z, T z ≠ none → G z) :
    ∀ r ∈ (lawWith (ro ν) p T).support, P r.1 ∧ ∀ z, r.2 z ≠ none → G z := by
  induction p generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨h, hT⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) hT r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih y.1 (h.2 _) (fun z m => ?_) r hb
    rw [(mem_ro ν hy).1] at m
    by_cases e : z = x
    · exact e ▸ h.1
    · rw [update_of_ne e] at m; exact hT z m

/-! ## Hidden keys -/
variable (H : κ → (x : Q) → σ → PMF (R x × σ)) (hit : κ → Q → σ → Prop)
/-- The chance that some call hits. -/
def hits (K : κ) : Prog Q R α → σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw l k, s => mean l fun b => hits K (k b) s
  | .ask x k, s => ind (hit K x s) + mean (H K x s) fun r => hits K (k r.1) r.2
variable {H hit}
theorem broken_le {K : κ} {I : σ → Prop} (step : ∀ x s, I s → ¬ hit K x s → ∀ r ∈ (H K x s).support, I r.2) (p : Prog Q R α) {s : σ}
    (hs : I s) : mean (lawWith (H K) p s) (fun r => ind (¬ I r.2)) ≤ hits H hit K p s := by
  induction p generalizing s with
  | ret a => rw [mean_lawWith_ret, ind_neg (not_not.2 hs)]; exact zero_le
  | draw l k ih => rw [mean_lawWith_draw]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    rw [mean_lawWith_ask, hits]
    by_cases e : hit K x s
    · rw [ind_pos e]; exact (mean_le_one _ fun _ => mean_ind_le_one ..).trans le_self_add
    · exact le_add_left (mean_mono _ fun r hr => ih r.1 (step x s hs e r hr))
/-- Let mix s K K' take the keys that are open at s from K and the others from K'. If answers read open keys alone, a marked call hits a
hidden key with chance ε at most and no other call hits, then n marked calls hit with chance n ε at most. -/
theorem hits_le {μ : PMF κ} {mix : σ → κ → κ → κ} {o : Q → Bool} {ε : ℝ≥0∞}
    (remix : ∀ s (φ : κ → ℝ≥0∞), mean μ φ = mean μ fun K => mean μ fun K' => φ (mix s K K'))
    (rare : ∀ x s K, mean μ (fun K' => ind (hit (mix s K K') x s)) ≤ (o x).toNat * ε)
    (reads : ∀ x s, ∃ (β : Type) (ρ : κ → PMF β) (next : β → σ) (ans : κ → β → R x),
      (∀ K, H K x s = (ρ K).map fun b => (ans K b, next b)) ∧ (∀ K K', ρ (mix s K K') = ρ K) ∧
      (∀ b K K', ans (mix (next b) K K') b = ans K b) ∧
      ∀ K, ∀ b ∈ (ρ K).support, ∀ K' K'', mix s K (mix (next b) K' K'') = mix (next b) (mix s K K') K'')
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) (s : σ) (K : κ) : mean μ (fun K' => hits H hit (mix s K K') p s) ≤ n * ε := by
  induction p generalizing n s K with
  | ret a => simp only [hits, mean_const]; exact zero_le
  | draw l k ih => simp only [hits]; rw [mean_comm]; exact mean_le _ fun b hb => ih b (hp b hb) s K
  | ask x k ih =>
    obtain ⟨β, ρ, next, ans, law, same, known, nested⟩ := reads x s
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp.1
    simp only [hits, law, same, mean_map, mean_add]
    rw [Nat.cast_add, add_mul]
    refine add_le_add (rare x s K) ?_
    rw [mean_comm]
    refine mean_le _ fun b hb => ?_
    rw [remix (next b)]
    refine mean_le _ fun K' _ => ?_
    simp only [nested K b hb, known]
    exact ih _ (by simpa using hp.2 _) _ _
end Graupel.Adaptive.Keygen.Keyed
