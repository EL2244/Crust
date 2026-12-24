import Fips204.ReadsOn.Proof.Tools
noncomputable section
namespace ReadsOn
open Common Function
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- The environment's host as code that leaves the oracles open. -/
def inside (h : (x : Q) → σ → PMF (R x × σ)) : (x : Q ⊕ Z) → σ → Prog Z V (Two R V x × σ)
  | .inl x, s => sample (h x s)
  | .inr z, s => (·, s) <$> call z
theorem law_inside (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (T s) :
    (lawWith h (p.serve (keeps ν) T) s).map (·.1.1) = (lazy ν (p.serve (inside h) s) T).map (·.1) := by
  induction p generalizing T s with
  | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : α × σ => r.1) (a, s)).symm
  | draw p k ih => exact (PMF.map_bind ..).trans ((congrArg _ (funext fun b => ih b T s)).trans (PMF.map_bind ..).symm)
  | ask x k ih =>
    rcases x with x | z
    · exact (PMF.map_bind ..).trans ((congrArg _ (funext fun r : R x × σ => ih r.1 T r.2)).trans (PMF.map_bind ..).symm)
    · show (lawWith h ((keeps ν (.inr z) T).bind _) s).map _ = (lazy ν (.ask z fun v => (k v).serve (inside h) s) T).map _
      simp only [keeps, lazy]
      cases T z with
      | some v => exact ih v T s
      | none => exact (PMF.map_bind ..).trans ((congrArg _ (funext fun v => ih v _ s)).trans (PMF.map_bind ..).symm)
/-- The whole game as a program on the oracles alone. -/
def opened (E : Env Q R) (p : Prog (Q ⊕ Z) (Two R V) α) : Prog Z V α := sample E.start >>= fun s => Prod.fst <$> p.serve (inside E.answer) s
theorem pr_opened (E : Env Q R) (p : Prog (Q ⊕ Z) (Two R V) Prop) : (Env.random ν).Pr (opened E p) = E.Pr (aside ν p) := by
  unfold Env.Pr opened aside
  rw [Env.law_sample_seq, Env.law_map]
  simp only [Env.law_map, Env.law_random, ← law_inside]
  simp only [Env.law, PMF.map_bind, PMF.map_comp]
  rfl
theorem until_inside {bad : (z : Z) → Set (V z)} {r : α → β → Prop} (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog (Q ⊕ Z) (Two R V) α} {p'}
    (u : Until (fun | .inl _ => ∅ | .inr z => bad z) r p p') (s) :
    Until bad r (Prod.fst <$> p.serve (inside h) s) (Prod.fst <$> p'.serve (inside h) s) := by
  induction u generalizing s with
  | ret e => exact .ret e
  | draw p _ ih => exact .draw p fun c => ih c s
  | ask z _ ih =>
    rcases z with x | z
    exacts [.draw _ fun c => ih c.1 id c.2, .ask z fun v hv => ih v hv s]
theorem calls_inside {c : Z → Bool} (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (hc : Law.Calls (Sum.elim (fun _ => false) c) p n) (s) : Law.Calls c (Prod.fst <$> p.serve (inside h) s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hc b hb) s
  | ask z k ih =>
    rcases z with x | z
    exacts [fun r _ => ih r.1 (hc.2 r.1) r.2, ⟨hc.1, fun v => ih v (hc.2 v) s⟩]
theorem within_hosted (E : Env Q R) (H : HashAt ν) {p : Prog (Q ⊕ Z) (Two R V) Prop} {n : ℕ}
    (hc : Law.Calls (Sum.elim (fun _ => false) H.isH) p n) : WithinHosted E H p (E.Pr (aside ν p) + n / 2 ^ 425) := fun p' u => by
  rw [← pr_opened, ← pr_opened]
  exact pr_le H (.draw _ (until_inside _ u)) (.inl fun s _ => calls_inside _ hc s)
theorem WithinHosted.mono {E : Env Q R} {H : HashAt ν} {p} {x y : ℝ} (h : WithinHosted E H p x) (e : x ≤ y) : WithinHosted E H p y :=
  fun p' u => (h p' u).trans e
/-- Private oracles add no call. -/
theorem calls_aside {c : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ} (hc : Law.Calls (Sum.elim c fun _ => false) p n) :
    Law.Calls c (aside ν p) n := by
  suffices ∀ T, Law.Calls c (p.serve (keeps ν) T) n from Law.calls_map.2 (this _)
  induction p generalizing n with
  | ret a => exact fun _ => trivial
  | draw p k ih => exact fun T b hb => ih b (hc b hb) T
  | ask z k ih =>
    intro T
    rcases z with x | z
    · exact ⟨hc.1, fun v => ih v (hc.2 v) T⟩
    · show Law.Calls c ((keeps ν (.inr z) T).bind _) n
      simp only [keeps]
      cases T z with
      | some v => exact ih v (hc.2 v) T
      | none => exact fun v _ => ih v (hc.2 v) _
end ReadsOn
