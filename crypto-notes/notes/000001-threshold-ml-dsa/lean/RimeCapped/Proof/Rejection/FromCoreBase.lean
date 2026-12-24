import RimeCapped.Proof.Rejection.Claims
import Common.Tools.Encoding
/-! # Matching states of the core and of the signer's engine -/
noncomputable section
namespace RimeCapped.Reject.OfCore
open Classical Finset Function Common Row
open scoped ENNReal

/-- Two hosts that give equal replies on matching states, until the second is lost. A lost run counts as won. -/
theorem below_until {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Match : σ → τ → Prop} {Lost : τ → Prop} (stays : ∀ x t, Lost t → ∀ r ∈ (h' x t).support, Lost r.2)
    (step : ∀ x s t, Match s t → Coupled (fun r r' => Lost r'.2 ∨ r.1 = r'.1 ∧ Match r.2 r'.2) 1 0 (h x s) (h' x t))
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (le : ∀ r, φ r ≤ 1) (won : ∀ r, Lost r.2 → 1 ≤ φ' r)
    (fin : ∀ a s t, Match s t → φ (a, s) ≤ φ' (a, t)) (p : Prog Q R α) :
    ∀ s t, Match s t → mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' := by
  induction p with
  | ret a => intro s t m; simpa [lawWith] using fin a s t m
  | draw l k ih => intro s t m; simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b s t m
  | ask x k ih =>
    intro s t m
    simp only [lawWith, mean_bind]
    refine (step x s t m _ _ (fun r => mean_le_one _ le) ?_).trans (by rw [one_mul, add_zero])
    rintro ⟨a, s'⟩ ⟨a', t'⟩ (l | ⟨e, m'⟩)
    · exact (mean_le_one _ le).trans (le_mean _ fun r hr => won r (lawWith_inv stays _ l r hr))
    · obtain rfl : a = a' := e
      exact ih a s' t' m'

variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair}
theorem aimAt_lost {t : Shared ρ} (l : t.lost) (v aim e I k r o) : (aimAt A g x t v aim e I k r o).1.lost := by
  unfold aimAt
  rcases aim.filter _ with _ | aim
  · exact l
  · simp only [Option.elim]
    split_ifs
    exacts [.inl trivial, .inr trivial, l]
/-- A lost game stays lost. -/
theorem step_lost (E : Engine ρ) (c : Core.Call ρ) {t : Shared ρ} (l : t.lost) (u) : ∀ r ∈ (step κ A g x E c t u).support, r.2.1.lost := by
  have P {β : Type} {r v : β × Shared ρ × Option (Rec ρ × E.H)} (hv : v.2.1.lost) (hr : r ∈ (PMF.pure v).support) : r.2.1.lost :=
    (PMF.mem_support_pure_iff ..).1 hr ▸ hv
  have M {β γ : Type} {r : β × Shared ρ × Option (Rec ρ × E.H)} {p : PMF γ} {f} (hv : ∀ b, (f b).2.1.lost) (hr : r ∈ (p.map f).support) :
      r.2.1.lost := by obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hv b
  intro r hr
  cases c with
  | hash y => exact M (fun _ => l) hr
  | deal rest => exact P (by split_ifs <;> exact l) hr
  | books => exact P l hr
  | slot => exact P (by dsimp only; split_ifs <;> exact l) hr
  | close ℓ => exact P l hr
  | draw ℓ base =>
    rw [step] at hr
    split_ifs at hr
    · obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact M (fun _ => l) hb
    · exact P l hr
  | refine j e =>
    unfold step at hr
    dsimp only at hr
    split at hr
    · rename_i base keys lo h
      rcases hp : places A (lo + base) keys e with _ | I <;> rw [hp] at hr
      exacts [P l hr, M (fun _ => l) hr]
    · exact P l hr
  | reveal j aim =>
    unfold step at hr
    dsimp only at hr
    split at hr
    exacts [M (fun _ => l) hr, M (fun _ => l) hr, M (fun _ => aimAt_lost l ..) hr, P l hr]
  | flag j =>
    unfold step at hr
    dsimp only at hr
    split at hr
    · split_ifs at hr
      exacts [M (fun _ => l) hr, P l hr]
    · exact P l hr
  | release j =>
    unfold step at hr
    dsimp only at hr
    split at hr
    · split_ifs at hr
      exacts [M (fun _ => l) hr, P l hr]
    · exact P l hr
theorem host_lost (E : Engine ρ) (c : Core.Call ρ) (s) (l : s.1.lost) : ∀ r ∈ (host κ A g x E c s).support, r.2.1.lost := by
  intro r hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact step_lost E c l _ v hv

/-- An attempt of the core and its record. -/
inductive Same (A : Mat) : Option (Core.Attempt ρ) → Option (Rec ρ × Pair × Vec 6 ℤ) → Prop
  | none : Same A none none
  | done ℓ b ks y : Same A (some ⟨ℓ, b, ks, y, .done⟩) none
  | drawn ℓ b ks y r : Same A (some ⟨ℓ, b, ks, y, .drawn⟩) (some (⟨ℓ, b, ks, low (index (image A y)), .drawn⟩, y, r))
  | dropped ℓ b ks y l I r : Same A (some ⟨ℓ, b, ks, y, .dropped⟩) (some (⟨ℓ, b, ks, l, .dropped I⟩, y, r))
  | kept ℓ b ks y l e I r : Same A (some ⟨ℓ, b, ks, y, .kept e I r⟩) (some (⟨ℓ, b, ks, l, .kept e I⟩, y, r))
  | aimed ℓ b ks y l I z i c w r : Same A (some ⟨ℓ, b, ks, y, .aimed ⟨I, z, i, c⟩⟩) (some (⟨ℓ, b, ks, l, .aimed I w i c⟩, z, r))
  | flagged ℓ b ks y l I z i c w r : Same A (some ⟨ℓ, b, ks, y, .flagged ⟨I, z, i, c⟩⟩) (some (⟨ℓ, b, ks, l, .flagged I w c⟩, z, r))
/-- The table keeps its first values, and holds further ones only at inputs that were met. -/
def Clean (g : Seed → Out) (T : Bytes → Option Out) (met : List Bytes) : Prop :=
  (∀ y, y.length = 48 → T y = preload g y) ∧ ∀ y, T y ≠ none → y.length = 48 ∨ y ∈ met
theorem Clean.start : Clean g (preload g) [] := ⟨fun _ _ => rfl, fun y h => .inl (by by_contra c; simp [preload, c] at h)⟩
theorem Clean.write [DecidableEq Bytes] {T met} (h : Clean g T met) {y : Bytes} (hy : y.length ≠ 48) (o : Out) : Clean g (update T y (some o)) (y :: met) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> by_cases e : z = y
  · exact absurd (e ▸ hz) hy
  · rw [update_of_ne e, h.1 z hz]
  · exact .inr (e ▸ List.mem_cons_self)
  · exact (h.2 z (by rwa [update_of_ne e] at hz)).imp_right (List.mem_cons_of_mem _)
theorem Clean.read {T met} (h : Clean g T met) (y : Bytes) : ∀ r ∈ (ro (fun _ => unif Out) y T).support, Clean g r.2 (y :: met) := by
  intro r hr
  rcases e : T y with _ | v
  · rw [(mem_ro _ hr).1]
    exact @Clean.write g (fun _ _ => propDecidable _) _ _ h y (fun c => by simpa [e, preload, c] using h.1 y c) _
  · rw [ro_some _ e, PMF.mem_support_pure_iff] at hr
    exact hr ▸ ⟨h.1, fun z hz => (h.2 z hz).imp_right (List.mem_cons_of_mem _)⟩
structure Match (A : Mat) (g : Seed → Out) (s : Core.State ρ × (Bytes → Option Out)) (t : Shared ρ × (ℕ → Option (Rec ρ × Pair × Vec 6 ℤ))) : Prop where
  key : s.1.key = t.1.key
  books : s.1.books = t.1.books
  aimed : s.1.aimed = t.1.aimed
  flagged : s.1.flagged = t.1.flagged
  table : s.2 = t.1.table
  clean : Clean g t.1.table t.1.met
  same : ∀ j, Same A (s.1.attempts j) (t.2 j)
theorem same_update {a : ℕ → Option (Core.Attempt ρ)} {a' : ℕ → Option (Rec ρ × Pair × Vec 6 ℤ)} (h : ∀ j, Same A (a j) (a' j)) (j : ℕ) {u u'}
    (hu : Same A u u') (i : ℕ) : Same A (update a j u i) (update a' j u' i) := by
  by_cases e : i = j
  · subst e; simpa using hu
  · simpa [e] using h i
theorem same_keep {a : ℕ → Option (Core.Attempt ρ)} {a' : ℕ → Option (Rec ρ × Pair × Vec 6 ℤ)} (h : ∀ j, Same A (a j) (a' j)) (j : ℕ) {u'}
    (hu : a' j = u') (i : ℕ) : Same A (a i) (update a' j u' i) := by
  rw [← hu, update_eq_self]; exact h i
end RimeCapped.Reject.OfCore
