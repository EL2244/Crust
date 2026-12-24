import Ml87.Glaze.Centred.Game.Proof.Argument.SaltsTables
-- A copy of `Glaze.Centred.Game.Proof.Argument.SaltsRel` at the constants of ML-DSA-87.
/-! # Salted leaves that are hidden: the states of the argument and of world one -/
noncomputable section
namespace Glaze.Game.Argument.Salted
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type}

def leafCell (b : Name Γ) (x : Sealed) (d : Seed) (p : Fin 8192) (s : B24) : Σ z : Ora₃ Γ, z.Ans :=
  ⟨.leaf b p (fun k r => (x.row k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p)) s, d⟩
def entryCell (b : Name Γ) (k : ℕ) (x : Opened) (d : Seed) (s : B24) : Σ z : Ora₃ Γ, z.Ans := ⟨.entries b k x s, d⟩
def resalt (x : Sealed) (t : Fin 8192 → B24) : Sealed := { x with salt := t }
/-- What a party keeps of a pool in the two worlds. The leaves of a block that is not proved are hidden. -/
structure Pool (H : Cells Γ) (σ : Lab Γ → B24) (proved : Set (Name Γ)) (id : B32) (i : Party Γ.ρ) (m₀ : Made) (m₁ : Half) : Prop where
  B : m₀.B = m₁.B
  values : m₀.values = m₁.values
  tree : m₀.tree = m₁.tree
  lacks : ∀ b, m₁.block b = none → m₀.block b = none
  block : ∀ b z, (id, i, b) ∉ proved → m₁.block b = some z →
    m₀.block b = some (resalt z.1 fun p => σ ((id, i, b), .inl p), z.2.2) ∧
    (∀ p, H ((id, i, b), .inl p) = some (leafCell (id, i, b) z.1 (z.2.1 p) p)) ∧
    ∀ n < m₁.B.size, n / m₁.B.K = b →
      m₀.leaf n = (fun c => (m₁.values n).entries c - held z.1.col c, σ ((id, i, b), .inr (n % m₁.B.K))) ∧
      H ((id, i, b), .inr (n % m₁.B.K)) =
        some (entryCell (id, i, b) (n % m₁.B.K) (fun c => (m₁.values n).entries c - held z.1.col c) (m₁.leaf n))
abbrev St₀ (Γ : Setting) := (Noted Γ × (B32 × Party Γ.ρ → Option Made)) × Table₃ Γ
abbrev St₁ (Γ : Setting) := (Noted Γ × One Γ) × Table₃ Γ
structure Hid (H : Cells Γ) (σ : Lab Γ → B24) (s₀ : St₀ Γ) (s₁ : St₁ Γ) : Prop where
  noted : s₀.1.1 = s₁.1.1
  tabs : Tabs H σ s₀.2 (s₁.1.2.1, s₁.2)
  mine : ∀ c, H c ≠ none → c.pool ∈ s₁.1.1.committed ∧ c ∈ Small Γ
  pools : ∀ id i, Option.Rel (Pool H σ s₁.1.1.proved id i) (s₀.1.2 (id, i)) (s₁.1.2.2 (id, i))
  sized : ∀ x, ∀ m ∈ s₁.1.2.2 x, s₁.1.1.size x.1 = some m.B
variable {H H' : Cells Γ} {σ σ' : Lab Γ → B24}
theorem Pool.change {P P' : Set (Name Γ)} {id i m₀ m₁} (h : Pool H σ P id i m₀ m₁) (sub : P ⊆ P')
    (e : ∀ b y, (id, i, b) ∉ P' → H ((id, i, b), y) ≠ none → H' ((id, i, b), y) = H ((id, i, b), y) ∧ σ ((id, i, b), y) = σ' ((id, i, b), y)) :
    Pool H' σ' P' id i m₀ m₁ := by
  refine ⟨h.B, h.values, h.tree, h.lacks, fun b z new hz => ?_⟩
  obtain ⟨a, l, n⟩ := h.block b z (fun p => new (sub p)) hz
  have l' (p) := e b (.inl p) new (by simp [l p])
  refine ⟨by rw [a]; simp only [fun p => (l' p).2], fun p => (l' p).1.trans (l p), fun m lt d => ?_⟩
  have n' := e b (.inr (m % m₁.B.K)) new (by simp [(n m lt d).2])
  exact ⟨n'.2 ▸ (n m lt d).1, n'.1.trans (n m lt d).2⟩
theorem rel_mono {β γ : Type} {r r' : β → γ → Prop} {a b} (h : Option.Rel r a b) (i : ∀ x y, r x y → r' x y) : Option.Rel r' a b := by
  cases h; exacts [.some (i _ _ ‹_›), .none]
theorem Hid.congr {s₀ s₁} (h : Hid H σ s₀ s₁) (e : ∀ c, H c ≠ none → σ c = σ' c) : Hid H σ' s₀ s₁ :=
  ⟨h.noted, h.tabs.congr e, h.mine, fun id i => rel_mono (h.pools id i) fun _ _ p => p.change le_rfl fun _ _ _ a => ⟨rfl, e _ a⟩, h.sized⟩

/-- The largest value of a test on the states of the argument that fit. -/
def most (H : Cells Γ) (σ : Lab Γ → B24) (s₁ : St₁ Γ) (G : St₀ Γ → ℝ≥0∞) : ℝ≥0∞ := ⨆ s₀, ⨆ _ : Hid H σ s₀ s₁, G s₀
theorem le_most {s₀ s₁} (h : Hid H σ s₀ s₁) (G) : G s₀ ≤ most H σ s₁ G := le_iSup₂ (f := fun s₀ (_ : Hid H σ s₀ s₁) => G s₀) s₀ h
theorem most_le {s₁ G} {e : ℝ≥0∞} (h : ∀ s₀, Hid H σ s₀ s₁ → G s₀ ≤ e) : most H σ s₁ G ≤ e := iSup₂_le h
def gauge (Γ : Setting) : Gauge (St₀ Γ) (St₁ Γ) where
  best s G := ⨆ H, mean (salts Γ) fun σ => most H σ s G
  paid s := owed s.1.2.1.table s.1.1.committedᶜ
  mixes l s g := iSup_le fun H => ((mean_mono _ fun σ _ => most_le fun s₀ h => mean_mono l fun b _ => le_most h (g b)).trans
    (mean_comm ..).le).trans (mean_mono _ fun b _ => le_iSup (fun H => mean (salts Γ) fun σ => most H σ s (g b)) H)
variable {ok : α → Prop} {G₀ : α × St₀ Γ → ℝ≥0∞} {G₁ : α × St₁ Γ → ℝ≥0∞} {s₁ : St₁ Γ}
/-- The test after a step, where it counts. -/
def later (H : Cells Γ) (σ : Lab Γ → B24) (fine : Prop) (G₀ : α × St₀ Γ → ℝ≥0∞) (r : α × St₁ Γ) : ℝ≥0∞ :=
  if fine then most H σ r.2 fun t => G₀ (r.1, t) else 0
theorem later_le (le : ∀ r : α × St₁ Γ, ok r.1 → (gauge Γ).best r.2 (fun t => G₀ (r.1, t)) ≤ G₁ r + (gauge Γ).paid r.2) {ε e : ℝ≥0∞}
    (h : ε ≤ e) (H : Cells Γ) (r : α × St₁ Γ) :
    mean (salts Γ) (fun σ => later H σ (ok r.1 ∧ (gauge Γ).paid r.2 + ε ≤ e) G₀ r) + ε ≤ G₁ r + e := by
  by_cases c : ok r.1 ∧ (gauge Γ).paid r.2 + ε ≤ e
  · simp only [later, if_pos c]
    refine le_trans (add_le_add_left ((le_iSup (fun H => mean (salts Γ) fun σ => most H σ r.2 fun t => G₀ (r.1, t)) H).trans (le r c.1)) _) ?_
    rw [add_assoc]; exact add_le_add_right c.2 _
  · simp only [later, if_neg c, mean_const, zero_add]; exact h.trans le_add_self
/-- A step that is tied for each tape, off a rare event. -/
theorem step_tied {ι : Type} {P₀ : (Lab Γ → B24) → St₀ Γ → PMF (α × St₀ Γ)} {ρ : PMF ι} {out : ι → α × St₁ Γ} (H' : ι → Cells Γ)
    {Bad : (Lab Γ → B24) → Prop} {ε e : ℝ≥0∞} (rare : mean (salts Γ) (fun σ => ind (Bad σ)) ≤ ε) (h : ε ≤ e)
    (tied : ∀ σ s₀, Hid H σ s₀ s₁ → ¬ Bad σ → Tied (fun r₀ y => r₀.1 = (out y).1 ∧ Hid (H' y) σ r₀.2 (out y).2 ∧ ok (out y).1 ∧
      (gauge Γ).paid (out y).2 + ε ≤ e) (P₀ σ s₀) ρ)
    (one : ∀ r, G₀ r ≤ 1) (le : ∀ r : α × St₁ Γ, ok r.1 → (gauge Γ).best r.2 (fun t => G₀ (r.1, t)) ≤ G₁ r + (gauge Γ).paid r.2) :
    mean (salts Γ) (fun σ => most H σ s₁ fun t => mean (P₀ σ t) G₀) ≤ mean (ρ.map out) G₁ + e := by
  calc _ ≤ mean (salts Γ) fun σ => mean ρ (fun y => later (H' y) σ (ok (out y).1 ∧ (gauge Γ).paid (out y).2 + ε ≤ e) G₀ (out y)) +
        ind (Bad σ) := mean_mono _ fun σ _ => most_le fun s₀ hs => by
        by_cases b : Bad σ
        · exact (mean_le_one _ one).trans ((ind_pos b).ge.trans le_add_self)
        · refine le_trans ?_ le_self_add
          simpa using tied σ s₀ hs b G₀ _ one fun r₀ y c => by
            rw [later, if_pos c.2.2, ← c.1]; exact le_most c.2.1 fun t => G₀ (r₀.1, t)
    _ ≤ mean ρ fun y => mean (salts Γ) (fun σ => later (H' y) σ (ok (out y).1 ∧ (gauge Γ).paid (out y).2 + ε ≤ e) G₀ (out y)) + ε := by
        rw [mean_add, mean_comm, mean_add_const]; gcongr
    _ ≤ _ := by rw [mean_map, ← mean_add_const]; exact mean_mono _ fun y _ => later_le le h ..
/-- A step at whose end world one draws the salts on the places `A`, which are then no longer hidden. -/
theorem step_opens {ι : Type} {p₀ : St₀ Γ → PMF (α × St₀ Γ)} {ρ : PMF ι} {p₁ : (Lab Γ → B24) → ι → PMF (α × St₁ Γ)} (H' : ι → Cells Γ)
    (A : ι → Set (Lab Γ)) {e : ℝ≥0∞} (reads : ∀ y τ σ, p₁ ((A y).piecewise τ σ) y = p₁ τ y) (gone : ∀ y, ∀ c ∈ A y, H' y c = none)
    {Mid : (Lab Γ → B24) → α × St₀ Γ → ι → Prop} (first : ∀ σ s₀, Hid H σ s₀ s₁ → Tied (Mid σ) (p₀ s₀) ρ)
    (second : ∀ σ r₀ y, Mid σ r₀ y →
      Tied (fun r₀ r₁ => r₀.1 = r₁.1 ∧ Hid (H' y) σ r₀.2 r₁.2 ∧ ok r₁.1 ∧ (gauge Γ).paid r₁.2 ≤ e) (.pure r₀) (p₁ σ y))
    (one : ∀ r, G₀ r ≤ 1) (le : ∀ r : α × St₁ Γ, ok r.1 → (gauge Γ).best r.2 (fun t => G₀ (r.1, t)) ≤ G₁ r + (gauge Γ).paid r.2) :
    mean (salts Γ) (fun σ => most H σ s₁ fun t => mean (p₀ t) G₀) ≤ mean (ρ.bind fun y => (salts Γ).bind (p₁ · y)) G₁ + e := by
  let L (y σ) (r : α × St₁ Γ) := later (H' y) σ (ok r.1 ∧ (gauge Γ).paid r.2 + 0 ≤ e) G₀ r
  calc _ ≤ mean (salts Γ) fun σ => mean ρ fun y => mean (p₁ σ y) (L y σ) := mean_mono _ fun σ _ => most_le fun s₀ hs => by
        simpa using first σ s₀ hs G₀ _ one fun r₀ y c => by
          simpa using second σ r₀ y c G₀ (L y σ) one fun r₀ r₁ c => by
            simp only [L, later, add_zero, if_pos c.2.2, ← c.1]; exact le_most c.2.1 fun t => G₀ (r₀.1, t)
    _ ≤ mean ρ fun y => mean (salts Γ) fun τ => mean (p₁ τ y) fun r => mean (salts Γ) fun σ => L y σ r := by
        rw [mean_comm]
        refine mean_mono _ fun y _ => (tape_again _ (A y) _).le.trans (mean_mono _ fun τ _ => ?_)
        simp only [reads]
        refine (mean_comm ..).le.trans (mean_mono _ fun r _ => mean_mono _ fun σ _ => ?_)
        simp only [L, later]; split_ifs
        · exact most_le fun s₀ h => le_most (h.congr fun c hc => Set.piecewise_eq_of_notMem _ _ _ fun m => hc (gone y c m)) fun t => G₀ (r.1, t)
        · rfl
    _ ≤ _ := by
        simp only [mean_bind, ← mean_add_const]
        exact mean_mono _ fun y _ => mean_mono _ fun τ _ => mean_mono _ fun r _ => le_self_add.trans (later_le le zero_le ..)
/-- A step at whose start the argument draws the salts on the places `A`, which are not yet hidden. -/
theorem step_draws {P₀ : (Lab Γ → B24) → St₀ Γ → PMF (α × St₀ Γ)} (A : Set (Lab Γ)) (reads : ∀ τ τ', (∀ c ∈ A, τ c = τ' c) → P₀ τ = P₀ τ')
    (new : ∀ σ s₀, Hid H σ s₀ s₁ → ∀ c ∈ A, H c = none) :
    mean (salts Γ) (fun σ => most H σ s₁ fun t => mean ((salts Γ).bind (P₀ · t)) G₀) ≤
      mean (salts Γ) fun σ => most H σ s₁ fun t => mean (P₀ σ t) G₀ := by
  refine le_trans ?_ (tape_again _ A _).ge
  rw [mean_comm]
  refine mean_mono _ fun σ _ => most_le fun s₀ h => (mean_bind ..).le.trans (mean_mono _ fun τ _ => ?_)
  rw [reads (A.piecewise τ σ) τ fun c hc => Set.piecewise_eq_of_mem _ _ _ hc]
  exact le_most (h.congr fun c hc => (Set.piecewise_eq_of_notMem _ _ _ fun m => hc (new σ s₀ h c m)).symm) fun t => mean (P₀ τ t) G₀

end Glaze.Game.Argument.Salted
