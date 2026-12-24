import Glaze.Game.Quantum.At228.Proof.Argument.SaltsCommit
import Glaze.Game.Quantum.At228.Proof.Argument.SaltsOpen
import Common.Tools.Given
/-! # Salted leaves that are hidden: reads, checks and steps that change nothing -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (calls_climb calls_each fold)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Salted
export Glaze.Game.Argument.Salted (Costs Small rel_mono)
end Glaze.Game.At228.Argument.Salted
namespace Glaze.Game.At228.Argument.Salted.Costs
export Glaze.Game.Argument.Salted.Costs (bind of_calls)
end Glaze.Game.At228.Argument.Salted.Costs
noncomputable section
namespace Glaze.Game.At228.Argument.Salted
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ)
attribute [local irreducible] fold each HashTree.grow HashTree.climb rowOf through pointAt poly coeffs held work HashTree.path leafValues

def host₀ := under (oracle Γ) (serving C cap (fun z (s : B32 × Party Γ.ρ → Option Made) => (·, s) <$> ora₃ z) arguing)
def host₁ := under (oracle Γ) (serving C cap readOne runOne)
theorem host₀_read (z n m T) : host₀ C cap (.inl z) ((n, m), T) = (oracle Γ z T).map fun r => (r.1, (n, m), r.2) := by
  simp only [host₀, under, serving, lawWith_map, ora₃, lawWith_call, PMF.map_comp]; rfl
theorem host₁_read (z n k m U) :
    host₁ C cap (.inl z) ((n, k, m), U) = (pen Γ (.inl z) (k, U)).map fun r => (r.1, (n, r.2.1, m), r.2.2) := by
  simp only [host₁, under, serving, readOne, lawWith_map, lawWith_book, lawWith_reading, ora₃, lawWith_call, PMF.map_comp]; rfl
theorem served_use {σ : Type} (read run) (x : Use Γ) (n : Noted Γ) (m : σ) (T) :
    under (oracle Γ) (serving C cap read run) (.inr x) ((n, m), T) = if n.Allows C cap x then
      (lawWith (oracle Γ) (run n x m) T).map fun r => (r.1.1, (n.after x, r.1.2), r.2) else .pure (x.refuse, (n, m), T) := by
  simp only [under, serving]; split_ifs
  · simp only [lawWith_map, PMF.map_comp]; rfl
  · simp only [lawWith_pure, PMF.pure_map]

theorem keeps_read (z : Ora₃ Γ) : (gauge Γ).Keeps (fun v : z.Ans => IsChallenge z → v ∈ z.law.support) ((salted z).isSome.toNat * 2⁻¹ ^ 256)
    (host₀ C cap (.inl z)) (host₁ C cap (.inl z)) := by
  rintro ⟨⟨n, k, m⟩, U⟩ G₀ G₁ one le
  have split : ind (∃ c s, salted z = some (c, s) ∧ c.pool ∈ n.committedᶜ) + ind (∃ c s, salted z = some (c, s) ∧ c.pool ∈ n.committed) ≤
      (salted z).isSome.toNat := by
    rcases salted z with _ | ⟨c, s⟩
    · simp
    · by_cases a : c.pool ∈ n.committed <;> simp [a]
  refine iSup_le fun H => ?_
  rw [host₁_read, add_assoc]
  refine step_tied (α := z.Ans) (ok := fun v => IsChallenge z → v ∈ z.law.support) (P₀ := fun _ => host₀ C cap (.inl z)) (fun _ => H)
    (Bad := fun σ => ∃ c, salted z = some (c, σ c) ∧ c.pool ∈ n.committed ∧ c ∈ Small Γ)
    (ε := ind (∃ c s, salted z = some (c, s) ∧ c.pool ∈ n.committed) * 2⁻¹ ^ 256) ?_
    (le_add_left (mul_le_mul_left (le_add_self.trans split) _)) ?_ one le
  · by_cases a : ∃ c s, salted z = some (c, s) ∧ c.pool ∈ n.committed ∧ c ∈ Small Γ
    · obtain ⟨c, s, e, a, small⟩ := a
      rw [ind_pos ⟨c, s, e, a⟩, one_mul, ← salts_point small s]
      refine mean_ind_mono _ fun σ _ ⟨c', e', _⟩ => ?_
      rw [e] at e'; cases e'; rfl
    · exact (mean_le _ fun σ _ => (ind_neg fun ⟨c, b⟩ => a ⟨c, _, b⟩).le).trans zero_le
  rintro σ ⟨⟨n₀, m₀⟩, T⟩ h good
  rw [host₀_read]
  refine .left ((h.tabs.read (z := z) fun c f hc e => good ⟨c, e ▸ h.tabs.named c f hc _, h.mine c (by simp [hc])⟩).mono fun r r' c =>
    ⟨c.1, ⟨h.noted, c.2.1, h.mine, h.pools⟩, c.1 ▸ c.2.2.2, ?_⟩)
  refine (add_le_add_left (owed_read _ c.2.2.1) _).trans ?_
  rw [add_assoc, ← add_mul]
  exact add_le_add_right (mul_le_mul_left split _) _

/-- One step from a state of world one, for given hidden leaves. -/
def Goal (H : Cells Γ) (s₁ : St₁ Γ) (p₀ : St₀ Γ → PMF (α × St₀ Γ)) (q₁ : PMF (α × St₁ Γ)) (c : ℝ≥0∞) : Prop :=
  ∀ (G₀ : α × St₀ Γ → ℝ≥0∞) (G₁ : α × St₁ Γ → ℝ≥0∞), (∀ r, G₀ r ≤ 1) →
    (∀ r : α × St₁ Γ, True → (gauge Γ).best r.2 (fun t => G₀ (r.1, t)) ≤ G₁ r + (gauge Γ).paid r.2) →
    mean (salts Γ) (fun σ => most H σ s₁ fun t => mean (p₀ t) G₀) ≤ mean q₁ G₁ + ((gauge Γ).paid s₁ + c)
variable {H : Cells Γ} {s₁ : St₁ Γ} {p₀ p₀' : St₀ Γ → PMF (α × St₀ Γ)} {q₁ : PMF (α × St₁ Γ)} {c : ℝ≥0∞}
theorem Goal.congr (g : Goal H s₁ p₀' q₁ c) (e : ∀ σ s₀, Hid H σ s₀ s₁ → p₀ s₀ = p₀' s₀) : Goal H s₁ p₀ q₁ c := fun G₀ G₁ one le =>
  le_trans (mean_mono _ fun σ _ => most_le fun s₀ h => e σ s₀ h ▸ le_most h fun t => mean (p₀' t) G₀) (g G₀ G₁ one le)
theorem goal_still {n n' : Noted Γ} {k m U} (a : α) (hc : n'.committed = n.committed) (hp : n.proved ⊆ n'.proved) :
    Goal H ((n, k, m), U) (fun t => .pure (a, (n', t.1.2), t.2)) (.pure (a, (n', k, m), U)) c := fun G₀ G₁ one le => by
  have := step_tied (ok := fun _ => True) (H := H) (s₁ := ((n, k, m), U)) (P₀ := fun _ t => .pure (a, (n', t.1.2), t.2)) (ρ := .pure ())
    (out := fun _ => (a, (n', k, m), U)) (fun _ => H) (Bad := fun _ => False) (ε := 0) (e := (gauge Γ).paid ((n, k, m), U) + c) (by simp)
    zero_le (fun σ s₀ h _ => Coupled.pure ⟨rfl, ⟨rfl, h.tabs, fun c a => hc ▸ h.mine c a, fun id i => rel_mono (h.pools id i) fun _ _ p =>
      p.change hp fun _ _ _ _ => ⟨rfl, rfl⟩⟩, trivial, by simp [gauge, hc]⟩) one le
  rwa [PMF.pure_map] at this

/-! ## Checks -/
theorem finish_card {t : Start Γ} {q v n w} (h : w ∈ (Ora₃.finish t q v n).law.support) : w.2.card = 32 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8192))) (n := 32) (by simp)
  exact given_passes (test := fun x : Fin 4096 × Finset (Fin 8192) => x.2.card = 32) (event_ne_zero_iff.2 ⟨(0, S), hS, PMF.mem_support_uniformOfFintype _⟩) h
abbrev Pays (p : Code₃ Γ α) (n : ℕ) : Prop :=
  Costs (fun z v => IsChallenge z → v ∈ z.law.support) (fun z => (salted z).isSome.toNat * 2⁻¹ ^ 256) p (n * 2⁻¹ ^ 256)
theorem Pays.of_calls {p : Code₃ Γ α} {n} (h : p.Calls (fun z => (salted z).isSome) n) : Pays p n := by
  simpa using Costs.of_calls (b := 0) (fun _ => le_self_add) h.law (Prog.Calls.none p 0).law
theorem Pays.bind {β : Type} {p : Code₃ Γ α} {f : α → Code₃ Γ β} {a b} (h : Pays p a) (hf : ∀ x, Pays (f x) b) : Pays (p >>= f) (a + b) := by
  rw [Pays, Nat.cast_add, add_mul]; exact Costs.bind h hf
theorem Pays.free {z : Ora₃ Γ} (h : salted z = none) {f : z.Ans → Code₃ Γ α} {a}
    (hf : ∀ v, (IsChallenge z → v ∈ z.law.support) → Pays (f v) a) : Pays (ora₃ z >>= f) a := ⟨_, by simp [h], hf⟩
theorem pays_proof (π : Proof) (b : Name Γ) (s d x) : Pays (π.check b s d x) 32 := by
  refine .free rfl fun _ _ => .free rfl fun _ _ => .free rfl fun _ _ => .free rfl fun _ _ => .free rfl fun w hw => .of_calls ?_
  refine Prog.Calls.bind_le (b := 0) (calls_each (a := fun p => if p ∈ w.2 then 1 else 0) fun p => ?_) (fun _ => .pure _ _) ?_
  · split_ifs
    · cases π.shown p
      exacts [.pure _ _, (Prog.Calls.call_one _).bind (b := 0) fun _ => calls_climb (fun l r => .call_zero (x := Ora₃.node l r) rfl _) ..]
    · exact .pure _ _
  · simp [finish_card (hw trivial)]
theorem pays_check (o : Opening) (r : Root Γ) (B s) : Pays (o.check r B s) 33 :=
  have climb (d p x l) : Pays (HashTree.climb (fun l r => ora₃ (Γ := Γ) (.tree l r)) d p x l) 0 :=
    .of_calls (calls_climb (fun l r => .call_zero (x := Ora₃.tree l r) rfl _) ..)
  Pays.bind (a := 1) (b := 0 + (0 + (32 + 0))) (.of_calls (.call_one _)) fun _ => (climb ..).bind fun _ => (climb ..).bind fun _ =>
    (pays_proof ..).bind fun _ => trivial
theorem goal_reads {p : Code₃ Γ α} {a : ℕ} (hp : Pays p a) {n : Noted Γ} {k m U} :
    Goal H ((n, k, m), U) (fun t => (lawWith (oracle Γ) p t.2).map fun r => (r.1, t.1, r.2))
      ((lawWith (pen Γ) (reading p) (k, U)).map fun r => (r.1, (n, r.2.1, m), r.2.2)) (a * 2⁻¹ ^ 256) := fun G₀ G₁ one le => by
  have := (gauge Γ).run (keeps_read ∅ 0) hp ((n, k, m), U) G₀ G₁ one le
  rw [lawWith_reading, lawWith_abs (fun u : Book Γ × Table₃ Γ => ((n, u.1, m), u.2)) fun z u => (host₁_read ∅ 0 z n u.1 m u.2).symm, ← add_assoc]
  refine le_trans (le_of_eq ?_) ((le_iSup (fun H => mean (salts Γ) fun σ => most H σ _ _) H).trans this)
  congr; funext σ; congr; funext t; beta_reduce
  rw [lawWith_abs (fun T => (t.1, T)) fun z T => (host₀_read ∅ 0 z t.1.1 t.1.2 T).symm]

end Glaze.Game.At228.Argument.Salted
