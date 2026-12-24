import NunatakCores.Proof.Detach.Keep
/-! # The entries of attempt `k`, with the cells drawn first -/
noncomputable section
namespace NunatakCores
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Q k : ℕ}

/-- A value that the entry of attempt `k` alone reads may be drawn there. -/
theorem value_once {γ α : Type} (g : Bytes → Out) (key : Key) (μ : PMF γ) (X : γ → Entry p) (D : Caller p α) (F : α × Seen p → ℝ≥0∞) :
    mean μ (fun b => value Q (direct g key (mix key.1.2 k (X b))) {} D F) =
      value Q (direct g key (mix key.1.2 k fun σ a π V => μ.bind fun b => X b σ a π V)) {} D F := by
  have same (b) (x : Ask p) (u : Seen p × Vault p) (h : u.1.count ≠ k ∨ ∀ a π R, x ≠ .enter a π R) :
      ruled Q (direct g key (mix key.1.2 k (X b))) x u =
        ruled Q (direct g key (mix key.1.2 k fun σ a π V => μ.bind fun b => X b σ a π V)) x u := by
    cases x with
    | enter a π R =>
      have := h.resolve_right fun e => e a π R rfl
      simp only [ruled, direct_enter, mix, if_neg this]
    | _ => rfl
  refine mean_once μ (After := fun u => k < u.1.count) ?_ (fun b x u h => same b x u (.inl h.ne')) ?_ D _ _
  · intro x u h r hr
    unfold ruled at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h.trans_le (Seen.count_le_note _)
    · rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  · intro x u _
    by_cases e : u.1.count ≠ k ∨ ∀ a π R, x ≠ .enter a π R
    · exact .inl fun b => same b x u e
    push Not at e
    obtain ⟨e, a, π, R, rfl⟩ := e
    by_cases h : u.1.Allows Q (.enter a π R)
    · refine .inr ⟨?_, fun r hr => ?_⟩
      · simp only [ruled, if_pos h, direct_enter, mix, e, lt_irrefl, if_false, if_true, PMF.map_bind]
      · rw [ruled, if_pos h] at hr
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact e ▸ Nat.lt_succ_self _
    · exact .inl fun b => by simp only [ruled, if_neg h]

/-- The draw behind given cells. -/
def behindCells (A : Mat) (σ : Setting p) (o : Option (Vec 6 ℕ)) : PMF (Draw p) := p.fill o >>= σ.behind A
def clear (x : Draw p) : Draw p := { x with masks := 0 }
/-- An entry on fresh items. -/
def freshEntry (A : Mat) (copies : Bool) : Entry p :=
  fun σ a π V => (fun x => (p.cells (x.term A σ.R), V.put copies a π x)) <$> (σ.fresh >>= onItems)
theorem freshEntry_false (A : Mat) : freshEntry (p := p) A false = redrawEntry A := rfl
theorem freshEntry_true (A : Mat) : freshEntry (p := p) A true = copyEntry A := rfl

theorem fresh_eq (hb : Behind) (ok : p.Ok) (A : Mat) (copies : Bool) :
    freshEntry (p := p) A copies = lawEntry copies (behindCells A) := by
  funext σ a π V
  obtain ⟨h1, h2⟩ := hb p σ A ok
  refine ext_mean fun φ => ?_
  have e1 := congrArg (mean · fun r => φ (p.cells r.1, V.put copies a π r.2)) h1
  have e2 := congrArg (mean · fun r => mean (σ.behind A r.2) fun x => φ (r.1, V.put copies a π x)) h2
  simp only [mean_map, mean_bind] at e1 e2
  simp only [freshEntry, lawEntry, behindCells, PMF.monad_map_eq_map, mean_map, mean_bind, mean_bind', e1, e2]
theorem probe_eq {γ : Type} (μ : PMF γ) (f : γ → Vec 6 Fq) (A : Mat) (copies : Bool) :
    (fun σ a π V => μ.bind fun e => probeEntry (p := p) A copies (f e) σ a π V) =
      lawEntry copies fun σ o => o.elim (σ.fresh >>= onItems) fun own => μ.bind fun e => σ.probe A own (f e) := by
  funext σ a π V
  refine ext_mean fun φ => ?_
  simp only [probeEntry, lawEntry, PMF.monad_map_eq_map, mean_map, mean_bind, mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun d => ?_)
  cases p.cells d
  · simp only [Option.elim, mean_const]; rfl
  · simp only [Option.elim, mean_bind]; rfl
theorem blind_eq (copies : Bool) : blindEntry (p := p) copies = lawEntry copies fun σ _ => σ.fresh >>= onItems := by
  funext σ a π V
  refine ext_mean fun φ => ?_
  simp only [blindEntry, lawEntry, PMF.monad_map_eq_map, mean_map, mean_bind, mean_bind', mean_pure']
  rfl

theorem alike_clear (o) (l : PMF (Draw p)) : Coupled (Alike o) 1 0 l (l.map clear) ∧ Coupled (Alike o) 1 0 (l.map clear) l := by
  have a : Coupled (Alike o) 1 0 (l.map id) (l.map clear) :=
    .map ((Coupled.refl l).mono (by rintro x _ rfl; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) le_rfl le_rfl)
  have b : Coupled (Alike o) 1 0 (l.map clear) (l.map id) :=
    .map ((Coupled.refl l).mono (by rintro x _ rfl; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) le_rfl le_rfl)
  rw [PMF.map_id] at a b
  exact ⟨a, b⟩
theorem alike_refl (o) (l : PMF (Draw p)) : Coupled (Alike o) 1 0 l l :=
  (Coupled.refl l).mono (by rintro x _ rfl; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) le_rfl le_rfl
theorem alike_void {l l' : PMF (Draw p)} (e : l.map (·.items.1) = l'.map (·.items.1)) : Coupled (Alike none) 1 0 l l' :=
  (Coupled.of_map (Coupled.of_eq e)).mono (fun _ _ e => ⟨e, fun h => absurd rfl h⟩) le_rfl le_rfl
theorem nonce_void (A : Mat) (σ : Setting p) :
    (behindCells A σ none).map (·.items.1) = (σ.fresh >>= onItems).map (·.items.1) := by
  refine ext_mean fun φ => ?_
  simp only [behindCells, Setting.behind, Setting.solved, Setting.fresh, onItems, mean_map, mean_bind', mean_pure', mean_const]

variable (g : Bytes → Out) (key : Key) (copies : Bool) {α : Type} (D : Caller p α) {F : α × Seen p → ℝ≥0∞}
/-- On `E_k` an entry on fresh items is an entry on a true sample. -/
theorem value_probe (hb : Behind) (hu : UniformViews) (ok : p.Ok) (one : ∀ r, F r ≤ 1) :
    value Q (direct g key (mix key.1.2 k (freshEntry key.1.2 copies))) {} D (onLost k F) =
      mean p.mask fun e => value Q (direct g key (mix key.1.2 k (probeEntry key.1.2 copies (image key.1.2 e)))) {} D (onLost k F) := by
  rw [value_once, probe_eq, fresh_eq hb ok]
  refine le_antisymm (value_near g key copies ?_ D one) (value_near g key copies ?_ D one) <;> rintro σ (_ | own)
  · exact alike_void (nonce_void _ σ)
  · simp only [Option.elim, (hu p σ key.1.2 own).1]; exact (alike_clear _ _).1
  · exact alike_void (nonce_void _ σ).symm
  · simp only [Option.elim, (hu p σ key.1.2 own).1]; exact (alike_clear _ _).2
/-- On `E_k` an entry on a uniform sample draws its cells apart from its items. -/
theorem value_uniform (hu : UniformViews) (one : ∀ r, F r ≤ 1) :
    (mean (unif _) fun b => value Q (direct g key (mix key.1.2 k (probeEntry key.1.2 copies b))) {} D (onLost k F)) =
      value Q (direct g key (mix key.1.2 k (blindEntry copies))) {} D (onLost k F) := by
  rw [value_once, probe_eq (f := fun b => b), blind_eq]
  refine le_antisymm (value_near g key copies ?_ D one) (value_near g key copies ?_ D one) <;> rintro σ (_ | own)
  · exact alike_refl _ _
  · simp only [Option.elim]; rw [show (fun b => σ.probe key.1.2 own b) = σ.probe key.1.2 own from rfl, (hu p σ key.1.2 own).2.1]
    exact (alike_clear _ _).2
  · exact alike_refl _ _
  · simp only [Option.elim]; rw [show (fun b => σ.probe key.1.2 own b) = σ.probe key.1.2 own from rfl, (hu p σ key.1.2 own).2.1]
    exact (alike_clear _ _).1
theorem value_split (ans : Answers p (Vault p)) (F : α × Seen p → ℝ≥0∞) :
    value Q ans {} D F = value Q ans {} D (fun r => F r * ind (¬ r.2.Lost k)) + value Q ans {} D (onLost k F) := by
  simp only [value, onLost, ← mean_add, ← mul_add]
  simp only [add_comm (ind ¬ _), ind_add_ind_not, mul_one]
/-- **One hop,** under a fixed function and key. -/
theorem value_hop (hb : Behind) (hu : UniformViews) (hr : StepRedraw) (ok : p.Ok) (one : ∀ r, F r ≤ 1) :
    value Q (direct g key (mix key.1.2 k (trueEntry key.1.2))) {} D F +
      mean p.mask (fun e => value Q (direct g key (mix key.1.2 k (probeEntry key.1.2 true (image key.1.2 e)))) {} D (onLost k F)) ≤
    value Q (direct g key (mix key.1.2 k (copyEntry key.1.2))) {} D F +
      mean p.mask fun e => value Q (direct g key (mix key.1.2 k (probeEntry key.1.2 false (image key.1.2 e)))) {} D (onLost k F) := by
  rw [hr p Q k g key α D F one, ← value_probe g key true D hb hu ok one, ← value_probe g key false D hb hu ok one,
    freshEntry_true, freshEntry_false, value_split (k := k) D _ F, value_split (k := k) D (direct g key (mix _ k (copyEntry _))) F,
    add_assoc, add_assoc, add_comm (value Q _ _ D (onLost k F))]
  exact add_le_add (value_keep g key D one) le_rfl
end NunatakCores
