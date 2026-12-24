import NunatakCores.Plain.Proof.Detach.Keep
/-! # The entries of attempt `k`, with the cells drawn first -/
noncomputable section
namespace NunatakCores.Plain
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q k : ℕ}

/-- A value that the entry of attempt `k` alone reads may be drawn there. -/
theorem value_once {γ α : Type} (g : Bytes → Out) (key : Key) (μ : PMF γ) (X : γ → Entry p) (D : Asker p α) (F : α × Seen p → ℝ≥0∞) :
    mean μ (fun b => value ω Q (answer ω g key (mix ω key.1.2 k (X b))) {} D F) =
      value ω Q (answer ω g key (mix ω key.1.2 k fun σ a π V => μ.bind fun b => X b σ a π V)) {} D F := by
  have same (b) (x : Ask p) (u : Seen p × Vault p) (h : u.1.count ≠ k ∨ ∀ a π, x ≠ .enter a π) :
      ruled ω Q (answer ω g key (mix ω key.1.2 k (X b))) x u =
        ruled ω Q (answer ω g key (mix ω key.1.2 k fun σ a π V => μ.bind fun b => X b σ a π V)) x u := by
    cases x with
    | enter a π =>
      have := h.resolve_right fun e => e a π rfl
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
    by_cases e : u.1.count ≠ k ∨ ∀ a π, x ≠ .enter a π
    · exact .inl fun b => same b x u e
    push Not at e
    obtain ⟨e, a, π, rfl⟩ := e
    by_cases h : u.1.Allows ω Q (.enter a π)
    · refine .inr ⟨?_, fun r hr => ?_⟩
      · simp only [ruled, if_pos h, direct_enter, mix, e, lt_irrefl, if_false, if_true, PMF.map_bind]
      · rw [ruled, if_pos h] at hr
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact e ▸ Nat.lt_succ_self _
    · exact .inl fun b => by simp only [ruled, if_neg h]

def clear (x : Draw p) : Draw p := { x with masks := 0 }
variable (ω) in
/-- An entry on fresh items. -/
def freshEntry (A : Mat) (copies : Bool) : Entry p :=
  fun σ a π V => (fun x => (x.term A 0, V.put copies a π x)) <$> (σ.fresh >>= onItems ω)
theorem freshEntry_false (A : Mat) : freshEntry (p := p) ω A false = redrawEntry ω A := rfl
theorem freshEntry_true (A : Mat) : freshEntry (p := p) ω A true = copyEntry ω A := rfl
theorem fresh_eq (hb : Behind) (A : Mat) (copies : Bool) :
    freshEntry (p := p) ω A copies = lawEntry copies fun σ => σ.behind ω A := by
  funext σ a π V
  refine ext_mean fun φ => ?_
  have e1 := congrArg (mean · fun r => φ (r.1, V.put copies a π r.2)) (hb p ω σ A)
  simp only [mean_map, mean_bind] at e1
  simp only [freshEntry, lawEntry, PMF.monad_map_eq_map, mean_map, mean_bind, e1]
theorem probe_eq {γ : Type} (μ : PMF γ) (f : γ → Vec 6 Fq) (A : Mat) (copies : Bool) :
    (fun σ a π V => μ.bind fun e => probeEntry (p := p) A copies (f e) σ a π V) =
      lawEntry copies fun σ own => μ.bind fun e => σ.probe A own (f e) := by
  funext σ a π V
  refine ext_mean fun φ => ?_
  simp only [probeEntry, lawEntry, mean_map, mean_bind, mean_bind', mean_pure']
  rw [mean_comm]; rfl
theorem blind_eq (copies : Bool) : blindEntry (p := p) ω copies = lawEntry copies fun σ _ => σ.fresh >>= onItems ω := by
  funext σ a π V
  refine ext_mean fun φ => ?_
  simp only [blindEntry, lawEntry, mean_map, mean_bind, mean_bind', mean_pure']
  rfl
theorem alike_clear (l : PMF (Draw p)) : Coupled Alike 1 0 l (l.map clear) ∧ Coupled Alike 1 0 (l.map clear) l := by
  have a : Coupled Alike 1 0 (l.map id) (l.map clear) := .map ((Coupled.refl l).mono (by rintro x _ rfl; exact ⟨rfl, rfl⟩) le_rfl le_rfl)
  have b : Coupled Alike 1 0 (l.map clear) (l.map id) := .map ((Coupled.refl l).mono (by rintro x _ rfl; exact ⟨rfl, rfl⟩) le_rfl le_rfl)
  rw [PMF.map_id] at a b
  exact ⟨a, b⟩

variable (g : Bytes → Out) (key : Key) (copies : Bool) {α : Type} (D : Asker p α) {F : α × Seen p → ℝ≥0∞}
/-- On `E_k` an entry on fresh items is an entry on a true sample. -/
theorem value_probe (hb : Behind) (hu : Probes) (one : ∀ r, F r ≤ 1) :
    value ω Q (answer ω g key (mix ω key.1.2 k (freshEntry ω key.1.2 copies))) {} D (onLost k F) = mean ω.mask fun e =>
      value ω Q (answer ω g key (mix ω key.1.2 k (probeEntry key.1.2 copies (image key.1.2 e)))) {} D (onLost k F) := by
  rw [value_once, probe_eq, fresh_eq hb]
  refine le_antisymm (value_near g key copies ?_ D one) (value_near g key copies ?_ D one) <;> intro σ own
  · rw [(hu p ω σ key.1.2 own).1]; exact (alike_clear _).1
  · rw [(hu p ω σ key.1.2 own).1]; exact (alike_clear _).2
/-- On `E_k` an entry on a uniform sample draws its difference apart from its items. -/
theorem value_uniform (hu : Probes) (one : ∀ r, F r ≤ 1) :
    (mean (unif _) fun b => value ω Q (answer ω g key (mix ω key.1.2 k (probeEntry key.1.2 copies b))) {} D (onLost k F)) =
      value ω Q (answer ω g key (mix ω key.1.2 k (blindEntry ω copies))) {} D (onLost k F) := by
  rw [value_once, probe_eq (f := fun b => b), blind_eq]
  refine le_antisymm (value_near g key copies ?_ D one) (value_near g key copies ?_ D one) <;> intro σ own <;>
    rw [show (fun b => σ.probe key.1.2 own b) = σ.probe key.1.2 own from rfl, (hu p ω σ key.1.2 own).2]
  exacts [(alike_clear _).2, (alike_clear _).1]
theorem value_split (ans : Answers p (Vault p)) (F : α × Seen p → ℝ≥0∞) :
    value ω Q ans {} D F = value ω Q ans {} D (fun r => F r * ind (¬ r.2.Lost k)) + value ω Q ans {} D (onLost k F) := by
  simp only [value, onLost, ← mean_add, ← mul_add]
  simp only [add_comm (ind ¬ _), ind_add_ind_not, mul_one]
/-- **One hop,** under a fixed function and key. -/
theorem value_hop (hb : Behind) (hu : Probes) (hr : StepRedraw) (one : ∀ r, F r ≤ 1) :
    value ω Q (answer ω g key (mix ω key.1.2 k (trueEntry ω key.1.2))) {} D F +
      mean ω.mask (fun e => value ω Q (answer ω g key (mix ω key.1.2 k (probeEntry key.1.2 true (image key.1.2 e)))) {} D (onLost k F)) ≤
    value ω Q (answer ω g key (mix ω key.1.2 k (copyEntry ω key.1.2))) {} D F +
      mean ω.mask fun e => value ω Q (answer ω g key (mix ω key.1.2 k (probeEntry key.1.2 false (image key.1.2 e)))) {} D (onLost k F) := by
  rw [hr p ω Q k g key α D F one, ← value_probe g key true D hb hu one, ← value_probe g key false D hb hu one,
    freshEntry_true, freshEntry_false, value_split (k := k) D _ F, value_split (k := k) D (answer ω g key (mix ω _ k (copyEntry ω _))) F,
    add_assoc, add_assoc, add_comm (value ω Q _ _ D (onLost k F))]
  exact add_le_add (value_keep g key D one) le_rfl
end NunatakCores.Plain
