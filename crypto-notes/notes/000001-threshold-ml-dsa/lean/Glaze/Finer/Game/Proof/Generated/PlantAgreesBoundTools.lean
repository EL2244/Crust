import Glaze.Finer.Game.Proof.Generated.PlantAgreesDefs
import Glaze.Finer.Game.Proof.Pool.Below
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesBoundTools` for cells of 11 bits and more signers.
/-! # Calls in order: the tables stay sound at a fresh value -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}

/-! ## Results that fail seldom -/
section
variable {Q α β : Type} {V : Q → Type} {P P' : α → Prop} {S : β → Prop} {e e' : ℝ≥0∞}
/-- Under every host, the result fails `P` with probability at most `e`. -/
def Risk (p : Prog Q V α) (e : ℝ≥0∞) (P : α → Prop) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (V x × σ)) (s : σ), mean (lawWith h p s) (fun r => ind (¬ P r.1)) ≤ e
theorem Risk.sure {p : Prog Q V α} (l : Leaves P p) : Risk p e P := fun _ h s =>
  mean_le _ fun r hr => by rw [ind_neg (not_not.2 (lawWith_leaves l s r hr))]; exact zero_le
theorem Risk.bind {p : Prog Q V α} {f : α → Prog Q V β} (h : Risk p e P) (hf : ∀ a, P a → Risk (f a) e' S) : Risk (p >>= f) (e + e') S := by
  intro σ g s
  rw [mean_lawWith_seq]
  refine (mean_mono (g' := fun r => ind (¬ P r.1) + e') _ fun r _ => ?_).trans ?_
  · by_cases a : P r.1
    · exact (hf _ a σ g r.2).trans le_add_self
    · exact (mean_ind_le_one _ _).trans (by rw [ind_pos a]; exact le_self_add)
  · rw [mean_add_const]; gcongr; exact h σ g s
theorem Risk.mono {p : Prog Q V α} (h : Risk p e P) (le : e ≤ e') (i : ∀ a, P a → P' a) : Risk p e' P' := fun σ g s =>
  (mean_mono _ fun r _ => ind_mono (mt (i r.1))).trans ((h σ g s).trans le)
theorem Risk.map {p : Prog Q V α} {f : α → β} (h : Risk p e fun a => S (f a)) : Risk (f <$> p) e S := fun σ g s => by
  rw [mean_lawWith_map]; exact h σ g s
theorem Risk.sample {l : PMF α} (h : mean l (fun a => ind (¬ P a)) ≤ e) : Risk (sample l : Prog Q V α) e P := fun _ g s => by
  rw [mean_lawWith_sample]; exact h
theorem Risk.draw {l : PMF α} {f : α → Prog Q V β} (h : ∀ a ∈ l.support, Risk (f a) e S) : Risk (Common.sample l >>= f) e S := fun σ g s => by
  rw [mean_lawWith_sample_seq]; exact mean_le _ fun a ha => h a ha σ g s
theorem paid_each {c : Q → ℕ} {k a : ℕ} {f : Fin k → Prog Q V α} (hf : ∀ i, Hybrid.Paid c (f i) a) : Hybrid.Paid c (each k f) (k * a) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [each_succ]
    exact ((hf 0).bind fun _ => (ih fun i => hf i.succ).first fun _ => Hybrid.Paid.pure _).mono (by rw [Nat.succ_mul]; omega)
theorem paid_across {c : Q → ℕ} {ι : Type} [Fintype ι] {a : ℕ} {f : ι → Prog Q V α} (hf : ∀ i, Hybrid.Paid c (f i) a) :
    Hybrid.Paid c (across f) (Fintype.card ι * a) := Hybrid.Paid.map _ (paid_each fun _ => hf _)
theorem anyOf_spec (h : ∃ a, P a) : ∃ a, anyOf P = some a ∧ P a := ⟨_, dif_pos h, h.choose_spec⟩
end

/-! ## Digests in the table -/
def val : (z : Ora₅ Γ.ρ) → z.Ans → Option Dig | .coin .., a => some a | .digest .., a => some a | .commit .., a => some a | _, _ => none
def weight : Ora₅ Γ.ρ → ℕ | .coin .. | .digest .. | .commit .. => 1 | _ => 0
def who : Ora₅ Γ.ρ → Option (Party Γ.ρ) | .coin l _ | .commit l .. => some l | _ => none
theorem digestAt_eq (T) (z : Ora₅ Γ.ρ) : digestAt T z = (T z).bind (val z) := by
  cases z <;> simp only [digestAt] <;> (cases T _ <;> rfl)
theorem digestAt_update {T} {z z' : Ora₅ Γ.ρ} {a d} (h : digestAt (update T z (some a)) z' = some d) :
    z' = z ∧ val z a = some d ∨ z' ≠ z ∧ digestAt T z' = some d := by
  rw [digestAt_eq] at h
  by_cases e : z' = z
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, h⟩
  · rw [update_of_ne e, ← digestAt_eq] at h; exact .inr ⟨e, h⟩
theorem val_weight {z : Ora₅ Γ.ρ} {a d} (h : val z a = some d) : weight z = 1 := by cases z <;> first | rfl | cases h
/-- The digests that a fresh value must miss. -/
def used (m : Mach Γ R) (o : Option (Party Γ.ρ)) : Set Dig := {d | (∃ z, digestAt m.table z = some d) ∨
  ∃ l ∈ o, (∃ v, m.number v ≠ none ∧ d = (v l).digest) ∨ ∃ v e, m.echo v = some e ∧ d = (Trail.step e.1 5 l).digest}
variable (C : Finset (Party Γ.ρ)) (Q : ℕ)
/-- The tables are sound, and `n` more digests fit into `Q`. -/
structure Fine (n : ℕ) (m : Mach Γ R) : Prop where
  sound : Sound C m
  sent : ∀ i run d, m.sent (i, run) = some d → ∃ c, m.table (.coin i c) = some d
  few : ∀ i, {run | m.sent (i, run) ≠ none}.encard ≤ m.tosses i
  room : ∀ o, (used m o).encard + n ≤ Q
variable {C Q} {n k : ℕ} {m m' : Mach Γ R}
theorem Fine.same (h : Fine C Q n m) (le : k ≤ n) (e₁ : m'.table = m.table) (e₂ : m'.number = m.number) (e₃ : m'.opened = m.opened)
    (e₄ : m'.coins = m.coins) (e₅ : m'.echo = m.echo) (e₆ : m'.sent = m.sent) (e₇ : m'.tosses = m.tosses) : Fine C Q k m' := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun o => le_trans ?_ (h.room o)⟩
  · rw [e₁]; exact h.sound.apart
  · rw [e₁, e₂, e₃, e₄]; exact h.sound.coins
  · rw [e₁, e₅]; exact h.sound.sums
  · rw [e₆]; exact h.sound.runs
  · rw [e₁, e₆]; exact h.sent
  · rw [e₆, e₇]; exact h.few
  · unfold used; rw [e₁, e₂, e₅]; gcongr
theorem room_insert {A B : Set Dig} {t : Dig} (h : A.encard + (n + 1 : ℕ) ≤ Q) (g : B ⊆ insert t A) : B.encard + n ≤ Q := by
  refine le_trans ?_ h
  refine (add_le_add_left ((Set.encard_le_encard g).trans (Set.encard_insert_le ..)) _).trans ?_
  rw [add_assoc]; gcongr; norm_cast; omega

/-- A read finds its value, or draws one that misses the digests in use. -/
def Read (z : Ora₅ Γ.ρ) (m : Mach Γ R) (r : z.Ans × Mach Γ R) : Prop := m.table z = some r.1 ∧ r.2 = m ∨
  m.table z = none ∧ r.2 = { m with table := update m.table z (some r.1) } ∧ ∀ d ∈ val z r.1, d ∉ used m (who z)
theorem read_risk (z : Ora₅ Γ.ρ) (h : (used m (who z)).encard ≤ Q) : Risk (m.read z) (weight z * (Q / 2 ^ 512)) (Read z m) := by
  unfold Mach.read
  rcases e : m.table z with _ | a
  · refine Risk.map (Risk.sample ?_)
    have dig : mean (Common.unif Dig) (fun d => ind (d ∈ used m (who z))) ≤ ((1 : ℕ) : ℝ≥0∞) * (Q / 2 ^ 512) := by
      rw [Nat.cast_one, one_mul, ← card_Dig]; exact mean_unif_set _ Q h
    cases z with
    | coin | digest | commit =>
      exact (mean_mono _ fun d _ => ind_mono fun a => not_not.1 fun b => a (.inr ⟨e, rfl, fun d' hd => by cases hd; exact b⟩)).trans dig
    | _ => exact mean_le _ fun d _ => by rw [ind_neg (not_not.2 (.inr ⟨e, rfl, fun d' hd => by cases hd⟩))]; exact zero_le
  · exact Risk.sure (.inl ⟨e, rfl⟩)
theorem Fine.read {z : Ora₅ Γ.ρ} {r} (h : Fine C Q (n + weight z) m) (a : Read z m r) : Fine C Q n r.2 := by
  obtain ⟨-, e⟩ | ⟨free, e, miss⟩ := a <;> rw [e]
  · exact h.same (Nat.le_add_right ..) rfl rfl rfl rfl rfl rfl rfl
  have old {z' d} (a : digestAt m.table z' = some d) : val z r.1 ≠ some d := fun b => miss d b (.inl ⟨z', a⟩)
  refine ⟨⟨fun z₁ z₂ d a b => ?_, fun v l c num op a => ?_, fun v e p ec a => ?_, h.sound.runs⟩, fun i run d a => ?_, h.few, fun o => ?_⟩
  · obtain ⟨e₁, a⟩ | ⟨e₁, a⟩ := digestAt_update a <;> obtain ⟨e₂, b⟩ | ⟨e₂, b⟩ := digestAt_update b
    exacts [e₁.trans e₂.symm, (old b a).elim, (old a b).elim, h.sound.apart _ _ d a b]
  · obtain ⟨e₁, a⟩ | ⟨-, a⟩ := digestAt_update (z' := .coin l c) a
    · exact (miss _ a (.inr ⟨l, e₁ ▸ rfl, .inl ⟨v, num, rfl⟩⟩)).elim
    · exact h.sound.coins v l c num op a
  · refine h.sound.sums v e p ec fun l hl => ?_
    obtain ⟨e₁, b⟩ | ⟨-, b⟩ := digestAt_update (z' := .commit l _ _ _) (a l hl)
    · exact (miss _ b (.inr ⟨l, e₁ ▸ rfl, .inr ⟨v, e, ec, rfl⟩⟩)).elim
    · exact b
  · obtain ⟨c, hc⟩ := h.sent i run d a
    refine ⟨c, (update_of_ne (fun e => ?_) _ _).trans hc⟩
    rw [← e, hc] at free; cases free
  · rcases hv : val z r.1 with _ | t
    · refine le_trans ?_ (h.room o)
      gcongr
      · rintro d (⟨z', a⟩ | a)
        · obtain ⟨-, b⟩ | ⟨-, b⟩ := digestAt_update a
          exacts [by simp [hv] at b, .inl ⟨z', b⟩]
        · exact .inr a
      · exact Nat.le_add_right ..
    · refine room_insert (t := t) (val_weight hv ▸ h.room o) ?_
      rintro d (⟨z', a⟩ | a)
      · obtain ⟨-, b⟩ | ⟨-, b⟩ := digestAt_update a
        exacts [.inl (by rw [hv] at b; exact (Option.some.inj b).symm), .inr (.inl ⟨z', b⟩)]
      · exact .inr (.inr a)
theorem Fine.reads (z : Ora₅ Γ.ρ) (h : Fine C Q (n + weight z) m) :
    Risk (m.read z) (weight z * (Q / 2 ^ 512)) fun r => Fine C Q n r.2 :=
  (read_risk z (le_self_add.trans (h.room _))).mono le_rfl fun _ a => h.read a

/-! ## The code of a party -/
def charge : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → ℕ | .inl (.inr z) => weight z | _ => 0
theorem Fine.low (i v y) (h : Fine C Q (n + charge y) m) : Risk (low C 1 i v y m) (charge y * (Q / 2 ^ 512)) fun r => Fine C Q n r.2 := by
  rcases y with (z | z) | x
  · exact Risk.sure (lv_map (lv_all _ fun _ => h))
  · have e : Plant.low C 1 i v (.inl (.inr z)) m = m.read z := by cases z <;> simp [Plant.low]
    rw [e]; exact h.reads z
  · exact Risk.sure (lv_map (lv_all _ fun _ => h.same le_rfl rfl rfl rfl rfl rfl rfl rfl))
theorem Fine.code {α : Type} (i v) {p : Calls₅ Γ α} (hp : Hybrid.Paid charge p k) (h : Fine C Q (n + k) m) :
    Risk (p.serve (Plant.low C 1 i v) m) (k * (Q / 2 ^ 512)) fun r => Fine C Q n r.2 := by
  induction p generalizing k m with
  | ret a => exact Risk.sure (h.same (Nat.le_add_right ..) rfl rfl rfl rfl rfl rfl rfl)
  | draw l f ih => exact Risk.draw fun b hb => ih b (hp b hb) h
  | ask y f ih =>
    have le := hp.1
    refine (Risk.bind (Fine.low (n := n + (k - charge y)) i v y (by rwa [add_assoc, Nat.sub_add_cancel le])) fun r a =>
      ih r.1 (hp.2 _) a).mono (le_of_eq ?_) fun _ a => a
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]

end Glaze.Game.Generated.Plant.Order
