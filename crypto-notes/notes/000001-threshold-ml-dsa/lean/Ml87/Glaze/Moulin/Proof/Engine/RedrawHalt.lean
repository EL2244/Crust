import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.Engine.RedrawHalt`, cut to what is used here, with no constant changed.
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {Q' S K α β β' γ γ' : Type} {R : Q' → Type}

def Joint (p : PMF β) (p' : PMF β') (T : β → β' → Prop) : Prop := ∀ (φ : β → ℝ≥0∞) (φ' : β' → ℝ≥0∞),
  (∀ b ∈ p.support, ∀ b' ∈ p'.support, T b b' → φ b = φ' b') → mean p φ = mean p' φ'
variable {p : PMF β} {p' : PMF β'} {T T' : β → β' → Prop} {V : γ → γ' → Prop}
theorem Joint.pure {b : β} {b' : β'} (h : T b b') : Joint (.pure b) (.pure b') T := fun φ φ' k => by
  rw [mean_pure, mean_pure]; exact k b (by simp) b' (by simp) h
theorem Joint.mono (h : Joint p p' T) (hT : ∀ b ∈ p.support, ∀ b' ∈ p'.support, T b b' → T' b b') : Joint p p' T' :=
  fun φ φ' k => h φ φ' fun b hb b' hb' t => k b hb b' hb' (hT b hb b' hb' t)
theorem Joint.all (h : ∀ b ∈ p.support, ∀ b' ∈ p'.support, T b b') : Joint p p' T := fun φ φ' k => by
  obtain ⟨b, hb⟩ := p.support_nonempty; obtain ⟨b', hb'⟩ := p'.support_nonempty
  rw [mean_congr p (g' := fun _ => φ' b') fun a ha => k a ha b' hb' (h a ha b' hb'), mean_congr p' (g' := fun _ => φ' b')
    fun a ha => (k b hb a ha (h b hb a ha)).symm.trans (k b hb b' hb' (h b hb b' hb')), mean_const, mean_const]
theorem Joint.refl (p : PMF β) : Joint p p (· = ·) := fun _ _ k => mean_congr p fun a ha => k a ha a ha rfl
theorem Joint.bind {f : β → PMF γ} {f' : β' → PMF γ'} (h : Joint p p' T)
    (hf : ∀ b ∈ p.support, ∀ b' ∈ p'.support, T b b' → Joint (f b) (f' b') V) : Joint (p.bind f) (p'.bind f') V := fun φ φ' k => by
  rw [mean_bind, mean_bind]
  exact h _ _ fun b hb b' hb' t => hf b hb b' hb' t φ φ' fun c hc c' hc' v =>
    k c ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hc⟩) c' ((PMF.mem_support_bind_iff _ _ _).2 ⟨b', hb', hc'⟩) v
theorem Joint.draw (ν : PMF α) {f : α → PMF γ} {f' : α → PMF γ'} (hf : ∀ a ∈ ν.support, Joint (f a) (f' a) V) :
    Joint (ν.bind f) (ν.bind f') V :=
  (Joint.refl ν).bind fun a ha _ _ e => e ▸ hf a ha
theorem Joint.map {f : β → γ} {f' : β' → γ'} (h : Joint p p' fun b b' => V (f b) (f' b')) :
    Joint (p.map f) (p'.map f') V :=
  h.bind fun _ _ _ _ t => .pure t

abbrev Step (R : Q' → Type) (S : Type) := (x : Q') → S → PMF (R x × S)
def val (h : Step R S) (g : α → S → ℝ≥0∞) : Coin.Prog Q' R α → S → ℝ≥0∞
  | .ret a, s => g a s
  | .coin n k, s => mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => val h g (k i) s
  | .ask x k, s => mean (h x s) fun r => val h g (k r.1) r.2
structure Hides (μ : PMF K) (h : K → Bool → Step R S) (g : α → S → ℝ≥0∞) (J : K → S → Prop) (Stop : Q' → S → Prop) (Done : S → Prop)
    (ν : S → K → PMF K) (land : (x : Q') → S → K → PMF (R x × S)) (Sim : K → K → S → S → Prop)
    (Lost Won : K → K → S → Prop) : Prop where
  keep : ∀ u b x s, J u s → ∀ r ∈ (h u b x s).support, J u r.2
  zero : ∀ a s, ¬ Done s → g a s = 0
  stay : ∀ u b x s, J u s → ¬ Done s → ¬ Stop x s → ∀ r ∈ (h u b x s).support, ¬ Done r.2
  real : ∀ u x s, J u s → Stop x s → h u false x s = land x s u
  box : ∀ u x s, J u s → Stop x s → h u true x s = (ν s u).bind (land x s)
  stops : ∀ u u' x s s', J u s → J u' s' → Sim u u' s s' → (Stop x s ↔ Stop x s')
  pair : ∀ u u' b b' x s s', J u s → J u' s' → Sim u u' s s' → ¬ Stop x s → Joint (h u b x s) (h u' b' x s') fun r r' =>
    r.1 = r'.1 ∧ Sim u u' r.2 r'.2 ∨ Lost u u' r.2 ∧ Lost u' u r'.2
  lost : ∀ u u' b x s, J u s → Lost u u' s → ∀ r ∈ (h u b x s).support, Lost u u' r.2
  none : ∀ u u' x s, J u s → Lost u u' s → Stop x s → ν s u u' = 0
  gate : ∀ u u' x s s', J u s → J u' s' → Sim u u' s s' → Stop x s → μ u * ν s u u' = μ u' * ν s' u' u ∧ (ν s u u' ≠ 0 →
    Joint (land x s u) (land x s' u) fun r r' => r.1 = r'.1 ∧ Sim u u' r.2 r'.2 ∧ Won u u' r.2)
  won : ∀ u u' s, J u s → Won u u' s → ¬ Lost u u' s ∧ ∀ x, ¬ Stop x s ∧ ∀ b, ∀ r ∈ (h u b x s).support, Won u u' r.2
  pay : ∀ u u' a s s', Sim u u' s s' → g a s = g a s'
def upTo (h : Step R S) (Stop : Q' → S → Prop) (P : (x : Q') → (R x → Coin.Prog Q' R α) → S → ℝ≥0∞) : Coin.Prog Q' R α → S → ℝ≥0∞
  | .ret _, _ => 0
  | .coin n k, s => mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => upTo h Stop P (k i) s
  | .ask x k, s => if Stop x s then P x k s else mean (h x s) fun r => upTo h Stop P (k r.1) r.2
section
theorem mean_tsum (p : PMF β) (f : K → β → ℝ≥0∞) : mean p (fun b => ∑' z, f z b) = ∑' z, mean p (f z) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem upTo_mul (h : Step R S) (Stop : Q' → S → Prop) (c : ℝ≥0∞) (P : (x : Q') → (R x → Coin.Prog Q' R α) → S → ℝ≥0∞)
    (A : Coin.Prog Q' R α) : ∀ s, c * upTo h Stop P A s = upTo h Stop (fun x k s => c * P x k s) A s := by
  induction A with
  | ret a => intro s; exact mul_zero c
  | coin n k ih => intro s; simp only [upTo, ← mean_mul, ih]
  | ask x k ih => intro s; simp only [upTo]; split_ifs; exacts [rfl, by simp only [← mean_mul, ih]]
variable {μ : PMF K} {h : K → Bool → Step R S} {g : α → S → ℝ≥0∞} {J Stop Done ν land Sim Lost Won}
  (H : Hides μ h g J Stop Done ν land Sim Lost Won) {u u' : K} {b b' : Bool}
include H
theorem Hides.split {P : K → (x : Q') → (R x → Coin.Prog Q' R α) → S → ℝ≥0∞} (hP : ∀ x k s, J u s → Stop x s →
    mean (h u b x s) (fun r => val (h u b) g (k r.1) r.2) = ∑' z, P z x k s) (A : Coin.Prog Q' R α) :
    ∀ s, J u s → ¬ Done s → val (h u b) g A s = ∑' z, upTo (h u b) Stop (P z) A s := by
  induction A with
  | ret a => intro s _ hD; simp [val, upTo, H.zero a s hD]
  | coin n k ih => intro s hJ hD; simp only [val, upTo, ← mean_tsum]; exact mean_congr _ fun i _ => ih i s hJ hD
  | ask x k ih =>
    intro s hJ hD; simp only [val, upTo]
    by_cases hs : Stop x s
    · simp only [if_pos hs]; exact hP x k s hJ hs
    · simp only [if_neg hs, ← mean_tsum]
      exact mean_congr _ fun r hr => ih r.1 r.2 (H.keep u b x s hJ r hr) (H.stay u b x s hJ hD hs r hr)
theorem Hides.upTo_lost (c : ℝ≥0∞) (P : (x : Q') → (R x → Coin.Prog Q' R α) → S → ℝ≥0∞) (A : Coin.Prog Q' R α) :
    ∀ s, J u s → Lost u u' s → upTo (h u b) Stop (fun x k s => c * ν s u u' * P x k s) A s = 0 := by
  induction A with
  | ret a => intro s _ _; rfl
  | coin n k ih => intro s hJ hL; exact (mean_eq_zero_iff _ _).2 fun i _ => ih i s hJ hL
  | ask x k ih =>
    intro s hJ hL; simp only [upTo]
    by_cases hs : Stop x s
    · rw [if_pos hs, H.none u u' x s hJ hL hs, mul_zero, zero_mul]
    · rw [if_neg hs]
      exact (mean_eq_zero_iff _ _).2 fun r hr => ih r.1 r.2 (H.keep u b x s hJ r hr) (H.lost u u' b x s hJ hL r hr)
theorem Hides.after (A : Coin.Prog Q' R α) : ∀ s s', J u s → J u' s' → Sim u u' s s' → Won u u' s →
    val (h u b) g A s = val (h u' b') g A s' := by
  induction A with
  | ret a => intro s s' _ _ hS _; exact H.pay u u' a s s' hS
  | coin n k ih => intro s s' hJ hJ' hS hW; exact mean_congr _ fun i _ => ih i s s' hJ hJ' hS hW
  | ask x k ih =>
    intro s s' hJ hJ' hS hW
    obtain ⟨hs, hw⟩ := (H.won u u' s hJ hW).2 x
    refine H.pair u u' b b' x s s' hJ hJ' hS hs _ _ fun r hr r' hr' t => ?_
    have j := H.keep u b x s hJ r hr
    rcases t with ⟨e, t⟩ | t
    · rw [← e]; exact ih r.1 r.2 r'.2 j (H.keep u' b' x s' hJ' r' hr') t (hw b r hr)
    · exact absurd t.1 (H.won u u' r.2 j (hw b r hr)).1
theorem Hides.before (A : Coin.Prog Q' R α) : ∀ s s', J u s → J u' s' → Sim u u' s s' →
    upTo (h u false) Stop (fun x k s => μ u * ν s u u' * mean (land x s u) fun r => val (h u false) g (k r.1) r.2) A s =
    upTo (h u' true) Stop (fun x k s => μ u' * ν s u' u * mean (land x s u) fun r => val (h u' true) g (k r.1) r.2) A s' := by
  induction A with
  | ret a => intro s s' _ _ _; rfl
  | coin n k ih => intro s s' hJ hJ' hS; exact mean_congr _ fun i _ => ih i s s' hJ hJ' hS
  | ask x k ih =>
    intro s s' hJ hJ' hS; simp only [upTo]
    have hi := H.stops u u' x s s' hJ hJ' hS
    by_cases hs : Stop x s
    · obtain ⟨e, hj⟩ := H.gate u u' x s s' hJ hJ' hS hs
      rw [if_pos hs, if_pos (hi.1 hs), ← e]
      by_cases h0 : μ u * ν s u u' = 0
      · rw [h0, zero_mul, zero_mul]
      congr 1
      refine hj (right_ne_zero_of_mul h0) _ _ fun r hr r' hr' t => ?_
      rw [← t.1]
      refine H.after _ _ _ (H.keep u false x s hJ r (H.real u x s hJ hs ▸ hr)) (H.keep u' true x s' hJ' r' ?_) t.2.1 t.2.2
      rw [H.box u' x s' hJ' (hi.1 hs)]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨u, (PMF.mem_support_iff _ _).2 (right_ne_zero_of_mul (e ▸ h0 :)), hr'⟩
    · rw [if_neg hs, if_neg (mt hi.2 hs)]
      refine H.pair u u' false true x s s' hJ hJ' hS hs _ _ fun r hr r' hr' t => ?_
      have j := H.keep u false x s hJ r hr; have j' := H.keep u' true x s' hJ' r' hr'
      rcases t with ⟨e, t⟩ | t
      · rw [← e]; exact ih r.1 r.2 r'.2 j j' t
      · rw [H.upTo_lost _ _ _ _ j t.1, H.upTo_lost _ _ _ _ j' t.2]
end
theorem swap {μ : PMF K} {h : K → Bool → Step R S} {g : α → S → ℝ≥0∞} {J Stop Done ν land Sim Lost Won}
    (H : Hides μ h g J Stop Done ν land Sim Lost Won) (A : Coin.Prog Q' R α) {s : S} (hJ : ∀ u, J u s) (hD : ¬ Done s)
    (hS : ∀ u u', Sim u u' s s) :
    mean μ (fun u => val (h u false) g A s) = mean μ fun u => val (h u true) g A s := by
  have e0 (u : K) := H.split (u := u) (b := false)
    (P := fun z x k s => ν s u z * mean (land x s u) fun r => val (h u false) g (k r.1) r.2) (fun x k s j hs => by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, H.real u x s j hs]) A s (hJ u) hD
  have e1 (u : K) := H.split (u := u) (b := true)
    (P := fun z x k s => ν s u z * mean (land x s z) fun r => val (h u true) g (k r.1) r.2) (fun x k s j hs => by
      rw [H.box u x s j hs, mean_bind, mean]) A s (hJ u) hD
  simp only [e0, e1]
  rw [mean, mean]
  simp only [← ENNReal.tsum_mul_left, upTo_mul, ← mul_assoc]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun u' => tsum_congr fun u => H.before A s s (hJ u) (hJ u') (hS u u')
end Moulin.Engine.Redraw
