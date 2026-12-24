import Quantum.Proof.BaseFormTop
import Refine.MoulinMajorityFull.Proof.ClaimStopsCouple
import Refine.MoulinMajorityFull.Proof.ClaimStopsFresh
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {α β γ : Type}

abbrev FH := Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true

theorem calls_of_spends {Q : Type} {R : Q → Type} {o : Q → Bool} {P' : β → ℕ → Prop} :
    ∀ (p : Prog Q R β) n, Law.Spends o p n P' → Law.Calls o p n := by
  intro p
  induction p with
  | ret b => intro _ _; trivial
  | draw q f ih => intro n h b hb; exact ih b n (h b hb)
  | ask x f ih => intro n h; exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem calls_marks {Q : Type} {R : Q → Type} {o o' : Q → Bool} (ho : ∀ x, o' x = true → o x = true) :
    ∀ (p : Prog Q R β) n, Law.Calls o p n → Law.Calls o' p n := by
  intro p
  induction p with
  | ret b => intro _ _; trivial
  | draw q f ih => intro n h b hb; exact ih b n (h b hb)
  | ask x f ih =>
    intro n h
    have e : (o' x).toNat ≤ (o x).toNat := by
      cases h' : o' x
      · simp
      · simp [ho x h']
    exact ⟨le_trans e h.1, fun r => ih r _ (Law.calls_mono (h.2 r) (by omega))⟩

theorem supp_side (w : Point) (k : Point.Ans w → Prog FAll FAns γ) (Q' : γ → Prop)
    (hk : ∀ v T' (T : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (k v) T') T).support, Q' r.1.1) :
    ∀ T' (T : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (.ask (.inr w) k : Prog FAll FAns γ) T') T).support,
      Q' r.1.1 := by
  intro T' T r hr
  simp only [Common.down] at hr
  split at hr
  · exact hk _ _ _ r hr
  · simp only [lawWith, PMF.support_bind, Set.mem_iUnion] at hr
    obtain ⟨v, _, hr⟩ := hr
    exact hk _ _ _ r hr
theorem supp_fresh (y : Bytes) (k : MoulinMajority.Stream → Prog FAll FAns γ) (Q' : γ → Prop)
    (hk : ∀ v T' (T : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (k v) T') T).support, Q' r.1.1) :
    ∀ T' (T : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (.ask (.inl (.ask y)) k : Prog FAll FAns γ) T') T).support,
      Q' r.1.1 := by
  intro T' T r hr
  simp only [Common.down, lawWith, PMF.support_bind, Set.mem_iUnion] at hr
  obtain ⟨v, _, hr⟩ := hr
  exact hk _ _ _ r hr

theorem supp_readF {Q : β → Prop} : ∀ (q : Prog Point Point.Ans β) (n : ℕ), Law.Spends (fun _ => true) q n (fun b _ => Q b) →
    ∀ (T' : Side Point.Ans) (T : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (readF q) T') T).support,
      Q r.1.1 := by
  intro q
  induction q with
  | ret b => intro n h T' T r hr; simp only [readF, Common.down, lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h
  | draw p f ih =>
    intro n h T' T r hr
    simp only [readF, Common.down, lawWith, PMF.support_bind, Set.mem_iUnion] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih b n (h b hb) T' T r hr
  | ask z f ih =>
    intro n h T' T r hr
    have h' : ∀ v, Law.Spends (fun _ => true) (f v) (n - 1) (fun b _ => Q b) := fun v => by simpa using h.2 v
    have hk : ∀ v T'' (T2 : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (readF (f v)) T'') T2).support,
        Q r.1.1 := fun v => ih v (n - 1) (h' v)
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact supp_side (.inl z) _ Q hk T' T r hr
    · exact supp_side (.inr (.hash y)) _ Q hk T' T r hr
    · simp only [readF] at hr
      split at hr
      · exact supp_fresh y _ Q hk T' T r hr
      · exact supp_side (.inr (.g l y)) _ Q hk T' T r hr
    · exact supp_side (.inr (.prf key l y)) _ Q hk T' T r hr

theorem supp_readFlag {Q : β → Prop} : ∀ (q : Prog Point Point.Ans β) (n : ℕ), Law.Spends (fun _ => true) q n (fun b _ => Q b) →
    ∀ (T' : Side Point.Ans) (T : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (readFlag q) T') T).support,
      Q r.1.1.1 := by
  intro q
  induction q with
  | ret b => intro n h T' T r hr; simp only [readFlag, Common.down, lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h
  | draw p f ih =>
    intro n h T' T r hr
    simp only [readFlag, Common.down, lawWith, PMF.support_bind, Set.mem_iUnion] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih b n (h b hb) T' T r hr
  | ask z f ih =>
    intro n h T' T r hr
    have h' : ∀ v, Law.Spends (fun _ => true) (f v) (n - 1) (fun b _ => Q b) := fun v => by simpa using h.2 v
    have hk : ∀ v T'' (T2 : Bytes → Option MoulinMajority.Stream), ∀ r ∈ (lawWith FH (Common.down Point.dist (readFlag (f v)) T'') T2).support,
        Q r.1.1.1 := fun v => ih v (n - 1) (h' v)
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact supp_side (.inl z) _ (fun x => Q x.1) hk T' T r hr
    · exact supp_side (.inr (.hash y)) _ (fun x => Q x.1) hk T' T r hr
    · simp only [readFlag] at hr
      split at hr
      · refine supp_fresh y _ (fun x => Q x.1) (fun v T'' T2 r' hr' => ?_) T' T r hr
        rw [down_map, distWith_map, PMF.support_map] at hr'
        obtain ⟨r0, h0, e⟩ := hr'
        subst e
        exact hk v T'' T2 r0 h0
      · exact supp_side (.inr (.g l y)) _ (fun x => Q x.1) hk T' T r hr
    · exact supp_side (.inr (.prf key l y)) _ (fun x => Q x.1) hk T' T r hr
end Refine.MoulinMajorityFull
