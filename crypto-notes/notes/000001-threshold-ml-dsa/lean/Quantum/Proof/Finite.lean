import Quantum.Proof.Bridge
import Common.OracleGames.Proof.AlikeLaw
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The finite part of a tree

Each draw is cut to a finite set that holds all but a small part of its law, and the rest stops with none. The cut does
not read the vector, so one tree serves every host and every answer of the oracles. Calls and operations keep all their
branches, and only the answers in the finite sets L count for the finite set of calls. -/
noncomputable section
namespace Quantum
open Classical Common Matrix
open scoped ENNReal
variable {Q α β γ σ : Type} {R : Q → Type} {S : Regs} {L : (x : Q) → Set (R x)}

/-! ## Means -/
variable (host : (x : Q) → σ → PMF (R x × σ))
theorem fin_mean_ret (a : α) (s : σ) (φ : α × σ → ℝ≥0∞) : mean host (.ret a) s φ = φ (a, s) := by
  unfold mean
  rw [tsum_eq_single (a, s) fun b hb => by simp [lawWith, PMF.pure_apply, hb]]
  simp [lawWith]
theorem fin_mean_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean host (.draw p k) s φ = ∑' b, p b * mean host (k b) s φ := tsum_bind_mul p _ φ
theorem fin_mean_ask (x : Q) (k : R x → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean host (.ask x k) s φ = ∑' r, host x s r * mean host (k r.1) r.2 φ := tsum_bind_mul (host x s) _ φ
theorem fin_lawWith_bind (p : Prog Q R β) (g : β → Prog Q R α) (s : σ) :
    lawWith host (p >>= g) s = (lawWith host p s).bind fun r => lawWith host (g r.1) r.2 := by
  induction p generalizing s with
  | ret b => exact (PMF.pure_bind (b, s) fun r => lawWith host (g r.1) r.2).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (host x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem fin_mean_bind (p : Prog Q R β) (g : β → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean host (p >>= g) s φ = ∑' r, lawWith host p s r * mean host (g r.1) r.2 φ := by
  unfold mean; rw [fin_lawWith_bind]; exact tsum_bind_mul _ _ φ
theorem fin_mean_le_one (p : Prog Q R α) (s : σ) {φ : α × σ → ℝ≥0∞} (h : ∀ y, φ y ≤ 1) : mean host p s φ ≤ 1 :=
  (ENNReal.tsum_le_tsum fun y => mul_le_of_le_one_right' (h y)).trans (lawWith host p s).tsum_coe.le
theorem weighted_le (p : PMF β) {X Y : β → ℝ≥0∞} (h : ∀ b ∈ p.support, X b ≤ Y b) : ∑' b, p b * X b ≤ ∑' b, p b * Y b :=
  ENNReal.tsum_le_tsum fun b => by
    by_cases hb : b ∈ p.support
    · exact mul_le_mul' le_rfl (h b hb)
    · rw [(PMF.apply_eq_zero_iff p b).2 hb, zero_mul, zero_mul]
theorem weighted_le_add (p : PMF β) {X Y : β → ℝ≥0∞} {η : ℝ≥0∞} (h : ∀ b ∈ p.support, X b ≤ Y b + η) :
    ∑' b, p b * X b ≤ ∑' b, p b * Y b + η := by
  refine (weighted_le p h).trans (le_of_eq ?_)
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem small_tail (p : PMF β) {η : ℝ≥0∞} (h : 0 < η) : ∃ s : Finset β, ∑' c, p c * (if c ∈ s then 0 else 1) ≤ η := by
  have t := ENNReal.tendsto_tsum_compl_atTop_zero (f := p) (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  obtain ⟨s, hs⟩ := (t.eventually (ge_mem_nhds h)).exists
  refine ⟨s, le_trans (le_of_eq ?_) hs⟩
  refine Eq.trans ?_ (tsum_subtype {x | x ∉ s} p).symm
  exact tsum_congr fun c => by by_cases hc : c ∈ s <;> simp [Set.indicator, hc]

/-! ## Finite sets of calls -/
theorem Within.mono {F F' : Finset Q} (l : F ⊆ F') {p : Prog Q R α} (h : Within L F p) : Within L F' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
  | ask x k ih => exact ⟨l h.1, fun r hr => ih r (h.2 r hr)⟩
theorem Tree.Within.mono {F F' : Finset Q} (l : F ⊆ F') {t : Tree S Q R α} (h : t.Within L F) : t.Within L F' := by
  induction t with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
  | ask x k ih => exact ⟨l h.1, fun r hr => ih r (h.2 r hr)⟩
  | act m op k ih => exact fun o => ih o (h o)
  | layer s f k ih => exact ⟨fun x => (h.1 x).mono l, ih h.2⟩
theorem within_of_noDraw (hL : ∀ x, (L x).Finite) {p : Prog Q R α} (h : NoDraw p) : ∃ F, Within L F p := by
  induction p with
  | ret a => exact ⟨∅, trivial⟩
  | draw q k ih => exact h.elim
  | ask x k ih =>
    choose F hF using fun r => ih r (h r)
    exact ⟨insert x ((hL x).toFinset.biUnion F), Finset.mem_insert_self _ _, fun r hr => (hF r).mono
      ((Finset.subset_biUnion_of_mem F ((hL x).mem_toFinset.2 hr)).trans (Finset.subset_insert _ _))⟩

/-! ## The cut -/
/-- φ on the outputs of the tree, and 0 where the cut tree has stopped. -/
def kept (φ : α × σ → ℝ≥0∞) (y : Option α × σ) : ℝ≥0∞ := y.1.elim 0 fun a => φ (a, y.2)
/-- What the induction carries. The means hold at every vector and under every host. -/
structure Cut (L : (x : Q) → Set (R x)) (t : Tree S Q R α) (t' : Tree S Q R (Option α)) (F : Finset Q) (η : ℝ≥0∞) : Prop where
  within : t'.Within L F
  caps : ∀ o ok q d h, t.Caps o ok q d h → t'.Caps o ok q d h
  walk : ∀ l e, Walk t'.skel l e → Walk t.skel l e
  below : ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) ψ s (φ : α × σ → ℝ≥0∞),
    mean host (t'.shadow ψ) s (kept φ) ≤ mean host (t.shadow ψ) s φ
  above : ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) ψ s (φ : α × σ → ℝ≥0∞), (∀ y, φ y ≤ 1) →
    mean host (t.shadow ψ) s φ ≤ mean host (t'.shadow ψ) s (kept φ) + η
theorem cut_draw {p : PMF β} {k : β → Tree S Q R α} {T : β → Tree S Q R (Option α)} {F : β → Finset Q} {η η' : ℝ≥0∞}
    (s : Finset β) (hs : ∑' c, p c * (if c ∈ s then 0 else 1) ≤ η') (h : ∀ b ∈ p.support, Cut L (k b) (T b) (F b) η) :
    Cut L (.draw p k) (.draw (p.map fun b => if b ∈ s then some b else none) fun c => c.elim (.ret none) T)
      (s.biUnion F) (η + η') := by
  have mem {b : β} (hb : some b ∈ (p.map fun b => if b ∈ s then some b else none).support) : b ∈ p.support ∧ b ∈ s := by
    obtain ⟨b', hb', e⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    split_ifs at e with hs
    cases e; exact ⟨hb', hs⟩
  have split (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) (ψ) (u : σ) (φ : α × σ → ℝ≥0∞) :
      mean host (Tree.shadow (.draw (p.map fun b => if b ∈ s then some b else none) fun c => c.elim (.ret none) T) ψ) u (kept φ) =
      ∑' b, p b * if b ∈ s then mean host ((T b).shadow ψ) u (kept φ) else 0 := by
    refine (fin_mean_draw host _ _ u _).trans ((tsum_map_mul p _ _).trans (tsum_congr fun b => congrArg _ ?_))
    split_ifs
    · rfl
    · exact fin_mean_ret host none u _
  refine ⟨⟨((s.finite_toSet.image some).insert none).subset fun c hc => ?_, fun c hc => ?_⟩, fun o ok q d n c b hb => ?_,
    fun l e w => ?_, fun σ host ψ u φ => ?_, fun σ host ψ u φ hφ => ?_⟩
  · cases c with
    | none => exact Set.mem_insert _ _
    | some b => exact Set.mem_insert_of_mem _ ⟨b, (mem hc).2, rfl⟩
  · cases c with
    | none => trivial
    | some b => exact (h b (mem hc).1).within.mono (Finset.subset_biUnion_of_mem F (mem hc).2)
  · cases b with
    | none => trivial
    | some b => exact (h b (mem hb).1).caps o ok q d n (c b (mem hb).1)
  · cases w with
    | stop => exact .stop _
    | draw _ _ c _ _ hc w =>
      cases c with
      | none => cases w; exact .stop _
      | some b => exact .draw p _ b l e (mem hc).1 ((h b (mem hc).1).walk l e w)
  · rw [split]
    refine le_trans (weighted_le p fun b hb => ?_) (fin_mean_draw host p _ u φ).ge
    split_ifs
    · exact (h b hb).below σ host ψ u φ
    · exact bot_le
  · rw [split]
    refine (fin_mean_draw host p _ u φ).le.trans (le_trans (weighted_le_add p (η := η) (Y := fun b =>
      (if b ∈ s then mean host ((T b).shadow ψ) u (kept φ) else 0) + if b ∈ s then 0 else 1) fun b hb => ?_) ?_)
    · split_ifs
      · rw [add_zero]; exact (h b hb).above σ host ψ u φ hφ
      · rw [zero_add]; exact (fin_mean_le_one host _ u hφ).trans le_self_add
    · simp only [mul_add]
      rw [ENNReal.tsum_add, add_assoc, add_comm η η']
      exact add_le_add le_rfl (add_le_add hs le_rfl)
theorem exists_cut (hL : ∀ x, (L x).Finite) {o : Q → Bool} {ok : Prog Q R S.V → Prop} (hok : ∀ f, ok f → NoDraw f)
    (t : Tree S Q R α) {q d n : ℕ} (c : t.Caps o ok q d n) {η : ℝ≥0∞} (hη : 0 < η) : ∃ t' F, Cut L t t' F η := by
  induction t generalizing q d n η with
  | ret a =>
    refine ⟨.ret (some a), ∅, trivial, fun _ _ _ _ _ _ => trivial, fun l e w => ?_, fun σ host ψ s φ => ?_,
      fun σ host ψ s φ _ => ?_⟩
    · cases w; exact .stop _
    · exact ((fin_mean_ret host (some a) s (kept φ)).trans (fin_mean_ret host a s φ).symm).le
    · exact ((fin_mean_ret host a s φ).trans (fin_mean_ret host (some a) s (kept φ)).symm).le.trans le_self_add
  | draw p k ih =>
    have half : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨s, hs⟩ := small_tail p half
    have all (b) : ∃ t' F, b ∈ p.support → Cut L (k b) t' F (η / 2) := by
      by_cases hb : b ∈ p.support
      · obtain ⟨t', F, h⟩ := ih b (c b hb) half; exact ⟨t', F, fun _ => h⟩
      · exact ⟨.ret none, ∅, fun h => (hb h).elim⟩
    choose T F h using all
    exact ⟨_, _, ENNReal.add_halves η ▸ cut_draw s hs h⟩
  | ask x k ih =>
    choose T F h using fun r => ih r (c.2 r) hη
    refine ⟨.ask x T, insert x ((hL x).toFinset.biUnion F), ⟨Finset.mem_insert_self _ _, fun r hr => (h r).within.mono
      ((Finset.subset_biUnion_of_mem F ((hL x).mem_toFinset.2 hr)).trans (Finset.subset_insert _ _))⟩,
      fun o ok q d n c => ⟨c.1, fun r => (h r).caps _ _ _ _ _ (c.2 r)⟩, fun l e w => ?_, fun σ host ψ s φ => ?_,
      fun σ host ψ s φ hφ => ?_⟩
    · cases w with
      | stop => exact .stop _
      | wait => exact .wait _ _
      | ask _ _ r l _ w => exact .ask x _ r l e ((h r).walk l e w)
    · exact (fin_mean_ask host x _ s _).le.trans ((weighted_le _ fun r _ => (h r.1).below σ host ψ r.2 φ).trans
        (fin_mean_ask host x _ s φ).ge)
    · exact (fin_mean_ask host x _ s φ).le.trans ((weighted_le_add _ fun r _ => (h r.1).above σ host ψ r.2 φ hφ).trans
        (add_le_add (fin_mean_ask host x _ s _).ge le_rfl))
  | act m op k ih =>
    choose T F h using fun i => ih i (c.2 i) hη
    refine ⟨.act m op T, Finset.univ.biUnion F, fun i => (h i).within.mono
      (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)), fun o ok q d n c => ⟨c.1, fun i => (h i).caps _ _ _ _ _ (c.2 i)⟩,
      fun l e w => ?_, fun σ host ψ s φ => ?_, fun σ host ψ s φ hφ => ?_⟩
    · cases w with
      | stop => exact .stop _
      | draw _ _ i _ _ hi w => exact .draw _ _ i l e hi ((h i).walk l e w)
    · exact (fin_mean_draw host _ _ s _).le.trans ((weighted_le _ fun i _ => (h i).below σ host _ s φ).trans
        (fin_mean_draw host _ _ s φ).ge)
    · exact (fin_mean_draw host _ _ s φ).le.trans ((weighted_le_add _ fun i _ => (h i).above σ host _ s φ hφ).trans
        (add_le_add (fin_mean_draw host _ _ s _).ge le_rfl))
  | layer l f k ih =>
    obtain ⟨T, F, h⟩ := ih c.2.2.2 hη
    choose G hG using fun x => within_of_noDraw hL (hok _ (c.1 x))
    refine ⟨.layer l f T, F ∪ Finset.univ.biUnion G, ⟨fun x => (hG x).mono
      ((Finset.subset_biUnion_of_mem G (Finset.mem_univ x)).trans Finset.subset_union_right),
      h.within.mono Finset.subset_union_left⟩, fun o ok q d n c => ⟨c.1, c.2.1, c.2.2.1, h.caps _ _ _ _ _ c.2.2.2⟩,
      h.walk, fun σ host ψ s φ => ?_, fun σ host ψ s φ hφ => ?_⟩
    · exact (fin_mean_bind host _ _ s _).le.trans ((weighted_le _ fun r _ => h.below σ host _ r.2 φ).trans
        (fin_mean_bind host _ _ s φ).ge)
    · exact (fin_mean_bind host _ _ s φ).le.trans ((weighted_le_add _ fun r _ => h.above σ host _ r.2 φ hφ).trans
        (add_le_add (fin_mean_bind host _ _ s _).ge le_rfl))
theorem finitePart : FinitePart := fun _ _ _ _ t _ _ ψ hL hη ⟨_, _, _, _, _, c, hok⟩ => by
  obtain ⟨t', F, h⟩ := exists_cut hL hok t c hη
  exact ⟨t', F, h.within, h.caps, h.walk, fun σ host s φ _ => ⟨h.below σ host ψ s φ, h.above σ host ψ s φ⟩⟩
end Quantum
