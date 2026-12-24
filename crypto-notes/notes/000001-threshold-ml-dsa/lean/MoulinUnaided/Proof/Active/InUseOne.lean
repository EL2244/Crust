import MoulinUnaided.Proof.Active.InUseMarks
/-! # The terms of IND-CCA are one term under many keys -/
noncomputable section
namespace MoulinUnaided.InUse
open Classical Function Common Common.Channels Finset
open KeyChain (Plan Context Marks)
open Crossed (Reader Spread)
open scoped ENNReal
variable {O K₀ K X Y Z α : Type} {RO : O → Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup K] (F : K₀ → Half κ σ X → K)

abbrev Found (κ : Capsule K₀) (σ : Slots) := Fin σ.U × κ.CT → Option K₀
/-- The exchange with a table of the secrets that were found. -/
def caching : (y : O ⊕ Exchange κ σ X) → Found κ σ → Mid κ σ O RO (Two RO (Exchange.Ans κ σ K) y × Found κ σ)
  | .inl y, W => .ask (.inl y) fun r => .ret (r, W)
  | .inr (.send a), W => .ask (.inr (.inl a)) fun r => .ret (r, W)
  | .inr (.derive ..), W => pure (0, W)
  | .inr (.half j c x), W => (fun k => (F k (.inr x), update W (j, c) (some k))) <$> (W (j, c)).elim (.ask (.inr (.inr (j, c))) .ret) pure
variable (dk : Fin σ.U → κ.DK) (ct : Fin σ.n → κ.CT) (sec : Fin σ.n → K₀) (p : Prog (O ⊕ Exchange κ σ X) (Two RO (Exchange.Ans κ σ K)) Prop)
theorem spared_eq (hp : p.Calls isDerive 0) (W : Found κ σ)
    (hW : ∀ j c k, W (j, c) = some k → k = among (fun a => σ.host a = j ∧ ct a = c) sec (κ.decaps (dk j) c)) :
    (Prod.fst <$> p.serve (caching F) W).via (eager dk ct sec) = p.via (exchange ct call (fun s x => pure (F (sec s) x))
      (spared F ct (fun s x => pure (F (sec s) x)) fun j c => pure (κ.decaps (dk j) c))) := by
  induction p generalizing W with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (hp b) W hW)
  | ask y k ih =>
    rcases y with y | a | _ | ⟨j, c, x⟩
    · exact congrArg (Prog.ask y) (funext fun r => ih r (hp.2 r) W hW)
    · exact ih _ (hp.2 _) W hW
    · exact absurd hp.1 (show ¬ 1 ≤ 0 by decide)
    let k₀ := among (fun a => σ.host a = j ∧ ct a = c) sec (κ.decaps (dk j) c)
    have e : spared (Q := O) (R := RO) F ct (fun s x => pure (F (sec s) x)) (fun j c => pure (κ.decaps (dk j) c)) j c none (.inr x) =
        pure (F k₀ (.inr x)) := by
      simp only [spared, Channels.slotOf, k₀, among, Option.not_mem_none, false_and, exists_false, if_false]
      split_ifs <;> rfl
    have next := ih (F k₀ (.inr x)) (hp.2 _) (update W (j, c) (some k₀)) fun j' c' k' q => by
      by_cases z : (j', c') = (j, c)
      · cases z; rw [update_self] at q; exact (Option.some.inj q).symm
      · exact hW _ _ _ ((update_of_ne z ..).symm.trans q)
    refine Eq.trans ?_ (next.trans ?_)
    · rcases q : W (j, c) with _ | k'
      · simp only [Prog.serve, caching, q]; rfl
      · simp only [Prog.serve, caching, q, hW _ _ _ q]; rfl
    · simp only [Prog.via, exchange, e]; rfl
variable [Inhabited K₀]
theorem shown_eq (T) (W : Found κ σ) (S : Set (Fin σ.n)) (hT : ∀ a, T a = if a ∈ S then some (ct a, sec a) else none) :
    Prod.fst <$> (Prod.fst <$> p.serve (showing F) (T, W)).serve (challenger dk ct sec) S =
      Prod.fst <$> (Prod.fst <$> p.serve (caching F) W).serve (lazily dk ct sec) S := by
  induction p generalizing T W S with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b T W S hT)
  | ask y k ih =>
    rcases y with y | a | _ | ⟨j, c, x⟩
    · exact congrArg (Prog.ask y) (funext fun r => ih r T W S hT)
    · exact ih _ _ W _ fun b => by by_cases e : b = a <;> simp [e, hT]
    · exact ih _ T W S hT
    rcases q : W (j, c) with _ | k'
    swap; · simp only [Prog.serve, showing, caching, q]; exact ih _ T _ S hT
    have same (a) : (σ.host a = j ∧ (T a).map (·.1) = some c) ↔ σ.host a = j ∧ a ∈ S ∧ ct a = c := by rw [hT]; split_ifs <;> simp [*]
    have e := among_congr (sec := sec) (k := κ.decaps (dk j) c) same fun _ _ => rfl
    simp only [Prog.serve, showing, caching, q, Option.none_or, shownAt]
    split_ifs with h
    · have m := ((same _).1 h.choose_spec).2.1
      rw [among, dif_pos h] at e
      rw [hT, if_pos m]
      simp only [Prog.serve, lazily, Option.elim, Option.map, Prog.map_eq, Prog.pure_eq, Prog.bind, ← e]
      exact ih _ T _ S hT
    · rw [among, dif_neg h] at e
      have n : ¬ ∃ a ∈ S, σ.host a = j ∧ ct a = c := fun ⟨a, m, b, c⟩ => h ⟨a, (same a).2 ⟨b, m, c⟩⟩
      simp only [Prog.serve, lazily, challenger, Option.elim, Prog.map_eq, Prog.pure_eq, Prog.bind, ← e, if_neg n, Option.getD]
      exact ih _ T _ S hT
omit [Inhabited K₀] in
theorem cached_calls {n} (m : Marks (halfMark fun j c => {(j, c)}) n p ∅) : (Prod.fst <$> p.serve (caching F) fun _ => none).Calls asksSecret n := by
  refine Prog.Calls.map (marks_calls (dom := fun W x => W x ≠ none) (fun y W => ?_) m nofun)
  rcases y with y | a | _ | ⟨j, c, x⟩
  · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ x h => h.resolve_right (notMem_empty x)⟩
  · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ x h => h.resolve_right (notMem_empty x)⟩
  · exact ⟨trivial, fun x h => h.resolve_right (notMem_empty x)⟩
  · have keep (k : K₀) (z) (h : W z ≠ none ∨ z ∈ ({(j, c)} : Finset _)) : update W (j, c) (some k) z ≠ none := by
      by_cases e : z = (j, c)
      · rw [e, update_self]; nofun
      · rw [update_of_ne e]; exact h.resolve_right (mt mem_singleton.1 e)
    rcases q : W (j, c) with _ | k <;> simp only [caching, q, halfMark]
    exacts [⟨⟨by simp [q, asksSecret], fun _ => trivial⟩, fun k => keep k⟩, ⟨trivial, keep k⟩]
variable [Fintype K₀] (E : Env O RO) (N : Network κ σ O RO X K)
theorem near {q c γ} (hγ : Spread κ γ) (hc : Laid σ c) (quiet : ∀ ek, (N ek).Calls isDerive 0)
    (few : ∀ ek, Marks (halfMark fun j c => {(j, c)}) q (N ek) ∅) (φ : (Fin σ.n → K₀) → Fin σ.n → κ.CT × K₀ → K₀) :
    let A := mean drawAll fun w => mean (unif (Fin σ.n → K₀)) fun u => E.law (sparedGame F N w.1 (fun s => (w.2 s).1) fun s => φ u s (w.2 s)) True
    let B := mean drawAll fun w => mean (unif (Fin σ.n → K₀)) fun u => E.law (Prod.fst <$> (toCcaMany F N fun j => (w.1 j).1).serve
      (challenger (fun j => (w.1 j).2) (fun a => (w.2 a).1) fun a => φ u a (w.2 a)) ∅) True
    |A.toReal - B.toReal| ≤ σ.n * κ.failure + q * c * γ := by
  obtain ⟨k, -⟩ := κ.keygen.support_nonempty
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (hγ k.1 default)
  let G (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) := Good (fun j => (w.1 j).2) w.2
  have arrange (f : (Fin σ.U → κ.EK × κ.DK) → (Fin σ.n → K₀) → E.σ → (Fin σ.n → κ.CT × K₀) → ℝ≥0∞) :
      mean drawAll (fun w => ind (G w) * mean (unif (Fin σ.n → K₀)) fun u => mean E.start fun e => f w.1 u e w.2) =
        mean (each σ.U fun _ => κ.keygen) fun keys => mean (unif (Fin σ.n → K₀)) fun u => mean E.start fun e =>
          mean (caps fun j => (keys j).1) fun v => ind (G (keys, v)) * f keys u e v := by
    rw [mean_drawAll]
    refine mean_congr _ fun keys _ => ?_
    simp only [← mean_mul]
    rw [mean_comm]
    exact mean_congr _ fun u _ => mean_comm ..
  have bad : (mean drawAll fun w => ind (¬ G w)).toReal ≤ σ.n * κ.failure := by
    have := Crossed.failures κ σ
    rw [← mean_ind_true, mean_map] at this
    simpa only [G, Good, not_forall] using this
  have close {f f' : _ → ℝ≥0∞} (le : ∀ w, f w ≤ 1) (le' : ∀ w, f' w ≤ 1) (h : mean drawAll (fun w => ind (G w) * f w) ≤
      mean drawAll (fun w => ind (G w) * f' w) + q * (c * .ofReal γ)) :
      (mean drawAll f).toReal ≤ (mean drawAll f').toReal + (σ.n * κ.failure + q * c * γ) := by
    have a := mean_le_add_bad drawAll (g' := fun w => ind (G w) * f w) (B := fun w => ¬ G w) le fun w _ g => by rw [ind_pos (not_not.1 g), one_mul]
    have b : mean drawAll (fun w => ind (G w) * f' w) ≤ mean drawAll f' := mean_mono _ fun w _ => mul_le_of_le_one_left' (ind_le_one _)
    have d := toReal_le_add (ENNReal.add_ne_top.2 ⟨mean_ne_top _ le', by finiteness⟩) (mean_ne_top _ fun _ => ind_le_one _)
      (a.trans (add_le_add_left (h.trans (add_le_add_left b _)) _))
    rw [ENNReal.toReal_add (mean_ne_top _ le') (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal g0,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast] at d
    linarith
  let P (keys : Fin σ.U → κ.EK × κ.DK) := Prod.fst <$> (N fun j => (keys j).1).serve (caching F) fun _ => none
  have core (keys : Fin σ.U → κ.EK × κ.DK) (u e) := copies (fun j => (keys j).2) (fun j => (keys j).1) (φ u) E hγ hc (P keys)
    (cached_calls F _ (few _)) (fun _ => none) ∅ (by simp) e
  have e₁ (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) (u) : E.law (sparedGame F N w.1 (fun s => (w.2 s).1) fun s => φ u s (w.2 s)) True =
      mean E.start fun e => first (fun j => (w.1 j).2) (φ u) E (P w.1) e w.2 := by
    rw [Env.law_true, sparedGame, ← spared_eq F _ _ _ _ (quiet _) (fun _ => none) nofun]; rfl
  have e₂ (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) (u) : E.law (Prod.fst <$> (toCcaMany F N fun j => (w.1 j).1).serve
      (challenger (fun j => (w.1 j).2) (fun a => (w.2 a).1) fun a => φ u a (w.2 a)) ∅) True =
      mean E.start fun e => second (fun j => (w.1 j).2) (φ u) E (P w.1) ∅ e w.2 := by
    rw [Env.law_true, toCcaMany, shown_eq F _ _ _ _ _ _ _ (by simp)]; rfl
  have one {f : _ → _ → _ → ℝ≥0∞} (h : ∀ w u e, f w u e ≤ 1) (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) :
      mean (unif (Fin σ.n → K₀)) (fun u => mean E.start fun e => f w u e) ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => h ..
  have lift {f f' : _ → _ → _ → ℝ≥0∞} {x} (h : ∀ keys u e, f keys u e ≤ f' keys u e + x) :
      (mean (each σ.U fun _ => κ.keygen) fun keys => mean (unif (Fin σ.n → K₀)) fun u => mean E.start fun e => f keys u e) ≤
      (mean (each σ.U fun _ => κ.keygen) fun keys => mean (unif (Fin σ.n → K₀)) fun u => mean E.start fun e => f' keys u e) + x := by
    simp only [← mean_add_const]
    exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => h ..
  simp only [e₁, e₂]
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (close (one fun _ _ _ => mean_ind_le_one ..) (one fun _ _ _ => mean_ind_le_one ..) ?_),
    sub_le_iff_le_add'.2 (close (one fun _ _ _ => mean_ind_le_one ..) (one fun _ _ _ => mean_ind_le_one ..) ?_)⟩
  · rw [arrange fun keys u e => first (fun j => (keys j).2) (φ u) E (P keys) e, arrange fun keys u e => second (fun j => (keys j).2) (φ u) E (P keys) ∅ e]
    exact lift fun keys u e => (core keys u e).1
  · rw [arrange fun keys u e => first (fun j => (keys j).2) (φ u) E (P keys) e, arrange fun keys u e => second (fun j => (keys j).2) (φ u) E (P keys) ∅ e]
    exact lift fun keys u e => (core keys u e).2
theorem oneTerm : OneTerm := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E t c γ h hc hγ N
  have n := near F₀ E N hγ hc (network_quiet party D F hashed) (network_marks party D F hashed _ (by simp) h)
  have a := abs_le.1 (n fun _ _ x => x.2)
  have b := abs_le.1 (n fun u s _ => u s)
  rw [Finset.sum_congr rfl fun m _ => cca_eq F₀ N E m,
    Fin.sum_univ_eq_sum_range (fun m => (stage F₀ N E m).toReal - (stage F₀ N E (m + 1)).toReal), Finset.sum_range_sub']
  simp only [stage, ccaMany, Env.Pr, law_sample, Nat.not_lt_zero, Fin.is_lt, if_true, if_false, Bool.false_eq_true]
  push_cast at a b
  exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
end MoulinUnaided.InUse
