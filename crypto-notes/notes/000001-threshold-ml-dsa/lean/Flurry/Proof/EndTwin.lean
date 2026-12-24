import Flurry.Proof.EndRun
import Common.Tools.Entropy
/-! # The last step: another key meets the high part of the target with small probability

Each key but the target has the image of a fresh piece in its vector. A key id has at most U sums, and at most U offers open. -/
noncomputable section
open Common
namespace Flurry.Ending
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {φ : Type} {g : Fn G} {rho : Rho} {A : Mat} {n₀ : ℕ} {t : Vec 6 Fq} {make : Maker} {I : Mem G → Prop}
  {K K' : Kept G} {m m' : Mem G} {μ : ℝ≥0∞}

/-- A key with another number has, on one of its sums, the high part of t. -/
def Twin (g : Fn G) (n₀ : ℕ) (t : Vec 6 Fq) (m : Mem G) (K : Kept G) : Prop := ∃ kid j e x p,
  (j, kid, e) ∈ m.opened ∧ (j, kid, x) ∈ m.sums ∧ K.plant kid = some p ∧ p.1 ≠ n₀ ∧ high (keyOf g K.opens kid e x) = high t
/-- The step keeps what Twin reads. -/
def Frame (s s' : Mem G × Kept G) : Prop :=
  s'.1.opened = s.1.opened ∧ s'.1.sums = s.1.sums ∧ s'.2.opens = s.2.opens ∧ s'.2.plant = s.2.plant
theorem Frame.calm (c : Calm K K') : Frame (m, K) (m, K') := ⟨rfl, rfl, c.opens, c.plant⟩
theorem Frame.twin {s s' : Mem G × Kept G} (h : Frame s s') : Twin g n₀ t s'.1 s'.2 = Twin g n₀ t s.1 s.2 := by
  simp only [Twin, h.1, h.2.1, h.2.2.1, h.2.2.2]
theorem frame_finish (κ sp sum) : Ho g (step (code A make) rho A (.finish κ sp sum)) (m, K) fun _ s => Frame (m, K) s := by
  refine .known rfl (.need (fun k _ => ?_) (.calm (.refl K)))
  cases k.done with
  | some d => exact .pure _ (.calm (.refl K))
  | none =>
    refine .hook ho_pads (fun pad K1 h1 => ?_) fun _ c => .calm c.1.mild.1
    exact .known (a := turnAt g k.kid k.D) (s' := (m, K1)) rfl (.hook mild_keep (fun v K2 h2 => .known rfl (.pure _
      (Frame.calm (m := m) (h1.1.mild.trans h2).1))) fun _ c => .calm (h1.1.mild.trans c).1)
theorem frame_reveal (κ τ salt S L sum msg) :
    Ho g (step (code A make) rho A (.reveal κ τ salt S L sum msg)) (m, K) fun _ s => Frame (m, K) s := by
  have r : Frame (m, K) (m, K) := .calm (.refl K)
  refine .known rfl (.need (fun k _ => .need (fun d _ => .need (fun a _ => .test (fun _ => ?_) r) r) r) r)
  refine .hook ho_mu (fun mu K1 h1 => ?_) fun _ c => .calm c.1.mild.1
  exact .hook ho_reveal (fun sd K2 h2 => .known rfl (.pure _ (Frame.calm (m := m) (h1.1.mild.1.trans h2.1))))
    fun K2 h2 => .calm (h1.1.mild.1.trans h2.1)
/-- No value of the high part of a shifted image of a piece has a mass above μ. -/
def Thin (G : Setting) (A : Mat) (μ : ℝ≥0∞) : Prop :=
  ∀ a w, mean (gauss₂ G.π1 G.π2) (fun s => ind (high (a + image A s) = w)) ≤ μ
theorem thin (h : 64 ≤ G.π1) : ∃ μ : Mat → ℝ≥0∞, (∀ A, Thin G A (μ A)) ∧ mean (unif Mat) μ ≤ 2⁻¹ ^ 1000 := by
  obtain ⟨μ, hμ, hm⟩ := spread_gauss h
  refine ⟨μ, fun A a w => ?_, hm⟩
  simp only [gauss₂, mean_bind', mean_pure']
  rw [mean_comm]
  refine mean_le _ fun e _ => le_trans (le_of_eq ?_) ((hμ A (a + modq e)).2 w)
  rw [mean_map]
  exact mean_congr _ fun y _ => by
    rw [Common.image, show a + (A.app (modq y) + modq e) = A.app (modq y) + (a + modq e) by abel]
theorem key_sum (X : Dig → Party G → Cover) (kid e) (x x' : Cover) : keyOf g X kid e x = plain (x - x') + keyOf g X kid e x' := by
  simp only [keyOf, vecOf, plain_sub]; abel
theorem ind_list {β : Type} (l : List β) (P : β → Prop) : ind (∃ x ∈ l, P x) ≤ (l.map fun x => ind (P x)).sum := by
  induction l with
  | nil => simp [ind]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (ind_mono fun h => by simpa using h).trans ((ind_or_le (P a) (∃ x ∈ l, P x)).trans (add_le_add le_rfl ih))
theorem mean_list {α β : Type} (p : PMF α) (l : List β) (P : α → β → Prop) (h : ∀ x, mean p (fun a => ind (P a x)) ≤ μ) :
    mean p (fun a => ind (∃ x ∈ l, P a x)) ≤ l.length * μ := by
  refine (mean_mono _ fun a _ => ind_list l (P a)).trans ?_
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]; exact add_le_add ih (h b)
/-- One Open adds at most U μ. -/
theorem twin_open (hμ : Thin G A μ) {k} (h : Held g rho A n₀ t m K) (o : Opens m m' k) (hl : m'.sums.length ≤ G.U) (n sp) :
    mean (openLaw g A (target A t n₀) m n k K sp) (fun K' => ind (Twin g n₀ t m' K')) ≤ ind (Twin g n₀ t m K) + G.U * μ := by
  have old {K' : Kept G} {u} (op : K'.opens = more K.opens k u) {kid j e x p} (ne : kid ≠ k.kid) (a : (j, kid, e) ∈ m'.opened)
      (b : (j, kid, x) ∈ m'.sums) (c : K.plant kid = some p) (d : p.1 ≠ n₀) (f : high (keyOf g K'.opens kid e x) = high t) :
      Twin g n₀ t m K := by
    refine ⟨kid, j, e, x, p, o.other a ne, ?_, c, d, by rwa [op, key_other ne] at f⟩
    rcases List.mem_cons.1 (o.sums ▸ b) with b | b
    · exact absurd (Prod.mk.inj (Prod.mk.inj b).2).1 ne
    · exact b
  rw [openLaw, mean_bind]
  by_cases hF : Final k.D k.i (m.Opened k.kid)
  · simp only [if_pos hF, target, mean_map, mean_pure']
    refine le_trans (mean_mono _ fun s _ => show _ ≤ ind (Twin g n₀ t m K) + ind (∃ y ∈ m'.sums,
      high (plain (y.2.2 - k.sum) + restOf g K k + image A s) = high t) from ?_) ?_
    · refine (ind_mono ?_).trans (ind_or_le _ _)
      rintro ⟨kid, j, e, x, p, a, b, c, d, f⟩
      by_cases ek : kid = k.kid
      · subst ek
        obtain rfl := o.same a
        have now (v) : (planted g K n k sp s v).plant k.kid = some (K.count, v) := update_self ..
        obtain rfl := Option.some.inj ((now _).symm.trans c)
        refine .inr ⟨_, b, ?_⟩
        rw [key_sum _ _ _ _ k.sum] at f
        erw [key_new o, if_neg d] at f
        rwa [add_assoc]
      · exact .inl (old rfl ek a b ((update_of_ne ek ..).symm.trans c) d f)
    · rw [mean_add, mean_const]
      exact add_le_add le_rfl ((mean_list _ _ _ fun y => hμ _ _).trans (mul_le_mul_left (Nat.cast_le.2 hl) _))
  · simp only [if_neg hF, mean_pure]
    refine (mean_le _ fun s _ => ind_mono ?_).trans le_self_add
    rintro ⟨kid, j, e, x, p, a, b, c, d, f⟩
    exact old rfl (fun e => by rw [e] at c; exact nomatch (h.unplanted o).symm.trans c) a b c d f
/-- What is left of the risk. -/
def risk (g : Fn G) (n₀ : ℕ) (t : Vec 6 Fq) (μ : ℝ≥0∞) (s : Mem G × Kept G) : ℝ≥0∞ :=
  ind (Twin g n₀ t s.1 s.2) + (G.U - s.1.opened.length : ℕ) * (G.U * μ)
theorem Frame.risk {s s' : Mem G × Kept G} (h : Frame s s') : risk g n₀ t μ s' = risk g n₀ t μ s := by
  rw [Ending.risk, h.twin, h.1]; rfl
theorem risk_step (hI : Lasting I) (hμ : Thin G A μ) (x : Call G) {s} (hs : Inv g rho A n₀ t I s) :
    mean (atFixed g (code A (target A t n₀)) rho A x s) (fun r => risk g n₀ t μ r.2) ≤ risk g n₀ t μ s := by
  obtain ⟨m, K⟩ := s
  obtain ⟨i, h⟩ := hs
  by_cases hx : hard x
  swap
  · refine mean_le _ fun r hr => (Frame.risk ?_).le
    have c := soft_step x hx (m, K) r hr
    exact ⟨c.2.1, c.2.2.1, c.1.1.opens, c.1.1.plant⟩
  cases x with
  | finish κ sp sum => exact mean_le _ fun r hr => (frame_finish κ sp sum r hr).risk.le
  | reveal κ τ salt S L sum msg => exact mean_le _ fun r hr => (frame_reveal κ τ salt S L sum msg r hr).risk.le
  | «open» n e sum =>
    obtain ⟨K', c, law⟩ | ⟨k, m', K', o, c, hU, law⟩ := open_cases g rho A (hI.inv m i) K n e sum
    · rw [law, mean_pure]; exact (Frame.calm c.mild.1).risk.le
    · have len : m.sums.length = m.opened.length := by simpa using congrArg List.length (hI.inv m i).sums
      rw [law, mean_bind]
      refine mean_le _ fun sp _ => ?_
      rw [mean_map]
      simp only [risk, mean_add, mean_const]
      refine (add_le_add (twin_open hμ (h.mild c.mild) o (by rw [o.sums, List.length_cons]; omega) n sp) le_rfl).trans
        (le_of_eq ?_)
      rw [(Frame.calm (m := m) c.mild.1).twin, o.opened, List.length_cons, add_assoc,
        show G.U - m.opened.length = G.U - (m.opened.length + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul, add_comm (_ * μ)]
  | _ => simp [hard] at hx
/-- Two last values that the invariant orders when no other key meets the target. -/
theorem worth_twin (hI : Lasting I) (hμ : Thin G A μ) {fin fin' : φ → Mem G × Kept G → ℝ≥0∞} (one : ∀ f s, fin f s ≤ 1)
    (last : ∀ f s, Inv g rho A n₀ t I s → ¬ Twin g n₀ t s.1 s.2 → fin f s ≤ fin' f s) (p : Prog (Call G) Call.Reply φ) :
    worth (atFixed g (code A (target A t n₀)) rho A) fin p (.empty, .empty) ≤
      worth (atFixed g (code A (target A t n₀)) rho A) fin' p (.empty, .empty) + G.U ^ 2 * μ := by
  have : ∀ s, Inv g rho A n₀ t I s → worth (atFixed g (code A (target A t n₀)) rho A) fin p s ≤
      worth (atFixed g (code A (target A t n₀)) rho A) fin' p s + risk g n₀ t μ s := by
    induction p with
    | ret f =>
      intro s hs
      simp only [worth_ret]
      by_cases tw : Twin g n₀ t s.1 s.2
      · exact (one f s).trans (le_add_left (le_add_right (if_pos tw).ge))
      · exact le_add_right (last f s hs tw)
    | draw p k ih =>
      intro s hs
      rw [worth_draw, worth_draw]
      exact (mean_mono p fun b _ => ih b s hs).trans_eq (by rw [mean_add, mean_const])
    | ask x k ih =>
      intro s hs
      rw [worth_ask, worth_ask]
      refine (mean_mono _ fun r hr => ih r.1 r.2 (inv_step hI aims_target x hs r hr)).trans ?_
      rw [mean_add]; exact add_le_add le_rfl (risk_step hI hμ x hs)
  refine (this _ (inv_start hI)).trans (add_le_add le_rfl (le_of_eq ?_))
  simp [risk, Twin, Mem.empty, ind, sq, mul_assoc]
end Flurry.Ending
