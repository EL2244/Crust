import Adaptive.Tables.Proof.NamedTally
import Adaptive.Tables.Proof.Watch
/-! # The run that reads one query: its sum over queries, its counts and its moves -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset
open Textbook (M measure)
open Weak (scale trial)
open scoped ENNReal
variable {Q G G' α β σ τ ε : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) (h : (x : Q) → σ → Prog G RG (R x × σ))
variable {o c c' : Q → Bool} {L C : σ → Q → Prop} {w : ℝ} {b : Bool}

theorem fm_pick_pass {l f} {k : Tree S Q R α} {s i} (hi : ¬ (b ∧ i < l.card)) {φ : Option (Set Q × σ) → ℝ≥0∞} (h₀ : φ none = 0) (ψ e) :
    fm E val (pick h b c L C w (.layer l f k) s i) φ ψ e = fm E val (pick h b c L C w k s (if b then i - l.card else i)) φ
      (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) e := by
  rw [pick, dif_neg hi, fm_act, Fin.sum_univ_two]
  simp only [fm_layer, fm_ret, h₀, zero_mul, add_zero, Weak.trial_zero]
theorem fm_pick_read {l f} {k : Tree S Q R α} {s i} (hi : b ∧ i < l.card) (W : σ → Q → Prop) (ψ e) :
    fm E val (pick h b c L C w (.layer l f k) s i) (met W) ψ e = M (cut (Meets (W s) {l.orderEmbOfFin rfl ⟨i, hi.2⟩} f) ψ) := by
  rw [pick, dif_pos hi, fm_act]
  simp only [fm_ret]
  exact Weak.measure_met_any W _ f s ψ
/-- The number of sets that hold the call. -/
def among {ι : Type} [Fintype ι] (W : ι → σ → Q → Prop) (s : σ) (x : Q) : ℕ := (Finset.univ.filter fun j => W j s x).card
theorem load_among {ι : Type} [Fintype ι] (W : ι → σ → Q → Prop) (s : σ) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (ψ) :
    ∑ u ∈ l, ∑ j, M (cut (Meets (W j s) {u} f) ψ) = load (among W s) l f ψ := by
  simp only [load, M_sum, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := l)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have m (j) : Meets (W j s) {u} f z ↔ Asks (W j s) (f (z.1 u)) := by simp [Meets]
  simp only [cut, m]
  cases f (z.1 u) with
  | ask x k =>
    have a (j) : Asks (W j s) (.ask x k : Prog Q R S.V) ↔ W j s x := ⟨fun ⟨_, _, e, c⟩ => by cases e; exact c, fun c => ⟨x, k, rfl, c⟩⟩
    simp only [a, countAt, among, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  | ret a => simp [countAt, Asks]
  | draw p k => simp [countAt, Asks]
theorem pick_sum {ι : Type} [Fintype ι] {W : ι → σ → Q → Prop} (hW : ∀ j s x, W j s x → c x) {t : Tree S Q R α} {q d n}
    (hc : t.Caps c (Law.Plain o · 1) q d n) (N : ℕ) (hN : many b q n ≤ N) (ψ s e) :
    ∑ i ∈ Finset.range N, ∑ j, fm E val (pick h b c L C w t s i) (met (W j)) ψ e = tal E val h b (among W) L C w t ψ s e := by
  induction t generalizing q d n N ψ s e with
  | ret a => simp [pick, fm_ret, met_none, tal]
  | draw p k ih =>
    simp only [pick, fm_draw, tal, ← wsum_fin, ← Textbook.wsum_sum]
    exact le_antisymm (wsum_le fun y hy => (ih y (hc y hy) N hN ψ s e).le) (wsum_le fun y hy => (ih y (hc y hy) N hN ψ s e).ge)
  | ask x k ih =>
    have rest (N : ℕ) (hN : many b q (n - (c x).toNat) ≤ N) : ∑ i ∈ Finset.range N, ∑ j, fm E val (if C s x then .ret none else
        after (h x s) fun r => pick h b c L C w (k r.1) r.2 i) (met (W j)) ψ e =
        if C s x then 0 else ∑' r, lawWith E (h x s) e r * tal E val h b (among W) L C w (k r.1.1) ψ r.1.2 r.2 := by
      split_ifs
      · simp [fm_ret, met_none]
      · simp only [fm_after, ← wsum_fin, ← Textbook.wsum_sum]
        exact tsum_congr fun r => congrArg _ (ih _ (hc.2 _) N hN ψ _ _)
    by_cases g : ¬ b ∧ c x
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := Nat.exists_eq_succ_of_ne_zero (by
        have := hc.1; simp only [many, g.1, g.2, Bool.toNat_true, Bool.false_eq_true, if_false] at this hN; omega)
      rw [Finset.sum_range_succ', tal, if_neg g.1, add_comm, ← rest N (by
        simp only [many, g.1, g.2, Bool.toNat_true, Bool.false_eq_true, if_false] at hN ⊢; omega)]
      congr 1
      · simp only [pick, g.1, g.2, Bool.false_eq_true, not_false_eq_true, and_self, if_true, fm_ret, ← Finset.sum_mul, among,
          Finset.card_filter, Nat.cast_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by simp [met, Textbook.ind]
      · simp [pick, g.1, g.2]
    · have z : (if b then 0 else (among W s x : ℝ≥0∞) * M ψ) = 0 := by
        split_ifs with a; · rfl
        have : among W s x = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ u => g ⟨a, hW j s x u⟩)
        simp [this]
      rw [tal, z, zero_add, ← rest N (le_trans (by cases b <;> simp [many]) hN)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pick, if_neg fun u => g ⟨u.1, u.2.1⟩, if_neg g]
  | act m op k ih =>
    simp only [pick, fm_act, tal]
    rw [← Finset.sum_congr rfl fun i _ => ih i (hc.2 i) N hN (op i *ᵥ ψ) s e, Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  | layer l f k ih =>
    cases b
    · rw [tal, if_neg (by simp), zero_add, ← ih hc.2.2.2 N hN]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => fm_pick_pass E val h (by simp) met_none ψ e
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (hc.2.1.trans hN)
      rw [Finset.sum_range_add, tal, if_pos rfl, ← ih hc.2.2.2 N (by simp only [many, if_true] at hN ⊢; omega), ← load_among]
      congr 1
      · rw [Finset.sum_range, ← Finset.sum_coe_sort l, ← (l.orderIsoOfFin rfl).toEquiv.sum_comp]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => fm_pick_read E val h ⟨rfl, i.2⟩ _ ψ e
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [fm_pick_pass E val h (by simp) met_none]; simp

theorem caps_pick (h0 : 0 ≤ w) (h1 : w ≤ 1) {t : Tree S Q R α} {ok ok' q d n} (ht : t.Caps c' ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s i) : (pick h b c L C w t s i).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s i q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s i
  | ask x k ih =>
    rw [pick]; split_ifs
    any_goals trivial
    all_goals exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2 _
  | act m op k ih => exact ⟨ht.1, fun j => ih j (ht.2 j) s i⟩
  | layer l f k ih =>
    rw [pick]; split
    · exact ⟨Textbook.measure_keeps, fun _ => trivial⟩
    refine ⟨Weak.trial_keeps h0 h1 _, fun j => ?_⟩
    match j with
    | 0 => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s _⟩
    | 1 => trivial
theorem calls_pick {mark : G → Bool} (fin : α → σ → Prog G RG β) (t : Tree S Q R α) (s i) {N}
    (u : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (pick h b c L C w t s i).skel N := by
  induction t generalizing s N i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s i (u b hb)
  | ask x k ih =>
    rw [pick]; split_ifs
    any_goals trivial
    all_goals
      rw [skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ u)).imp fun r _ u => ih r.1 r.2 _ u)
  | act m op k ih => exact fun o ho => ih o s i (u o ho)
  | layer l f k ih =>
    rw [pick]; split
    · exact fun _ _ => trivial
    intro j _
    match j with
    | 0 => exact ih s _ u
    | 1 => trivial
theorem pick_via (g : (y : G) → Prog G' RG' (RG y)) (t : Tree S Q R α) (s i ψ) :
    ((pick h b c L C w t s i).shadow ψ).via g = (pick (fun x s => (h x s).via g) b c L C w t s i).shadow ψ := by
  induction t generalizing s i ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s i ψ)
  | ask x k ih =>
    simp only [pick]; split_ifs
    any_goals rfl
    all_goals simp only [shadow_after, Textbook.via_bind, ih]
  | act k op f ih => exact congrArg (Prog.draw _) (funext fun b => ih b s i _)
  | layer l f k ih =>
    simp only [pick]; split
    · rfl
    refine congrArg (Prog.draw _) (funext fun j => ?_)
    match j with
    | 0 => simp only [Tree.shadow, every, via_bind, via_map, via_each, via_serve, ih]
    | 1 => rfl
theorem pick_rel {h' : (x : Q) → τ → Prog G RG (R x × τ)} {L' C' : τ → Q → Prop} {t : Tree S Q R α} {q d n : ℕ}
    (Rel : τ → σ → Prop) (hm : ∀ u s, Rel u s → ∀ x, (L' u x ↔ L s x) ∧ (C' u x ↔ C s x))
    (hh : ∀ u s x, Rel u s → (o x ∨ ¬ C s x) → ∃ p : Prog G RG (R x × τ × σ), Leaves (fun y => Rel y.2.1 y.2.2) p ∧
      h' x u = (fun y => (y.1, y.2.1)) <$> p ∧ h x s = (fun y => (y.1, y.2.2)) <$> p)
    {φ : Option (Set Q × σ) → ℝ≥0∞} {φ' : Option (Set Q × τ) → ℝ≥0∞} (hn : φ none = 0) (hn' : φ' none = 0)
    (hs : ∀ X u s, Rel u s → φ' (some (X, u)) = φ (some (X, s)))
    (hc : t.Caps c' (Law.Plain o · 1) q d n) (ψ u s i e) (rel : Rel u s) :
    fm E val (pick h' b c L' C' w t u i) φ' ψ e = fm E val (pick h b c L C w t s i) φ ψ e := by
  induction t generalizing q d n ψ u s i e with
  | ret a => simp only [pick, fm_ret, hn, hn']
  | draw p k ih =>
    exact le_antisymm (wsum_le fun y hy => (ih y (hc y hy) ψ u s i e rel).le) (wsum_le fun y hy => (ih y (hc y hy) ψ u s i e rel).ge)
  | ask x k ih =>
    simp only [pick, (hm u s rel x).2]
    generalize (if ¬ b ∧ c x then i - 1 else i) = i'
    split_ifs with a g
    · simp only [fm_ret, hs _ u s rel]
    · simp only [fm_ret, hn, hn']
    obtain ⟨p, lv, e₁, e₂⟩ := hh u s x rel (.inr g)
    rw [e₁, e₂, after_map, after_map, fm_after, fm_after]
    have (y) (hy : lawWith E p e y ≠ 0) := ih y.1.1 (hc.2 _) ψ _ _ i' y.2 (of_leaves lv E e y hy)
    exact le_antisymm (wsum_le fun y hy => (this y hy).le) (wsum_le fun y hy => (this y hy).ge)
  | act k op f ih => simp only [pick, fm_act]; exact Finset.sum_congr rfl fun j _ => ih j (hc.2 j) _ u s i e rel
  | layer l f k ih =>
    by_cases hi : b ∧ i < l.card
    · simp only [pick, dif_pos hi, fm_act, fm_ret, hs _ u s rel]
    have a : adds val h' f u e = adds val h f s e := funext fun x => congrArg (val e) (by
      rcases plain_one (hc.1 x) with ⟨b, e'⟩ | ⟨y, g, oy, e'⟩
      · rw [e']; rfl
      · obtain ⟨p, -, e₁, e₂⟩ := hh u s y rel (.inl oy)
        simp only [e', Prog.serve, e₁, e₂, Law.map_eq, Law.bind_assoc, Prog.bind])
    have m₁ : Meets (L' u) l f = Meets (L s) l f := funext fun z => propext (meets_iff (fun x => (hm u s rel x).1) l f z)
    rw [fm_pick_pass E val h hi hn, fm_pick_pass E val h' hi hn', a, m₁, ih hc.2.2.2 _ u s _ e rel]
end Adaptive.Tables
