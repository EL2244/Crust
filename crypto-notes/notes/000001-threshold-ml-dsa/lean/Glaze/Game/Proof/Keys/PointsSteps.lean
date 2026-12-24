import Glaze.Game.Proof.Keys.Plan
import MoulinUnaided.Proof.EngineWire.Toss
/-! # How one call of the ideal tosses changes the points that are valid -/
noncomputable section
namespace Glaze.Game.OnKeys.Marked
open Common Function Classical Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open scoped ENNReal
variable {P : Plan} {Y α β : Type} (step : Y → P.S) (view : Y → P.κ) (opens : Y → P.Id → P.Rnd) (fits : Y → P.V → Prop) (S : Set Y)

/-- Only late holders have a commitment with no opening. -/
def Fine (z : State P) : Prop := ∀ s j c, z.vowed (s, j) = some (c, none) → j ∈ P.late s
/-- Two openings of a holder that is not late share a fingerprint. -/
def Coll (z : State P) : Prop := ∃ s j r r' y y', j ∉ P.late s ∧ r ≠ r' ∧ z.com (s, j, r) = some y ∧ z.com (s, j, r') = some y' ∧ y.1 = y'.1
/-- No collision, and no point of `S` has turned valid. -/
def Quiet (z z' : State P) : Prop := ¬ Coll z' ∧ ∀ y ∈ S, Valid P step view opens fits z' y → Valid P step view opens fits z y
/-- The two states have one table of commitments and the same valid points. -/
def Level (z z' : State P) : Prop := Fine z' ∧ z'.com = z.com ∧ ∀ y, Valid P step view opens fits z' y ↔ Valid P step view opens fits z y
structure Acts (z : State P) (p : PMF (α × State P)) (w : ℕ) (ε : ℝ≥0∞) : Prop where
  keeps : ∀ r ∈ p.support, Fine r.2 ∧ (∀ y, Valid P step view opens fits z y → Valid P step view opens fits r.2 y) ∧ sz r.2.com ≤ sz z.com + w
  rare : ¬ Coll z → mean p (fun r => ind (¬ Quiet step view opens fits S z r.2)) ≤ ε
variable {step view opens fits S} {z z' : State P} {p : PMF (α × State P)} {w w' t H : ℕ} {ε ε' : ℝ≥0∞}

theorem coll_congr (e : z'.com = z.com) : Coll z' ↔ Coll z := by unfold Coll; rw [e]
theorem level_of (h : Fine z) (a : z'.com = z.com) (b : z'.vowed = z.vowed) (c : z'.done = z.done) : Level step view opens fits z z' :=
  ⟨fun s j x e => h s j x (b ▸ e), a, fun y => by unfold Valid; rw [a, b, c]⟩
theorem Acts.mono (h : Acts step view opens fits S z p w ε) (a : w ≤ w') (b : ε ≤ ε') : Acts step view opens fits S z p w' ε' :=
  ⟨fun r hr => ⟨(h.keeps r hr).1, (h.keeps r hr).2.1, (h.keeps r hr).2.2.trans (by gcongr)⟩, fun c => (h.rare c).trans b⟩
theorem Acts.still (h : ∀ r ∈ p.support, Level step view opens fits z r.2) : Acts step view opens fits S z p 0 0 :=
  ⟨fun r hr => ⟨(h r hr).1, fun y => ((h r hr).2.2 y).2, by rw [(h r hr).2.1]; exact le_self_add⟩, fun c => mean_le _ fun r hr =>
    (ind_neg (not_not.2 ⟨fun d => c ((coll_congr (h r hr).2.1).1 d), fun y _ => ((h r hr).2.2 y).1⟩)).le⟩
theorem Acts.pure (h : Fine z) (a : α) : Acts step view opens fits S z (.pure (a, z)) 0 0 :=
  .still fun _ hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact level_of h rfl rfl rfl
theorem Acts.bind {f : α × State P → PMF (β × State P)} (h : Acts step view opens fits S z p w ε)
    (hf : ∀ r ∈ p.support, Acts step view opens fits S r.2 (f r) w' ε') : Acts step view opens fits S z (p.bind f) (w + w') (ε + ε') := by
  refine ⟨fun r hr => ?_, fun c => ?_⟩
  · obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨-, b, c⟩ := h.keeps a ha
    obtain ⟨a', b', c'⟩ := (hf a ha).keeps r hr
    exact ⟨a', fun y v => b' y (b y v), c'.trans (by rw [Nat.cast_add, ← add_assoc]; gcongr)⟩
  · rw [mean_bind]
    refine (mean_le_add_bad _ (B := fun a => ¬ Quiet step view opens fits S z a.2) (g' := fun _ => ε') (fun _ => mean_ind_le_one ..)
      fun a ha g => ?_).trans ?_
    · have g := not_not.1 g
      exact (mean_ind_mono _ fun r _ => mt fun q => ⟨q.1, fun y m v => g.2 y m (q.2 y m v)⟩).trans ((hf a ha).rare g.1)
    · rw [mean_const, add_comm]; exact add_le_add_left (h.rare c) _
theorem Acts.draw {γ : Type} (μ : PMF γ) {f : γ → PMF (α × State P)} (h : ∀ b, Acts step view opens fits S z (f b) w ε) :
    Acts step view opens fits S z (μ.bind f) w ε :=
  ⟨fun r hr => by obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (h b).keeps r hr,
    fun c => by rw [mean_bind]; exact mean_le _ fun b _ => (h b).rare c⟩

theorem acts_com (h : Fine z) (ht : sz z.com + 1 ≤ t) (s j r) : Acts step view opens fits S z (Tosses.hash (.commit s j r) z) 1 (phi P t) := by
  refine ⟨fun a ha => ?_, fun c => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    refine ⟨h, fun y ⟨i, c, v, l, o, d, f, m⟩ => ⟨i, c, v, l, o, d, f, fun j' hj ne => ?_⟩, sz_value hb⟩
    obtain ⟨pad, e⟩ := m j' hj ne
    exact ⟨pad, value_keeps hb e⟩
  · rw [Tosses.hash, mean_map]
    cases e : z.com (s, j, r) with
    | some y => rw [value_some_t e, mean_pure, ind_neg (not_not.2 ⟨c, fun _ _ => id⟩)]; exact zero_le
    | none =>
      rw [value_none_t e, mean_map]
      refine (mean_ind_mono _ fun x _ nq => by_contra fun miss => nq ⟨?_, ?_⟩).trans (mean_seen (s := s) (j := j) ht)
      · rintro ⟨s', j', r₁, r₂, y₁, y₂, l, ne, e₁, e₂, f⟩
        rcases com_cases e₁ with ⟨a, rfl⟩ | ⟨-, a⟩ <;> rcases com_cases e₂ with ⟨b, rfl⟩ | ⟨-, b⟩
        · cases a; cases b; exact ne rfl
        · cases a; exact miss (.inl ⟨_, _, b, f.symm⟩)
        · cases b; exact miss (.inl ⟨_, _, a, f⟩)
        · exact c ⟨_, _, _, _, _, _, l, ne, a, b, f⟩
      · rintro y - ⟨i, c, v, l, o, d, f, m⟩
        refine ⟨i, c, v, l, o, d, f, fun j' hj ne => ?_⟩
        obtain ⟨pad, e'⟩ := m j' hj ne
        rcases com_cases e' with ⟨a, b⟩ | ⟨-, a⟩
        · obtain ⟨a₁, a₂⟩ := Prod.mk.inj a
          obtain ⟨a₂, -⟩ := Prod.mk.inj a₂
          subst a₁ a₂
          exact absurd (.inr (.inr ⟨_, _, d, by rw [← b]⟩)) miss
        · exact ⟨pad, a⟩
theorem acts_total {s k r} (l : List P.Id) (m) (h : Fine z) (ht : sz z.com + l.length ≤ t) :
    Acts step view opens fits S z (Tosses.total s k r l m z) l.length (l.length * phi P t) := by
  induction l generalizing m z with
  | nil => exact (Acts.pure h _).mono le_rfl zero_le
  | cons j l ih =>
    have len : ((j :: l).length : ℕ∞) = 1 + l.length := by rw [List.length_cons]; push_cast; rw [add_comm]
    have one := acts_com (step := step) (view := view) (opens := opens) (fits := fits) (S := S) h
      (le_trans (by rw [len, ← add_assoc]; exact le_self_add) ht) s j (r j)
    rw [Tosses.total]
    refine (one.bind (w' := l.length) (ε' := l.length * phi P t) fun a ha => ?_).mono (by rw [List.length_cons, add_comm])
      (by rw [List.length_cons]; push_cast; rw [add_mul, one_mul, add_comm])
    obtain ⟨f, -, sz'⟩ := one.keeps a ha
    dsimp only
    split_ifs
    · exact ih _ f (le_trans (by rw [len, ← add_assoc]; exact add_le_add_left sz' _) ht)
    · exact (Acts.pure f _).mono (Nat.zero_le _) zero_le
theorem acts_expand (h : Fine z) (s m) : Acts step view opens fits S z (Tosses.expand s m z) 0 0 :=
  .still fun _ hr => by rw [(mem_expand hr).1]; exact level_of h rfl rfl rfl
theorem level_vowed (h : Fine z) {s j c o} (new : z.vowed (s, j) = none) (ok : o = none ↔ j ∈ P.late s) :
    Level step view opens fits z { z with vowed := update z.vowed (s, j) (some (c, o)) } := by
  refine ⟨fun s' j' c' e => ?_, rfl, fun y => ⟨fun ⟨i, c', v, l, e, d⟩ => ⟨i, c', v, l, ?_, d⟩, fun ⟨i, c', v, l, e, d⟩ => ⟨i, c', v, l, ?_, d⟩⟩⟩
  · by_cases a : (s', j') = (s, j)
    · cases a; dsimp only at e; rw [update_self] at e; cases e; exact ok.1 rfl
    · exact h _ _ _ ((update_of_ne a ..).symm.trans e)
  · by_cases a : (step y, i) = (s, j)
    · obtain ⟨a₁, a₂⟩ := Prod.mk.inj a
      subst a₁ a₂
      dsimp only at e; rw [update_self] at e
      have := ok.2 (l ▸ mem_singleton_self _)
      subst this; cases e
    · exact (update_of_ne a ..).symm.trans e
  · exact (update_of_ne (fun a => by rw [a, new] at e; cases e) ..).trans e
/-- A late opening touches one step alone. -/
theorem opened_other {s j c r pad} (a : z'.com = update z.com (s, j, r) (some (c.1, pad))) (b : z'.vowed = update z.vowed (s, j) (some (c, some r)))
    (e : z'.done = z.done ∨ ∃ d, z'.done = update z.done s d) {y} (ne : step y ≠ s) :
    Valid P step view opens fits z' y ↔ Valid P step view opens fits z y := by
  have a' (j') : z'.com (step y, j', opens y j') = z.com (step y, j', opens y j') := by
    rw [a]; exact update_of_ne (fun c => ne (congrArg Prod.fst c)) ..
  have b' (i) : z'.vowed (step y, i) = z.vowed (step y, i) := by rw [b]; exact update_of_ne (fun c => ne (congrArg Prod.fst c)) ..
  have e' : z'.done (step y) = z.done (step y) := by
    rcases e with e | ⟨_, e⟩ <;> rw [e]
    exact update_of_ne ne ..
  simp only [Valid, a', b', e']
theorem acts_opening (h : Fine z) (hS : S.encard ≤ H) {s j c} (e : z.vowed (s, j) = some (c, none)) (k v u) :
    Acts step view opens fits S z (Tosses.opening s j k c v u z) 1 (H / Fintype.card P.Rnd) := by
  have late := h _ _ _ e
  have key (r pad) {z' : State P} (a : z'.com = update z.com (s, j, r) (some (c.1, pad)))
      (b : z'.vowed = update z.vowed (s, j) (some (c, some r))) (e' : z'.done = z.done ∨ ∃ d, z'.done = update z.done s d) :
      (Fine z' ∧ (∀ y, Valid P step view opens fits z y → Valid P step view opens fits z' y) ∧ sz z'.com ≤ sz z.com + (1 : ℕ)) ∧
      (¬ Coll z → r ∉ (opens · j) '' S → Quiet step view opens fits S z z') := by
    refine ⟨⟨fun s' j' c' x => ?_, fun y v => (opened_other a b e' ?_).2 v, a ▸ sz_update ..⟩, fun nc miss => ⟨?_, fun y m v => (opened_other a b e' ?_).1 v⟩⟩
    · rw [b] at x
      by_cases q : (s', j') = (s, j)
      · cases q; rw [update_self] at x; cases x
      · exact h _ _ _ ((update_of_ne q ..).symm.trans x)
    · rintro rfl
      obtain ⟨i, c', -, l, o, -⟩ := v
      rw [l, mem_singleton] at late
      rw [← late, e] at o; cases o
    · rintro ⟨s', j', r₁, r₂, y₁, y₂, l, ne, e₁, e₂, f⟩
      have q (r') : (s', j', r') ≠ (s, j, r) := fun q => by cases q; exact l late
      rw [a, update_of_ne (q _)] at e₁ e₂
      exact nc ⟨_, _, _, _, _, _, l, ne, e₁, e₂, f⟩
    · rintro rfl
      obtain ⟨i, c', -, l, o, -⟩ := v
      rw [l, mem_singleton] at late
      rw [← late, b, update_self] at o
      exact miss ⟨y, m, (Option.some.inj (Prod.mk.inj (Option.some.inj o)).2).symm⟩
  rw [opening_eq]
  refine ⟨fun a ha => ?_, fun nc => ?_⟩
  · obtain ⟨r, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨pad, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    dsimp only
    split_ifs
    all_goals
      apply And.left; apply key r pad
      exacts [rfl, rfl, by first | exact .inr ⟨_, rfl⟩ | exact .inl rfl]
  · rw [mean_bind]
    refine le_trans (mean_mono _ fun r _ => ?_) (mean_unif_set ((opens · j) '' S) H ((Set.encard_image_le ..).trans hS))
    rw [mean_map]
    refine mean_le _ fun pad _ => ind_mono fun b => by_contra fun miss => b ?_
    clear b
    dsimp only
    split_ifs
    all_goals
      revert nc miss; apply And.right; apply key r pad
      exacts [rfl, rfl, by first | exact .inr ⟨_, rfl⟩ | exact .inl rfl]
/-- Marks the steps of honest parties. -/
def isStep : Call P → Bool | .G _ => false | _ => true
theorem acts_host (x : Call P) (h : Fine z) (ht : sz z.com + Tosses.weight x ≤ t) (hS : S.encard ≤ H) :
    Acts step view opens fits S z (host false x z) (Tosses.weight x) (Tosses.weight x * phi P t + (isStep x).toNat * (H / Fintype.card P.Rnd)) := by
  have w : (1 : ℝ≥0∞) ≤ Tosses.weight x := by exact_mod_cast one_le_weight x
  have h1 : sz z.com + 1 ≤ t := le_trans (by gcongr; exact_mod_cast one_le_weight x) ht
  have up : phi P t ≤ Tosses.weight x * phi P t + (isStep x).toNat * (H / Fintype.card P.Rnd) := (le_mul_of_one_le_left zero_le w).trans le_self_add
  cases x with
  | G x =>
    cases x with
    | commit s j r => exact (acts_com h h1 s j r).mono le_rfl up
    | toss s m => exact (Acts.still fun a ha => by
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        exact level_of h rfl rfl rfl).mono (Nat.zero_le _) zero_le
    | crs m => exact (Acts.still fun a ha => by
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        exact level_of h rfl rfl rfl).mono (Nat.zero_le _) zero_le
  | read s k r =>
    have len : ((P.who s).sort (· ≤ ·)).length ≤ Tosses.weight (.read s k r) := (length_who s).trans (Nat.le_add_right ..)
    have one := acts_total (step := step) (view := view) (opens := opens) (fits := fits) (S := S) (s := s) (k := k) (r := r)
      ((P.who s).sort (· ≤ ·)) 0 h (le_trans (by gcongr) ht)
    refine (one.bind (w' := 0) (ε' := 0) fun a ha => ?_).mono len
      (by rw [add_zero]; exact le_trans (by gcongr) le_self_add)
    have f := (one.keeps a ha).1
    split
    · exact .pure f _
    · split_ifs
      exacts [.pure f _, acts_expand f ..]
    · exact acts_expand f ..
  | reveal s j k =>
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> simp only [host, e]
    · exact (Acts.pure h _).mono (Nat.zero_le _) zero_le
    · exact (Acts.draw _ fun v => .draw _ fun u => acts_opening h hS e k v u).mono (one_le_weight _)
        (le_trans (by simp [isStep]) le_add_self)
    · exact (Acts.pure h _).mono (Nat.zero_le _) zero_le
  | commit s j =>
    rcases e : z.vowed (s, j) with _ | c
    swap
    · simp only [host, e]; exact (Acts.pure h _).mono (Nat.zero_le _) zero_le
    by_cases l : j ∈ P.late s
    · simp only [host, e, l, not_true, or_false, Bool.false_eq_true, if_false]
      exact (Acts.still fun a ha => by
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        exact level_vowed h e (iff_of_true rfl l)).mono (Nat.zero_le _) zero_le
    · simp only [host, e, l, not_false_eq_true, or_true, if_true, vow_eq]
      refine (Acts.draw _ fun x => .draw _ fun r => (acts_com h h1 s j r).bind (w' := 0) (ε' := 0) fun a ha => .still fun b hb => ?_).mono
        (one_le_weight _) (by rw [add_zero]; exact up)
      cases (PMF.mem_support_pure_iff ..).1 hb
      exact level_vowed ((acts_com (step := step) (view := view) (opens := opens) (fits := fits) (S := S) h h1 s j r).keeps a ha).1
        ((congrFun (mem_hash ha).1 _).trans e) (iff_of_false nofun l)

end Glaze.Game.OnKeys.Marked
