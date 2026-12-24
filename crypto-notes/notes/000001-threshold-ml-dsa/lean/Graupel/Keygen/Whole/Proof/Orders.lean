import Graupel.Keygen.Whole.Proof.Step
/-! # Key generation: the order of a run -/
noncomputable section
namespace Graupel.Keygen.Whole.Order
open Classical Finset Function Common Common.Threshold
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {s s' : Run} {t t' : Answers} {i j : Party} {ι : ℕ} {u v v' w : View}
  {x : Reply}

/-! ## Facts at one state -/
theorem orderly_mono (g : Grows t t') (h : Orderly T N C loads s t) : Orderly T N C loads s t' :=
  { h with next := fun j ι v' hι e => let ⟨v, e₁, e₂, e₃⟩ := h.next j ι v' hι e; ⟨v, e₁, next_mono g e₂, e₃⟩ }
theorem unsent (h : Orderly T N C loads s t) (h₀ : s.round j ≠ 0) (hι : s.round j < ι) : s.sent j ι = none := by
  rcases e : s.sent j ι with _ | v
  · rfl
  · have := h.range j ι v e; omega
theorem view_sent (h : Orderly T N C loads s t) (hi : i ∈ honest N C) (h₁ : 23 ≤ s.round i) (h₂ : s.round i ≤ 31) :
    s.sent i (s.round i) = some (s.view i) := by
  have := (h.now i hi h₁).2
  rw [min_eq_left h₂] at this
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 this
  rw [Run.view, e]; rfl
theorem view_start (h : Orderly T N C loads s t) (hi : s.round i = 22) : s.view i = .start := by
  rcases e : s.sent i (s.round i) with _ | v
  · rw [Run.view, e]; rfl
  · have := h.range i _ v e; omega
theorem points_congr (hd : s'.draws = s.draws) (hs : s'.streams = s.streams) (hn : s'.named = s.named) (he : s'.extra = s.extra) :
    s'.points T N C = s.points T N C := by
  unfold Run.points Run.dealing; rw [hd, hs, hn, he]
theorem passes_congr (hd : s'.draws = s.draws) (he : ∀ κ u, s.Echo N C κ u → s'.Echo N C κ u)
    (hp : ι = 29 → s'.points T N C = s.points T N C) (hm : ι = 31 → s'.pads = s.pads)
    (h : s.Passes T N C loads j v v' ι) : s'.Passes T N C loads j v v' ι := by
  unfold Run.Passes at h ⊢
  split at h
  · exact h
  · exact h
  · rw [hd]; exact h
  · exact h
  · exact ⟨he _ _ h.1, h.2⟩
  · rw [hp rfl]; exact h
  · exact he _ _ h
  · rw [hm rfl]; exact ⟨he _ _ h.1, h.2⟩
  · trivial
/-- A party that has sent in round 29 has seen the echo of round 28. -/
theorem echo_of_sent (h : Orderly T N C loads s t) (e : s.sent j 29 = some v) : ∃ u, s.Echo N C 28 u :=
  let ⟨u, _, _, hu⟩ := h.next j 28 v (by omega) e; ⟨u, hu.1⟩
theorem share_padName (e : v.padName ι = v'.padName ι) : s.share T j v ι = s.share T j v' ι := by
  unfold View.padName at e
  split_ifs at e with hι
  · subst hι
    have : ∀ y : View, s.share T j y 31 = s.share T j { y with commits := 0 } 31 := fun _ => rfl
    rw [this v, this v', e]
  · rw [e]
theorem update_twice {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (a a' : α) (b b' : β) (c : γ) :
    update f a (update (f a) b c) a' b' = if a' = a ∧ b' = b then c else f a' b' := by
  by_cases ha : a' = a
  · subst ha; by_cases hb : b' = b <;> simp [hb]
  · simp [ha]

/-! ## The order holds at the start and after each answer -/
theorem orderly_blank (hs : ∀ j ι, s.sent j ι = none) (hr : ∀ j, s.round j ≤ 22) (h₀ : s.stored = none) :
    Orderly T N C loads s t where
  range j ι v e := by simp [hs] at e
  now j _ h := by have := hr j; omega
  first j v e := by simp [hs] at e
  next j ι v' _ e := by simp [hs] at e
  pads ι v h := by
    have : honest N C = ∅ := eq_empty_of_forall_notMem fun j hj => by simpa [hs] using h j hj
    rw [this, sum_empty, sum_empty]
  stored j _ h := by have := hr j; omega
  someone h := by simp [h₀] at h
theorem orderly_failed (h : Orderly T N C loads s t) (hi : s.round i ≠ 32) :
    Orderly T N C loads { s with round := update s.round i 0 } t where
  range j ι v e := by
    have := h.range j ι v e
    by_cases hj : j = i
    · subst hj; simp only [update_self]; tauto
    · simpa only [update_of_ne hj] using this
  now j hj := by
    by_cases e : j = i
    · subst e; simp only [update_self]; omega
    · simpa only [update_of_ne e] using h.now j hj
  first := h.first
  next j ι v' hι e := let ⟨v, e₁, e₂, e₃⟩ := h.next j ι v' hι e
    ⟨v, e₁, e₂, passes_congr (s := s) rfl (fun _ _ => id) (fun _ => rfl) (fun _ => rfl) e₃⟩
  pads := h.pads
  stored j hj e := by
    by_cases e' : j = i
    · subst e'; simp at e
    · simp only [update_of_ne e'] at e; exact h.stored j hj e
  someone e := by
    obtain ⟨j, hj, e⟩ := h.someone e
    have : j ≠ i := fun e' => hi (e' ▸ e)
    exact ⟨j, hj, by simpa only [update_of_ne this] using e⟩
theorem orderly_stored (h : Orderly T N C loads s t) (hi : i ∈ honest N C) (hι : s.round i = 31)
    (hp : s.Passes T N C loads i (s.view i) (s.view i) 31) (y : Digest × (Party × Party → Key)) :
    Orderly T N C loads { s with round := update s.round i 32, stored := some y } t := by
  have hv : s.sent i 31 = some (s.view i) := hι ▸ view_sent h hi (by omega) (by omega)
  refine ⟨fun j ι v e => ?_, fun j hj => ?_, h.first, fun j ι v' hι e => ?_, h.pads, fun j hj e => ⟨rfl, ?_⟩,
    fun _ => ⟨i, hi, update_self ..⟩⟩
  · have := h.range j ι v e
    by_cases hj : j = i
    · subst hj; simp only [update_self]; exact ⟨hi, by omega, by omega, by omega⟩
    · simpa only [update_of_ne hj] using this
  · by_cases e : j = i
    · subst e; simp [hv]
    · simpa only [update_of_ne e] using h.now j hj
  · obtain ⟨v, e₁, e₂, e₃⟩ := h.next j ι v' hι e
    exact ⟨v, e₁, e₂, passes_congr (s := s) rfl (fun _ _ => id) (fun _ => rfl) (fun _ => rfl) e₃⟩
  · by_cases e' : j = i
    · subst e'; exact ⟨_, hv, hp⟩
    · simp only [update_of_ne e'] at e; exact (h.stored j hj e).2
theorem orderly_sent (h : Orderly T N C loads s t) (hi : i ∈ honest N C) (ht : Takes t (s.view i) (s.round i) x v')
    (hι : s.round i ≠ 31) (hp : s.Passes T N C loads i (s.view i) v' (s.round i)) (y : Padded) :
    Orderly T N C loads ((s.note i x).send T N C i (s.round i + 1) v' y).2 t := by
  have hr := ht.range
  set s' := ((s.note i x).send T N C i (s.round i + 1) v' y).2 with hs'
  have sent : ∀ j κ, s'.sent j κ = if j = i ∧ κ = s.round i + 1 then some v' else s.sent j κ := fun j κ => by
    rw [hs', send_sent, note_sent, update_twice]
  have round : s'.round = update s.round i (s.round i + 1) := by rw [hs', send_round, note_round]
  have fresh : s.sent i (s.round i + 1) = none := unsent h (by omega) (by omega)
  have keep : ∀ j κ u, s.sent j κ = some u → s'.sent j κ = some u := fun j κ u e => by
    rw [sent, if_neg, e]; rintro ⟨rfl, rfl⟩; rw [fresh] at e; cases e
  have echo : ∀ κ u, s.Echo N C κ u → s'.Echo N C κ u := fun κ u e j hj => keep j κ u (e j hj)
  have draws : s'.draws = s.draws := by rw [hs', send_draws, note_draws]
  have points : 25 ≤ s.round i → s'.points T N C = s.points T N C := fun l =>
    points_congr draws (by rw [hs', send_streams, note_streams]) (ht.named (by omega) s i) (ht.extra (by omega) s i)
  have open' : ∀ j ∈ honest N C, s.round j ≠ 32 := fun j hj e => by
    obtain ⟨-, u, -, hu, -⟩ := h.stored j hj e
    have := h.range i 31 u (hu i hi); omega
  refine ⟨fun j κ u e => ?_, fun j hj => ?_, fun j u e => ?_, fun j κ u hκ e => ?_, fun κ u hu => ?_, fun j hj e => ?_,
    fun e => ?_⟩
  · rw [sent] at e; rw [round]
    split_ifs at e with c
    · obtain ⟨rfl, rfl⟩ := c; rw [update_self]; exact ⟨hi, by omega, by omega, .inr le_rfl⟩
    · have := h.range j κ u e
      by_cases hj : j = i
      · subst hj; rw [update_self]; exact ⟨hi, by omega, by omega, by omega⟩
      · rwa [update_of_ne hj]
  · rw [round, sent]
    by_cases e : j = i
    · subst e; rw [update_self, min_eq_left (by omega), if_pos ⟨rfl, rfl⟩]; exact fun _ => ⟨by omega, rfl⟩
    · rw [update_of_ne e, if_neg fun c => e c.1]; exact h.now j hj
  · rw [sent] at e
    split_ifs at e with c
    · have h22 : s.round i = 22 := by omega
      rw [h22] at ht; cases e; cases ht; exact view_start h h22
    · exact h.first j u e
  · rw [sent] at e
    split_ifs at e with c
    · obtain ⟨rfl, c⟩ := c
      obtain rfl : κ = s.round j := by omega
      cases e
      exact ⟨_, keep _ _ _ (view_sent h hi hκ hr.2), ht.next,
        passes_congr draws echo (fun _ => points (by omega)) (fun e => absurd e hι) hp⟩
    · obtain ⟨v, e₁, e₂, e₃⟩ := h.next j κ u hκ e
      refine ⟨v, keep _ _ _ e₁, e₂, passes_congr draws echo (fun c => points ?_) (fun c => ?_) e₃⟩
      · obtain ⟨u, hu⟩ := echo_of_sent h (c ▸ e₁)
        have := h.range i 28 u (hu i hi); omega
      · have := h.range j _ u e; omega
  · have share : s'.share T = s.share T := by rw [hs', send_share, note_share]
    have pads : ∀ j κ, s'.pads j κ =
        if j = i ∧ κ = s.round i + 1 then padded T N C (s.note i x) i (s.round i + 1) v' y else s.pads j κ := fun j κ => by
      rw [hs', send_pads, note_pads, update_twice]
    rw [share]
    by_cases c : κ = s.round i + 1
    · subst c
      have name : v'.padName (s.round i + 1) = u.padName (s.round i + 1) := by
        have := hu i hi; rw [sent, if_pos ⟨rfl, rfl⟩] at this; exact Option.some.inj this
      rw [← add_sum_erase _ _ hi, pads, if_pos ⟨rfl, rfl⟩, padded, if_pos (name ▸ hu), note_share, note_pads,
        sum_congr rfl fun j hj => (pads j _).trans (if_neg fun c => (mem_erase.1 hj).1 c.1), sub_add_cancel]
      exact sum_congr rfl fun j _ => share_padName name
    · rw [sum_congr rfl fun j _ => (pads j κ).trans (if_neg fun c' => c c'.2)]
      exact h.pads κ u fun j hj => by rw [← hu j hj, sent, if_neg fun c' => c c'.2]
  · rw [round] at e
    by_cases c : j = i
    · subst c; rw [update_self] at e; omega
    · rw [update_of_ne c] at e; exact absurd e (open' j hj)
  · rw [hs', send_stored, ht.stored hι] at e
    obtain ⟨j, hj, e⟩ := h.someone e
    exact absurd e (open' j hj)
theorem Stepped.orderly {y : Option (Message ⊕ Secrets) × Run} (hy : Stepped T N C loads s i x t y) (hi : i ∈ honest N C)
    (h : Orderly T N C loads s t) : Orderly T N C loads y.2 t := by
  cases hy with
  | ignored => exact h
  | failed v' ht => exact orderly_failed h (by have := ht.range; omega)
  | stored handle keys hx hι hp => exact orderly_stored h hi hι hp _
  | sent v' u ht hι hp => exact orderly_sent h hi ht hι hp u
theorem Stepped.early {y : Option (Message ⊕ Secrets) × Run} (hy : Stepped T N C loads s i x t y) (h : s.round i = 21) :
    y.2 = s := by
  cases hy with
  | ignored => rfl
  | failed v' ht => have := ht.range; omega
  | stored handle keys hx hι => omega
  | sent v' u ht => have := ht.range; omega
variable {W : Held} {n n' : Option Names}
theorem Moved.orderly (hm : Moved T N C loads W n s t n' s') (h : Orderly T N C loads (s.holding N C n W) t)
    (h₀ : n = none → ∀ j, s.round j = 21) :
    Orderly T N C loads (s'.holding N C n' W) t ∧ (n' = none → ∀ j, s'.round j = 21) := by
  cases hm with
  | still => exact ⟨h, h₀⟩
  | named σ hn =>
    refine ⟨orderly_blank (fun j ι => ?_) (fun _ => le_rfl) ?_, nofun⟩
    · rcases e : s.sent j ι with _ | v
      · exact e
      · have := h.range j ι v e; have : (s.holding N C n W).round j = 21 := h₀ hn j; omega
    · show s.stored = none
      rcases e : s.stored with _ | y
      · rfl
      · obtain ⟨j, -, hj⟩ := h.someone (show s.stored.isSome by simp [e])
        have : (s.holding N C n W).round j = 21 := h₀ hn j; omega
  | step i x y hi hy =>
    refine ⟨by rw [holding_step hy]; exact hy.orderly hi h, fun hn j => ?_⟩
    rw [hy.early (h₀ hn i)]; exact h₀ hn j
theorem Moved.fixed (hm : Moved T N C loads W n s t n' s') : s'.draws = s.draws ∧ s'.streams = s.streams ∧ s'.keys = s.keys := by
  cases hm with
  | step i x y hi hy => exact ⟨hy.fixed.1, hy.fixed.2.1, hy.fixed.2.2.1⟩
  | _ => exact ⟨rfl, rfl, rfl⟩
theorem orderly_start (L : Lead) (R : Others) : Orderly T N C loads ((L.start N C R).holding N C none W) t :=
  orderly_blank (fun _ _ => rfl) (fun _ => show 21 ≤ 22 by omega) rfl

/-! ## Each view fixes the earlier ones -/
/-- The parts of a view of round ι that no reply has set yet have their first values. -/
structure Blank (ι : ℕ) (v : View) : Prop where
  first : ι ≤ 23 → v = .start
  table : ι ≤ 24 → v.table.bodiesSk = 0 ∧ v.table.bodiesOk = 0 ∧ v.table.t = 0
  bits : ι ≤ 25 → v.coin 1 = 0 ∧ v.bits = 0
  shown : ι ≤ 26 → v.shown = 0 ∧ (∀ r, v.forms (.second r) = 0) ∧ ∀ r, v.forms (.third r) = 0
  weights : ι ≤ 27 → v.coin 2 = 0 ∧ v.weights = 0
  digits : ι ≤ 28 → ∀ d, v.forms (.digit d) = 0
  lists : ι ≤ 29 → v.coin 3 = 0 ∧ v.lists = 0 ∧ v.factors = 0
  commits : ι ≤ 30 → v.commits = 0
theorem blank_start : Blank ι .start :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
theorem Takes.blank (h : Takes t v ι x v') (hι : 23 ≤ ι) (hv : Blank ι v) : Blank (ι + 1) v' := by
  obtain ⟨-, -, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hv
  have coin : ∀ {a b : Fin 4} {ω}, b ≠ a → v.coin b = 0 → update v.coin a ω b = 0 := fun n e => by rwa [update_of_ne n]
  refine ⟨fun l => absurd l (by omega), fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · cases h <;> first | (exfalso; omega) | exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, b⟩ := h₂ (by omega)
    cases h <;> first | (exfalso; omega) | exact ⟨coin (by decide) a, b⟩ | exact ⟨a, b⟩
  · obtain ⟨a, b, c⟩ := h₃ (by omega)
    cases h <;> first | (exfalso; omega) | exact ⟨a, b, c⟩ | exact ⟨a, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨a, b⟩ := h₄ (by omega)
    cases h <;> first | (exfalso; omega) | exact ⟨coin (by decide) a, b⟩ | exact ⟨a, b⟩
  · have a := h₅ (by omega)
    cases h <;> first | (exfalso; omega) | exact a | exact fun _ => rfl
  · obtain ⟨a, b⟩ := h₆ (by omega)
    cases h <;> first | (exfalso; omega) | exact ⟨coin (by decide) a, b⟩ | exact ⟨a, b⟩
  · have a := h₇ (by omega)
    cases h <;> first | (exfalso; omega) | exact a
/-- The view before the reply to round ι. -/
def undo : ℕ → View → View
  | 24, w => { w with table := { w.table with bodiesSk := 0, bodiesOk := 0, t := 0 } }
  | 25, w => { w with coin := update w.coin 1 0, bits := 0 }
  | 26, w => { w with shown := 0, forms := fun | .second _ => 0 | .third _ => 0 | f => w.forms f }
  | 27, w => { w with coin := update w.coin 2 0, weights := 0 }
  | 28, w => { w with forms := fun | .digit _ => 0 | f => w.forms f }
  | 29, w => { w with coin := update w.coin 3 0, lists := 0, factors := 0 }
  | 30, w => { w with commits := 0 }
  | _, _ => .start
theorem Takes.undo (h : Takes t v ι x v') (hι : 23 ≤ ι) (hι' : ι ≤ 30) (hv : Blank ι v) : undo ι v' = v := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hv
  cases h
  · exfalso; omega
  · exact (h₀ le_rfl).symm
  · obtain ⟨a, b, c⟩ := h₁ le_rfl
    show ({ v with table := { v.table with bodiesSk := 0, bodiesOk := 0, t := 0 } } : View) = v
    rw [← a, ← b, ← c]
  · obtain ⟨a, b⟩ := h₂ le_rfl
    show ({ v with coin := update (update v.coin 1 _) 1 0, bits := 0 } : View) = v
    rw [update_idem, ← a, ← b, update_eq_self]
  · obtain ⟨a, b, c⟩ := h₃ le_rfl
    show ({ v with shown := 0, forms := _ } : View) = v
    rw [← a]; congr 1; funext f; cases f <;> simp [b, c]
  · obtain ⟨a, b⟩ := h₄ le_rfl
    show ({ v with coin := update (update v.coin 2 _) 2 0, weights := 0 } : View) = v
    rw [update_idem, ← a, ← b, update_eq_self]
  · have a := h₅ le_rfl
    show ({ v with forms := _ } : View) = { v with forms := v.forms }
    congr 1; funext f; cases f <;> simp [a]
  · obtain ⟨a, b, c⟩ := h₆ le_rfl
    show ({ v with coin := update (update v.coin 3 _) 3 0, lists := 0, factors := 0 } : View) = v
    rw [update_idem, ← a, ← b, ← c, update_eq_self]
  · have a := h₇ le_rfl
    show ({ v with commits := 0 } : View) = v
    rw [← a]
  · exfalso; omega
theorem blank (h : Orderly T N C loads s t) (e : s.sent j ι = some v) : Blank ι v := by
  induction ι generalizing v with
  | zero => have := h.range j 0 v e; omega
  | succ κ ih =>
    by_cases c : κ = 22
    · subst c; rw [h.first j v e]; exact blank_start
    · have l : 23 ≤ κ := by have := h.range j _ v e; omega
      obtain ⟨u, e₁, e₂, -⟩ := h.next j κ v l e
      obtain ⟨x, hx⟩ := next_iff.1 e₂
      exact hx.blank l (ih e₁)
theorem echo_down (h : Orderly T N C loads s t) (hι : 23 ≤ ι) (e : s.Echo N C (ι + 1) w) : s.Echo N C ι (undo ι w) := by
  intro j hj
  obtain ⟨u, e₁, e₂, -⟩ := h.next j ι w hι (e j hj)
  obtain ⟨x, hx⟩ := next_iff.1 e₂
  have := h.range j _ w (e j hj)
  rw [hx.undo hι (by omega) (blank h e₁), e₁]
theorem lead_mem (hj : j ∈ honest N C) : lead N C ∈ honest N C := by
  unfold lead; rw [dif_pos ⟨j, hj⟩]; exact min'_mem _ _
theorem at_eq (hj : j ∈ honest N C) (e : s.Echo N C ι v) : s.at N C ι = v := by
  rw [Run.at, e _ (lead_mem hj)]; rfl
/-- One view in a round gives one view in each earlier round. -/
theorem echo_below (h : Orderly T N C loads s t) (hj : j ∈ honest N C) {κ : ℕ} (e : s.Echo N C κ v) (hι : 23 ≤ ι) (l : ι ≤ κ) :
    s.Echo N C ι (s.at N C ι) := by
  induction l using Nat.decreasingInduction with
  | self => rwa [at_eq hj e]
  | of_succ k _ ih => have := echo_down h hι (ih (by omega)); rwa [at_eq hj this]
theorem link (h : Orderly T N C loads s t) (hj : j ∈ honest N C) (hι : 23 ≤ ι) (e : s.Echo N C ι u) (e' : s.Echo N C (ι + 1) w) :
    (∃ x, Takes t u ι x w) ∧ s.Passes T N C loads j u w ι := by
  obtain ⟨y, e₁, e₂, e₃⟩ := h.next j ι w hι (e' j hj)
  obtain rfl : y = u := Option.some.inj (e₁.symm.trans (e j hj))
  exact ⟨next_iff.1 e₂, e₃⟩

/-! ## What later views keep -/
/-- The view v keeps the parts that the view u of round ι has. -/
structure Kept (ι : ℕ) (u v : View) : Prop where
  came : 24 ≤ ι → u.came = v.came ∧ u.coin 0 = v.coin 0
  seeds : 24 ≤ ι → u.table.ρ = v.table.ρ ∧ u.table.seed = v.table.seed ∧ u.table.A = v.table.A ∧
    u.table.halvesSk = v.table.halvesSk ∧ u.table.halvesOk = v.table.halvesOk ∧ ∀ b, u.forms (.bit b) = v.forms (.bit b)
  table : 25 ≤ ι → u.table = v.table
  bits : 26 ≤ ι → u.coin 1 = v.coin 1 ∧ u.bits = v.bits
  shown : 27 ≤ ι → u.shown = v.shown
  lengths : 27 ≤ ι → (∀ r, u.forms (.second r) = v.forms (.second r)) ∧ ∀ r, u.forms (.third r) = v.forms (.third r)
  weights : 28 ≤ ι → u.coin 2 = v.coin 2 ∧ u.weights = v.weights
  forms : 29 ≤ ι → u.forms = v.forms
  lists : 30 ≤ ι → u.coin = v.coin ∧ u.factors = v.factors ∧ u.lists = v.lists
theorem Kept.refl : Kept ι v v := by constructor <;> simp
theorem Takes.kept (h : Takes t v ι x v') : Kept ι v v' := by
  cases h <;> constructor <;> intro l <;> first | (exfalso; omega) | simp
theorem Kept.trans (h : Kept ι u w) (h' : Kept (ι + 1) w v) : Kept ι u v := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := h
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := h'
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · simp only [a₁ l, b₁ (by omega), and_self]
  · simp only [a₂ l, b₂ (by omega), and_self, implies_true]
  · rw [a₃ l, b₃ (by omega)]
  · simp only [a₄ l, b₄ (by omega), and_self]
  · rw [a₅ l, b₅ (by omega)]
  · simp only [a₆ l, b₆ (by omega), and_self, implies_true]
  · simp only [a₇ l, b₇ (by omega), and_self]
  · rw [a₈ l, b₈ (by omega)]
  · simp only [a₉ l, b₉ (by omega), and_self]
theorem kept_below (h : Orderly T N C loads s t) (hj : j ∈ honest N C) {κ : ℕ} (e : s.Echo N C κ v) (hι : 23 ≤ ι) (l : ι ≤ κ) :
    Kept ι (s.at N C ι) v := by
  induction l using Nat.decreasingInduction with
  | self => rw [at_eq hj e]; exact .refl
  | of_succ k l ih =>
    obtain ⟨⟨x, hx⟩, -⟩ := link h hj hι (echo_below h hj e hι l.le) (echo_below h hj e (by omega) l)
    exact hx.kept.trans (ih (by omega))

/-! ## The state once a party has stored -/
theorem settled (h : Orderly T N C loads s t) (hs : s.stored.isSome) : Settled T N C s t (s.at N C 31) := by
  obtain ⟨i, hi, hr⟩ := h.someone hs
  obtain ⟨-, v, -, e, hc⟩ := h.stored i hi hr
  rw [at_eq hi e]
  have common : ∀ ι, 23 ≤ ι → ι ≤ 31 → s.Echo N C ι (s.at N C ι) := fun ι => echo_below h hi e
  have kept : ∀ ι, 23 ≤ ι → ι ≤ 31 → Kept ι (s.at N C ι) v := fun ι => kept_below h hi e
  have step : ∀ ι, 23 ≤ ι → ι ≤ 30 → ∀ j ∈ honest N C, (∃ x, Takes t (s.at N C ι) ι x (s.at N C (ι + 1))) ∧
      s.Passes T N C loads j (s.at N C ι) (s.at N C (ι + 1)) ι := fun ι l l' j hj =>
    link h hj l (common ι l (by omega)) (common _ (by omega) (by omega))
  have first : ∀ {u w x}, Takes t u 23 x w → (w.table.ρ = (w.coin 0).bytes 10 ∧ w.table.seed = (w.coin 0).bytes 12) ∧
      (t (.inl (.expandA w.table.ρ)) = some w.table.A ∧ t (.inl (.halvesSk w.table.seed)) = some w.table.halvesSk ∧
        t (.inl (.halvesOk w.table.seed)) = some w.table.halvesOk) ∧ ∀ b, w.forms (.bit b) = w.came (.bit b) := fun hx => by
    cases hx with | opened came ω y A a a' hA ha ha' => exact ⟨by simp, ⟨hA, ha, ha'⟩, fun _ => rfl⟩
  have bits : ∀ {u w x}, Takes t u 25 x w → t (.inr (.projection (w.coin 1))) = some w.bits := fun hx => by
    cases hx with | projection ω b hb => dsimp only; rw [update_self]; exact hb
  have weights : ∀ {u w x}, Takes t u 27 x w → t (.inr (.claims (w.coin 2))) = some w.weights := fun hx => by
    cases hx with | claims ω b hb => dsimp only; rw [update_self]; exact hb
  have factors : ∀ {u w x}, Takes t u 29 x w → t (.inr (.forms (w.coin 3))) = some w.factors := fun hx => by
    cases hx with | lists ω y b hb => dsimp only; rw [update_self]; exact hb
  obtain ⟨⟨_, t23⟩, p23⟩ := step 23 (by omega) (by omega) i hi
  obtain ⟨⟨_, t25⟩, -⟩ := step 25 (by omega) (by omega) i hi
  obtain ⟨-, p26⟩ := step 26 (by omega) (by omega) i hi
  obtain ⟨⟨_, t27⟩, -⟩ := step 27 (by omega) (by omega) i hi
  obtain ⟨-, -, p28⟩ := step 28 (by omega) (by omega) i hi
  obtain ⟨⟨_, t29⟩, -, p29⟩ := step 29 (by omega) (by omega) i hi
  have k24 := kept 24 (by omega) (by omega)
  have k26 := kept 26 (by omega) (by omega)
  have k27 := kept 27 (by omega) (by omega)
  have k28 := kept 28 (by omega) (by omega)
  have k29 := kept 29 (by omega) (by omega)
  have k30 := kept 30 (by omega) (by omega)
  obtain ⟨f₁, f₂, f₃⟩ := first t23
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := k24.seeds le_rfl
  refine ⟨common, fun ι l => ?_, ?_, ?_, ⟨fun b => ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => ?_, ?_⟩
  · by_cases c : 23 ≤ ι
    · have k := kept ι c l
      exact ⟨k.came, k.table, k.bits, k.shown, k.weights, k.forms, k.lists⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro <;> exfalso <;> omega
  · rw [← c₁, ← c₂, ← (k24.came le_rfl).2]; exact f₁
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← c₁, ← c₃]; exact f₂.1
    · rw [← c₂, ← c₄]; exact f₂.2.1
    · rw [← c₂, ← c₅]; exact f₂.2.2
    · rw [← (k26.bits le_rfl).1, ← (k26.bits le_rfl).2]; exact bits t25
    · rw [← (k28.weights le_rfl).1, ← (k28.weights le_rfl).2]; exact weights t27
    · rw [← (k30.lists le_rfl).1, ← (k30.lists le_rfl).2.1]; exact factors t29
  · rw [← c₆, f₃]; exact p23 b
  · unfold View.K1; rw [← k27.shown le_rfl]; exact p26.1
  · unfold View.K2; simp only [← (k27.lengths le_rfl).1]; exact p26.2.1
  · unfold View.K3; simp only [← (k27.lengths le_rfl).2]; exact p26.2.2
  · unfold View.K4 View.joinedAt
    rw [← k29.forms le_rfl, ← k29.table (by omega), ← (k29.bits (by omega)).2, ← (k29.weights (by omega)).2, ← k29.shown (by omega)]
    exact p28
  · unfold View.K5 View.joinedAt View.opened
    rw [← k30.forms (by omega), ← (k30.weights (by omega)).2, ← (k30.came (by omega)).1, ← (k30.lists le_rfl).2.2]
    exact p29
  · unfold View.list
    rw [← (k30.lists le_rfl).2.2, ← (k29.weights (by omega)).2]
    exact (step 29 (by omega) (by omega) j hj).2.1
  · have := congrArg (·.2.2.2) (h.pads 31 v fun j hj => by rw [e j hj]; rfl)
    simp only [Prod.snd_sum] at this
    rw [this] at hc; exact hc

/-- The order holds at the start, after each answer and at the end, and it gives the state at the store. -/
theorem _root_.Graupel.Keygen.Whole.orders : Orders := by
  intro T N C loads E F _
  refine ⟨fun L R w t => orderly_start L R, fun w lift x u h h₀ r hr => ?_, fun A L ω R lift t r hr => ?_, fun s t => settled⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨m, g⟩ := moved hy
    exact ⟨(m.orderly (orderly_mono g h) h₀).1, (m.orderly (orderly_mono g h) h₀).2, g⟩
  · obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, hr'⟩ := mem_lawWith_seq.1 hr'
    obtain ⟨h, -, hd, hs⟩ := lawWith_serve_inv (Inv := fun (u : Stage T N F) t' =>
        Orderly T N C loads (u.2.1.holding N C u.1 (L.whole ω R)) t' ∧ (u.1 = none → ∀ j, u.2.1.round j = 21) ∧
        u.2.1.draws = (L.start N C R).draws ∧ u.2.1.streams = (L.start N C R).streams)
      (fun x u t' hu r hr => by
        obtain ⟨m, g⟩ := moved hr
        have := m.orderly (orderly_mono g hu.1) hu.2.1
        exact ⟨this.1, this.2, m.fixed.1.trans hu.2.2.1, m.fixed.2.1.trans hu.2.2.2⟩)
      _ ⟨orderly_start L R, fun _ _ => rfl, rfl, rfl⟩ y hy
    refine ⟨?_, ?_, grows_law _ t r hr, ?_⟩ <;> rw [mem_lawWith_pure.1 hr']
    · exact orderly_mono (grows_law _ _ z hz) h
    · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hz; exact fun e => e.1
    · exact ⟨hd, hs, _, rfl⟩
end Graupel.Keygen.Whole.Order
