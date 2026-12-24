import GyreHelped.Links.Proof.Hide.GuessCases
/-! # The chance of a guess or a coincidence -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)}

theorem unif_key (v : Key) : unif Key v ≤ ε := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  norm_num [ε]
/-- One coordinate of a uniform table meets a value that does not depend on it. -/
theorem coord {I : Type} [Fintype I] [DecidableEq I] (i : I) (F : (I → Key) → Key) (hF : ∀ σ v, F (update σ i v) = F σ) :
    mean (unif (I → Key)) (fun σ => ind (σ i = F σ)) ≤ ε := by
  let e : Key × (I → Key) ≃ Key × (I → Key) := ⟨fun p => (p.2 i, update p.2 i p.1), fun p => (p.2 i, update p.2 i p.1),
    fun p => by simp, fun p => by simp⟩
  have := mean_unif_equiv e fun p => ind (p.2 i = F p.2)
  rw [mean_unif_prod (fun p : Key × (I → Key) => ind (p.2 i = F p.2))] at this
  simp only [mean_const] at this
  rw [← this, mean_unif_prod, mean_comm]
  refine mean_le _ fun σ _ => ?_
  simpa [e, hF] using mean_ind_mem_le (unif Key) unif_key {F σ} 1 (by simp)
/-- The chance of an event over the hidden values and keys. -/
def Pr (E : (Ix N → Key) → (GK N → Key) → Prop) : ℝ≥0∞ :=
  mean (unif (Ix N → Key)) fun ρ => mean (unif (GK N → Key)) fun k => ind (E ρ k)
variable {E E' : (Ix N → Key) → (GK N → Key) → Prop}
theorem Pr.mono (h : ∀ ρ k, E ρ k → E' ρ k) : Pr E ≤ Pr E' := mean_mono _ fun _ _ => mean_ind_mono _ fun _ _ => h _ _
theorem Pr.or : Pr (fun ρ k => E ρ k ∨ E' ρ k) ≤ Pr E + Pr E' :=
  (mean_mono _ fun _ _ => mean_ind_or_le _ _ _).trans (mean_add ..).le
theorem Pr.exists {ι : Type} (s : Finset ι) (F : ι → (Ix N → Key) → (GK N → Key) → Prop) :
    Pr (fun ρ k => ∃ i ∈ s, F i ρ k) ≤ ∑ i ∈ s, Pr (F i) :=
  (mean_mono _ fun _ _ => mean_ind_exists_le _ _ _).trans (mean_sum ..).le
theorem Pr.of_some {b : ℝ≥0∞} (h : (∃ ρ k, E ρ k) → Pr E ≤ b) : Pr E ≤ b := by
  by_cases c : ∃ ρ k, E ρ k
  · exact h c
  · exact mean_le _ fun ρ _ => mean_le _ fun k _ => by rw [ind_neg fun e => c ⟨ρ, k, e⟩]; exact zero_le
theorem pr_var (i : Ix N) (s : Sym N) (h : s ≠ .var i) : Pr (fun ρ _ => ρ i = s.eval ρ 0) ≤ ε := by
  simp only [Pr, mean_const]
  refine coord i (fun ρ => s.eval ρ 0) fun σ v => ?_
  cases s with
  | var j => exact update_of_ne (fun e => h (congrArg Sym.var e)) _ _
  | val _ => rfl
  | endKey _ => rfl
theorem pr_val (i : Ix N) (c : Key) : Pr (fun ρ _ => ρ i = c) ≤ ε := pr_var i (.val c) (by simp)
theorem pr_sec (x : (N.Link Slots.n)) (c : Key) : Pr (fun ρ _ => (secSym z x).eval ρ 0 = c) ≤ ε := pr_val _ c
theorem pr_key (g : GK N) (c : Key) : Pr (fun _ k => k g = c) ≤ ε := mean_le _ fun _ _ => coord g (fun _ => c) fun _ _ => rfl
theorem pr_keys {g g' : GK N} (h : g' ≠ g) : Pr (fun _ k => k g = k g') ≤ ε :=
  mean_le _ fun _ _ => coord g (fun k => k g') fun _ _ => update_of_ne h _ _
theorem pr_pair (r f) (a b : N.P) (c : Key) : Pr (fun ρ k => pairVal ρ k r f a b = c) ≤ ε := by
  unfold pairVal; split; exacts [pr_val _ _, pr_key _ _]
theorem pr_equal (l : List N.R) (x : (N.Link Slots.n)) : Pr (fun _ k => Equal (N.slot Slots.n l) k x) ≤ ε := by
  refine Pr.of_some fun ⟨_, _, r, hr, _⟩ => ?_
  refine le_trans (Pr.mono fun _ k h => ?_) (pr_keys
    (g := if x.1.2.1 then ((r, false, x.1.2.2.2, x.1.2.2.1), true) else shared r false x.1.2.2.1 x.1.2.2.2)
    (g' := ((r, false, x.1.2.2.1, x.1.2.2.2), true)) ?_)
  · obtain ⟨r', hr', e⟩ := h
    cases slot_inj hr hr'; exact e
  have := x.2.2.2
  split
  · exact fun e => this (congrArg (·.1.2.2.1) e)
  · simp [shared]
variable {s : SBook N κ} {u : Marks N κ}
theorem pr_meets (h : Inv z s u) (x : (N.Link Slots.n)) : Pr (fun ρ _ => Meets z s.τ ρ u.2 x) ≤ ε := by
  refine Pr.of_some fun ⟨_, _, r₀, hr₀, ⟨y₀, hd₀⟩, m₀, _, t₀, _, e₀, n₀, _⟩ => ?_
  refine (Pr.mono fun ρ k gs => ?_).trans (pr_var _ t₀ n₀)
  obtain ⟨r, hr, ⟨y, hd⟩, m, _, t, _, e, _, ev⟩ := gs
  cases slot_inj hr hr₀
  dsimp only at e e₀; subst e e₀
  cases h.uniq _ m _ m₀ _ rfl rfl
  exact ev.symm
/-- The read that forms the key of an end has a hidden secret. -/
theorem pr_end (h : Inv z s u) (e : EndIx N) (x : Raw N κ) :
    Pr (fun ρ k => ∃ y ∈ u.2, y.1.hidden ∧ y.1.endOf = some (.inl (e, false)) ∧ y.1.canon z s.τ ρ k = x) ≤ ε := by
  refine Pr.of_some fun ⟨ρ₀, k₀, ⟨y₀, hd₀⟩, m₀, hid, e₀, c₀⟩ => ?_
  have g := h.good _ m₀
  have same : ∀ y ∈ u.2, y.1.endOf = some (.inl (e, false)) → y.1.core = y₀.core := fun y m e => h.uniq _ m _ m₀ _ e e₀
  cases y₀ <;> (try exact hid.elim) <;> (try (simp [Read.endOf] at e₀; done))
  · rename_i e' m t
    obtain ⟨r, f, a, p⟩ := e'
    obtain ⟨ha, hp, -, w, rfl⟩ := g
    have ne : a ≠ p := fun c => hp (c ▸ ha)
    refine (Pr.mono fun ρ k gs => ?_).trans (pr_val (.inl w) (ρ₀ (.inl w)))
    obtain ⟨⟨y, hd⟩, my, _, ey, cy⟩ := gs
    have := same _ my ey
    cases y <;> cases this
    obtain ⟨-, -, ⟨-, -, -, c⟩ | ⟨c, -⟩⟩ := ordered_inj ne (cy.trans c₀.symm)
    exacts [c, (ne c).elim]
  · rename_i e' m t g'
    obtain ⟨r, f, a, p⟩ := e'
    obtain ⟨ha, hp, ne, σ, -, rfl, -⟩ := gk_facts g
    refine (Pr.mono fun ρ k gs => ?_).trans (pr_sec (z := z) ⟨(σ, f, a, p), ha, hp, ne⟩ ((secSym z ⟨(σ, f, a, p), ha, hp, ne⟩).eval ρ₀ 0))
    obtain ⟨⟨y, hd⟩, my, _, ey, cy⟩ := gs
    have := same _ my ey
    cases y <;> cases this
    obtain ⟨-, -, ⟨-, -, c, -⟩ | ⟨c, -⟩⟩ := ordered_inj ne (cy.trans c₀.symm)
    exacts [c, (ne c).elim]
  · rename_i K _ _ _ _ _ _ _
    cases K <;> simp [Read.endOf] at e₀
theorem pr_guess (h : Inv z s u) (hc : ¬ s.1.Clash) (hr : ¬ Repeats s.2) (x : Raw N κ) : Pr (fun ρ k => Guess z s.τ ρ k u.2 x) ≤ 3 * ε := by
  have one {E} (c : Pr (N := N) E ≤ ε) : Pr E ≤ 3 * ε := c.trans (le_mul_of_one_le_left zero_le (by norm_num))
  cases x with
  | pair f r a b m t =>
    refine (Pr.mono (E' := fun ρ k => (∃ y ∈ u.2, y.1.hidden ∧ y.1.endOf = some (.inl ((r, f, a, b), false)) ∧
      y.1.canon z s.τ ρ k = .pair f r a b m t) ∨ ∃ y ∈ u.2, y.1.hidden ∧ y.1.endOf = some (.inl ((r, f, b, a), false)) ∧
      y.1.canon z s.τ ρ k = .pair f r a b m t) fun ρ k gs => ?_).trans (Pr.or.trans ?_)
    · obtain ⟨⟨y, hd⟩, my, hid, cy⟩ := gs
      have c := cy
      cases y <;> (try exact hid.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.pair.injEq] at c
      · obtain ⟨rfl, rfl, rfl, rfl, -⟩ := c
        rename_i e _ _
        rcases le_total e.2.2.1 e.2.2.2 with o | o
        · exact .inl ⟨_, my, hid, by simp [Read.endOf, o], cy⟩
        · exact .inr ⟨_, my, hid, by simp [Read.endOf, o], cy⟩
      · obtain ⟨rfl, rfl, rfl, rfl, -⟩ := c
        rename_i e _ _ _
        rcases le_total e.2.2.1 e.2.2.2 with o | o
        · exact .inl ⟨_, my, hid, by simp [Read.endOf, o], cy⟩
        · exact .inr ⟨_, my, hid, by simp [Read.endOf, o], cy⟩
    · refine (add_le_add (pr_end h _ _) (pr_end h _ _)).trans ?_
      rw [← two_mul]; gcongr; norm_num
  | link K r a b e e' c =>
    refine (Pr.mono (E' := fun _ k => k (shared r false a b) = K ∨ k ((r, false, a, b), true) = K ∨ k ((r, false, b, a), true) = K)
      fun ρ k gs => ?_).trans (Pr.or.trans ((add_le_add (pr_key _ _) (Pr.or.trans
        (add_le_add (pr_key _ _) (pr_key _ _)))).trans_eq (by ring)))
    obtain ⟨⟨y, hd⟩, my, hid, cy⟩ := gs
    cases y <;> (try exact hid.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.link.injEq] at cy
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := cy
    unfold linkKeyAt linkKey
    generalize s.τ _ = o
    cases o <;> simp only [Option.elim] <;> (try split_ifs) <;> simp
  | use K a b w =>
    refine Pr.of_some fun ⟨ρ₀, k₀, ⟨y₀, hd₀⟩, m₀, hid₀, c₀⟩ => ?_
    have g₀ := h.good _ m₀
    cases y₀ <;> (try exact hid₀.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.use.injEq] at c₀
    obtain ⟨-, rfl, rfl, rfl⟩ := c₀
    rename_i r₀ a₀ b₀ y₀ _
    refine one ((Pr.mono fun ρ k gs => ?_).trans (pr_pair r₀ (!N.lasting (.inl y₀)) a₀ b₀ K))
    obtain ⟨⟨y, hd⟩, my, hid, cy⟩ := gs
    have g := h.good _ my
    cases y <;> (try exact hid.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.use.injEq] at cy
    obtain ⟨cy, rfl, rfl, rfl⟩ := cy
    cases used_eq hc g.2.2.1 g₀.2.2.1; exact cy
  | tag K a b w =>
    refine Pr.of_some fun ⟨ρ₀, k₀, ⟨y₀, hd₀⟩, m₀, hid₀, c₀⟩ => ?_
    have g₀ := h.good _ m₀
    cases y₀ <;> (try exact hid₀.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.tag.injEq] at c₀
    obtain ⟨-, rfl, rfl, rfl⟩ := c₀
    rename_i r₀ a₀ b₀ y₀ _
    refine one ((Pr.mono fun ρ k gs => ?_).trans (pr_pair r₀ (!N.lasting (.inr y₀)) a₀ b₀ K))
    obtain ⟨⟨y, hd⟩, my, hid, cy⟩ := gs
    have g := h.good _ my
    cases y <;> (try exact hid.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.tag.injEq] at cy
    obtain ⟨cy, rfl, rfl, rfl⟩ := cy
    cases used_eq hc g.2.2.1 g₀.2.2.1; exact cy
  | nonce K a w t =>
    refine Pr.of_some fun ⟨ρ₀, k₀, ⟨y₀, hd₀⟩, m₀, hid₀, c₀⟩ => ?_
    have g₀ := h.good _ m₀
    cases y₀ <;> (try exact hid₀.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.nonce.injEq] at c₀
    obtain ⟨-, rfl, rfl, rfl⟩ := c₀
    obtain ⟨r₀, -, e₀⟩ := g₀
    rename_i a₀ _ _ _ _
    refine one ((Pr.mono fun ρ k gs => ?_).trans (pr_val (seedIx r₀ false a₀) K))
    obtain ⟨⟨y, hd⟩, my, hid, cy⟩ := gs
    have g := h.good _ my
    cases y <;> (try exact hid.elim) <;> simp only [Read.canon, ordered, reduceCtorEq, Raw.nonce.injEq] at cy
    obtain ⟨cy, rfl, rfl, rfl⟩ := cy
    obtain ⟨r, rfl, e⟩ := g
    cases (seeds_eq hr e e₀).2; exact cy
theorem guesses : Guesses := fun N κ B Q z hh hQ r hr => by
  obtain ⟨h, hq⟩ := reached hh B hQ r hr
  set u := r.2.2.1
  refine Pr.of_some (E := fun ρ k => Parts ρ (u.2.fill k) ∧ ¬ r.2.1.1.Clash ∧ ¬ Repeats r.2.1.2) fun ⟨_, _, _, hc, hp⟩ => ?_
  let A : Finset (Read N κ × Hd N) := (u.2.filter fun x => x.1.asked).toFinset
  have hA : (#A : ℝ≥0∞) ≤ Q := by
    have : #A ≤ Q := (List.toFinset_card_le _).trans (by rw [← List.countP_eq_length_filter]; exact hq)
    exact_mod_cast this
  refine (Pr.mono (E' := fun ρ k => (∃ x ∈ A, Guess z r.2.1.τ ρ k u.2 (x.1.canon z r.2.1.τ 0 0)) ∨
    (∃ x ∈ univ, Meets z r.2.1.τ ρ u.2 x) ∨ ∃ x ∈ univ, Equal r.2.1.τ k x)
    fun ρ k e => ?_).trans (Pr.or.trans ((add_le_add (Pr.exists _ _) (Pr.or.trans (add_le_add (Pr.exists _ _) (Pr.exists _ _)))).trans ?_))
  · refine (parts_cases h hc hp e.1).imp (fun ⟨w, hd, m, g⟩ => ⟨(.pub w true, hd), List.mem_toFinset.2 (List.mem_filter.2 ⟨m, rfl⟩), g⟩) ?_
    simp
  refine (add_le_add (sum_le_card_nsmul _ _ _ fun x _ => pr_guess h hc hp _) (add_le_add (sum_le_card_nsmul _ _ _ fun x _ => pr_meets h x)
    (sum_le_card_nsmul _ _ _ fun x _ => pr_equal _ x))).trans ?_
  simp only [nsmul_eq_mul, card_univ]
  calc _ = (3 * #A + 2 * Fintype.card (N.Link Slots.n)) * ε := by ring
    _ ≤ _ := by gcongr
end GyreHelped.Links.Hide
