import LowerBounds.Rounds.Witness.Triangle
/-! # A protocol that meets the hypotheses of `SameHop`

Each party that is awake hashes one public point and sends an echo of the challenge to all. A certificate holds the echoes
of all parties, so its key needs every owner. It forms when nobody is silent. With 100 parties the bound says that it
almost never survives 23 + 10 silent ones. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (n : ℕ) (M W Y : Type) [Inhabited W]

def echo : Network (n + 1) Unit Unit (Option (Y × (Fin (n + 1) → Option Y))) Y M W Y Y (Fin (n + 1) → Option Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init _ _ := none
  fmt _ := ⟨id, fun c z => if ∀ h, z h = some c then some default else none⟩
  step _ h _ box := .ask () default fun y => .ret (some (y, update box h (some y)), fun _ => some y)
  out s := s

variable {n M W Y}
theorem echo_asks (μ : M) (R : W → Y) (A) (st) (r : ℕ) (h : Fin (n + 1)) :
    ((echo n M W Y).asks μ R A st r h).Sublist [(default, h)] := by
  unfold Network.asks; split_ifs
  · exact List.Sublist.refl _
  · simp

theorem echo_tr (μ : M) (R : W → Y) (A) (st) (h : Fin (n + 1)) : ∀ r,
    (((echo n M W Y).upTo μ A st r).tr R).countP (·.2 = h) ≤ r ∧
      (((echo n M W Y).upTo μ A st r).tr R).length ≤ r * (n + 1)
  | 0 => ⟨le_rfl, Nat.zero_le _⟩
  | r + 1 => by
    have ih := echo_tr μ R A st h r
    have sub := Network.flatten_sublist (echo_asks μ R A st r)
    have c1 := sub.countP_le (p := fun e => decide (e.2 = h))
    have c2 := sub.length_le
    simp only [List.countP_flatten, List.length_flatten, List.map_ofFn, List.sum_ofFn, comp_apply, List.countP_cons,
      List.countP_nil, List.length_cons, List.length_nil, decide_eq_true_eq, zero_add, sum_ite_eq', mem_univ, if_true,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at c1 c2
    rw [Network.tr_succ, List.countP_append, List.length_append]
    simp only [List.countP_flatten, List.length_flatten, List.map_ofFn, List.sum_ofFn, comp_apply]
    exact ⟨by omega, by rw [add_mul]; omega⟩

/-- With nobody silent, each party outputs a certificate at tick 3. -/
theorem echo_forms (μ : M) (R : W → Y) (a : Fin (n + 1)) (f : ℕ) :
    (echo n M W Y).Forms (fun _ _ => univ) f μ ∅ ∅ () R a default := by
  refine ⟨by simp, by simp, ⟨fun _ => some (R default), ?_, by simp [echo]⟩, by simp⟩
  set N := echo n M W Y
  set A : ℕ → Fin (n + 1) → Prop := fun r h => Speaks ∅ ∅ r h ∧ (r ≤ 2 ∨ h = a)
  have t : ∀ r h, A r h → N.wakes (N.cfg μ R A (N.init ()) r) h → N.turn μ R A (N.init ()) r h =
      (some (R default, update (N.inbox (N.cfg μ R A (N.init ()) r) h) h (some (R default))), fun _ => some (R default)) :=
    fun r h h1 h2 => by rw [Network.turn, if_pos ⟨h1, h2⟩]; rfl
  have w0 : N.wakes (N.cfg μ R A (N.init ()) 0) 0 := Or.inl rfl
  have w1 : ∀ h, N.wakes (N.cfg μ R A (N.init ()) 1) h := fun h => by
    rw [Network.cfg_succ]
    by_cases e : h = 0
    · exact Or.inl (e ▸ w0)
    · refine Or.inr ⟨0, ?_⟩
      simp only [Network.inbox, t 0 0 (by simp [A, Speaks]) w0]
      simp [N, echo, Ne.symm e]
  have w2 : ∀ h, N.wakes (N.cfg μ R A (N.init ()) 2) h := fun h => by rw [Network.cfg_succ]; exact Or.inl (w1 h)
  have w3 : N.wakes (N.cfg μ R A (N.init ()) 3) a := by rw [Network.cfg_succ]; exact Or.inl (w2 a)
  rw [Network.hop, Tree.run_map]
  change (N.cfg μ R A (N.init ()) 4).st a = _
  rw [Network.cfg_succ]
  simp only [t 3 a (by simp [A, Speaks]) w3, Option.some.injEq, Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a
  · rw [e, update_self]
  · rw [update_of_ne e, Network.cfg_succ]
    simp only [Network.inbox, t 2 b (by simp [A, Speaks]) (w2 b)]
    simp [N, echo, e]

/-- Each result meets `Φ`, when honest queries get the value of `R` and all other queries get any value. -/
def Sound {L O : Type} (hon : L → Prop) (R : W → Y) (Φ : O → Prop) : Tree L W Y O → Prop
  | .ret o => Φ o
  | .ask l x k => Sound hon R Φ (k (R x)) ∧ (¬hon l → ∀ y, Sound hon R Φ (k y))

section Sound
omit [Inhabited W]
variable {L O O' : Type} {hon : L → Prop} {R : W → Y} {Φ : O → Prop} {Ψ : O' → Prop}
theorem Sound.pinned (w : W) (y : Y) : ∀ {P : Tree L W Y O}, Sound hon R Φ P → Φ (pinned hon R w y P)
  | .ret _, h => h
  | .ask l x k, h => by
    rw [Rounds.pinned]; split_ifs with c
    · exact (h.2 c.1 y).pinned w y
    · exact h.1.pinned w y
theorem Sound.redirect (R' : W → Y) : ∀ {P : Tree L W Y O} (t : ℕ), Sound hon R Φ P → Φ (redirect hon R R' t P)
  | .ret _, t, h => by cases t <;> exact h
  | .ask l x k, 0, h => by
    rw [Rounds.redirect]; split_ifs with c
    · exact h.1.redirect R' 0
    · exact (h.2 c _).pinned _ _
  | .ask l x k, t + 1, h => by rw [Rounds.redirect]; exact h.1.redirect R' _
theorem Sound.bind {f : O → Tree L W Y O'} (hf : ∀ o, Φ o → Sound hon R Ψ (f o)) :
    ∀ {P : Tree L W Y O}, Sound hon R Φ P → Sound hon R Ψ (P.bind f)
  | .ret o, h => hf o h
  | .ask _ _ _, h => ⟨h.1.bind hf, fun c y => (h.2 c y).bind hf⟩
theorem Sound.all : ∀ {k : ℕ} {P : Fin k → Tree L W Y O} {Φ : Fin k → O → Prop}, (∀ i, Sound hon R (Φ i) (P i)) →
    Sound hon R (fun r => ∀ i, Φ i (r i)) (Tree.all k P)
  | 0, _, _, _ => fun i => i.elim0
  | k + 1, P, Φ, h => by
    refine (h 0).bind fun a h0 => (Sound.all (Φ := fun i => Φ i.succ) fun i => h i.succ).bind fun r hr i => ?_
    exact Fin.cases (motive := fun i => Φ i (Fin.cons (α := fun _ => O) a r i)) h0 hr i
end Sound

/-- What others hold from the honest party `h` is nothing, or the true value at the point. -/
theorem echo_sound (μ : M) (R : W → Y) (A) (h : Fin (n + 1)) : ∀ r, Sound (· = h) R
    (fun x => (∀ b y, x.sent h b = some y → y = R default) ∧
      ∀ a ≠ h, ∀ s y, x.st a = some s → s.2 h = some y → y = R default) ((echo n M W Y).upTo μ A (fun _ => none) r)
  | 0 => ⟨by simp, by simp⟩
  | r + 1 => (echo_sound μ R A h r).bind fun x hx => by
    unfold Network.tick Oracle.Tree.map
    refine Sound.bind (fun o ho => ?_) (Sound.all (Φ := fun a o =>
      (a = h → ∀ b y, o.2 b = some y → y = R default) ∧
        (a ≠ h → ∀ s y, o.1 = some s → s.2 h = some y → y = R default)) fun a => ?_)
    · exact ⟨(ho h).1 rfl, fun a ha => (ho a).2 ha⟩
    split_ifs
    · have key : ∀ y', a ≠ h → ∀ (s : Y × (Fin (n + 1) → Option Y)) y,
          some (y', update ((echo n M W Y).inbox x a) a (some y')) = some s → s.2 h = some y → y = R default := by
        rintro y' ha _ y ⟨⟩ hs
        simp only [update_of_ne ha.symm, Network.inbox] at hs
        split_ifs at hs
        exact hx.1 a y hs
      exact ⟨⟨fun _ b y e => (Option.some.inj e).symm, key _⟩, fun c y' => ⟨fun e => absurd e c, key _⟩⟩
    · exact ⟨by simp, hx.2 a⟩

variable [Fintype W] [Fintype Y] [Inhabited Y]
theorem echo_bypass (μ : M) (q : ℕ) (B₀ B₁ : Finset (Fin (n + 1))) (a h : Fin (n + 1)) (hne : a ≠ h) :
    (echo n M W Y).bypass (fun _ _ => univ) μ q B₀ B₁ a h ≤ (q + 1) / Fintype.card Y := by
  refine (sum_le_sum (g := fun _ => (1 : ℝ) / Fintype.card Y) fun t _ => ?_).trans (le_of_eq (by simp; ring))
  rw [← agree W Y fun _ : Unit => default]
  refine pr_mono ?_
  rintro ⟨_, R, R'⟩ ⟨w, z, h1, h2⟩
  have s := Sound.redirect (Φ := fun o : Option (Y × (Fin (n + 1) → Option Y)) =>
    ∀ s y, o = some s → s.2 h = some y → y = R default) R' t
    (P := (echo n M W Y).hop μ () B₀ B₁ a) ((echo_sound μ R _ h 4).bind fun x hx => hx.2 a hne)
  have h3 : (∀ b, z b = some (R' w)) ∧ default = w := by
    by_contra hc
    by_cases hz : ∀ b, z b = some (R' w)
    · simp [Format.owned, echo, hz] at h2; exact hc ⟨hz, h2⟩
    · simp [Format.owned, echo, hz] at h2
  obtain ⟨h3, rfl⟩ := h3
  exact (s _ _ h1 (h3 h)).symm

/-- **The bound is not empty.** With 100 parties, of whom 23 and 10 fall silent, the chance of a certificate is at most
$3 / 2^{39}$ plus $100^2 \cdot 401$ over the number of hash values. -/
theorem echo_falls (μ : M) :
    (∑ B₀ ∈ powersetCard 23 (univ.erase (echo 99 M W Y).coord), ∑ B₁ ∈ powersetCard 10 B₀ᶜ,
        pr fun x : Unit × (W → Y) => ∃ a w, (echo 99 M W Y).Forms (fun _ _ => univ) 33 μ B₀ B₁ x.1 x.2 a w) /
      (Nat.choose 99 23 * Nat.choose 77 10) ≤ 3 * (1 / 2 ^ 39) + 100 ^ 2 * (401 / Fintype.card Y) := by
  have := same_hop 100 _ _ _ _ _ _ _ _ _ (echo 99 M W Y) (fun _ _ => univ) 33 23 10 3 400 μ (401 / Fintype.card Y)
    le_rfl (by norm_num) (fun _ R _ h => (echo_tr μ R _ _ h 3).1)
    (fun _ R _ _ _ => by rw [Network.hop, Tree.tr_map]; exact (echo_tr μ R _ _ 0 4).2) (by positivity)
    fun B₀ B₁ a h hne => (echo_bypass μ 400 B₀ B₁ a h hne).trans (by norm_num)
  refine this.trans (add_le_add ?_ (by norm_num))
  exact mul_le_mul_of_nonneg_left hop_numbers.1.1.le (by norm_num)

end LowerBounds.Rounds.Witness
