import LowerBounds.Aggregate.Salt.Control
/-! # The salt bound at its figures, for a salt in the clear and for a hashed salt

A salt of 256 bits that stands in each challenge point meets the premises at `s = 2^-256` with `β = 0`. Here is also a flat tree
whose salt passes through the oracle first: node `u` hashes its salt `ρ` to a digest `d = G(u, ρ)`, and its one challenge point
is `(u, d)`. The premise at `s = k / |R|` then asks that no digest have more than `k` salts above it. For salts and digests of
256 bits this fails on nearly all oracles at `s = 2^-256`, and holds on nearly all at `s = 2^-249`. -/
noncomputable section
namespace LowerBounds.Aggregate.Salt.Hashed
open Classical Function Finset LowerBounds.Oracle Witness Control

variable (n : ℕ) (R Y Z : Type) [Fintype R] [Fintype Y] [Fintype Z] [Nonempty R] [Nonempty Y] [Nonempty Z]

/-- The flat tree of `Witness.lean` with the digest of the salt in the place of the salt. -/
def hashed : Merge (Fin n × (R ⊕ Y)) Y (Fin n → Y × Z) n where
  Ω := (Fin n × Y × Y → Z) × (Fin n × Y → Y)
  V := (Fin n × Y × Y → Z) × (Fin n × Y → Y)
  R := R
  T := Y
  Obj := Fin n × Y × Z
  shown u ω := (fun p => if p.1 = u then ω.1 (u, p.2.1, ω.2 (u, p.2.1)) else ω.1 p, ω.2)
  obj u ω G r := (u, G (u, .inl (r u)), ω.1 (u, G (u, .inl (r u)), G (u, .inr (G (u, .inl (r u))))))
  root ω G r u := (G (u, .inl (r u)), ω.1 (u, G (u, .inl (r u)), G (u, .inr (G (u, .inl (r u))))))
  above u v G r o w := if w = u then o.2 else (G (w, .inl (r w)), v.1 (w, G (w, .inl (r w)), G (w, .inr (G (w, .inl (r w))))))
  points o _ := {(o.1, .inr o.2.1)}
  sim u v _ τ := ((u, τ, v.1 (u, τ, v.2 (u, τ))), [((u, .inr τ), v.2 (u, τ))])
  ver ω a := checkAll Y (fun x y => (a x.1).2 = ω.1 (x.1, (a x.1).1, y)) (List.ofFn fun u => (u, .inr (a u).1))
  root_eq u ω G r := by funext w; by_cases h : w = u <;> simp [h]
  order u v h ω G r ρ := by simp [update_of_ne h.ne]

abbrev Ch := ((Fin n × Y × Y → Z) × (Fin n × Y → Y)) × (Fin n × (R ⊕ Y) → Y) × (Fin n → R) × Y

omit [Fintype R] in
theorem forge_le {_ : Fintype (Ch n R Y Z)} (u : Fin n) : (Pr fun z : Ch n R Y Z =>
    z.1.1 (u, z.2.2.2, z.1.2 (u, z.2.2.2)) = z.1.1 (u, z.2.2.2, z.2.1 (u, .inr z.2.2.2))) ≤
      1 / Fintype.card Y + 1 / Fintype.card Z := by
  let lG : Lens (Ch n R Y Z) Y :=
    ⟨fun z => z.2.1 (u, .inr z.2.2.2), fun z y => (z.1, update z.2.1 (u, .inr z.2.2.2) y, z.2.2), by simp, by simp, by simp⟩
  let lA : Lens (Ch n R Y Z) Z := ⟨fun z => z.1.1 (u, z.2.2.2, z.2.1 (u, .inr z.2.2.2)),
    fun z c => ((update z.1.1 (u, z.2.2.2, z.2.1 (u, .inr z.2.2.2)) c, z.1.2), z.2), by simp, by simp, by simp⟩
  have h1 : (Pr fun z : Ch n R Y Z => z.2.1 (u, .inr z.2.2.2) = z.1.2 (u, z.2.2.2)) ≤ 1 / Fintype.card Y :=
    lG.Pr_le fun z => Pr_le_inv fun a b ha hb => by simp [lG] at ha hb; rw [ha, hb]
  have h2 : (Pr fun z : Ch n R Y Z => z.2.1 (u, .inr z.2.2.2) ≠ z.1.2 (u, z.2.2.2) ∧
      z.1.1 (u, z.2.2.2, z.1.2 (u, z.2.2.2)) = z.1.1 (u, z.2.2.2, z.2.1 (u, .inr z.2.2.2))) ≤ 1 / Fintype.card Z :=
    lA.Pr_le fun z => Pr_le_inv fun a b ha hb => by
      simp only [lA, update_self] at ha hb
      have ne : (u, z.2.2.2, z.1.2 (u, z.2.2.2)) ≠ (u, z.2.2.2, z.2.1 (u, .inr z.2.2.2)) := by simpa using ha.1.symm
      rw [update_of_ne ne] at ha hb
      rw [← ha.2, ← hb.2]
  exact (Pr_mono fun z hz => or_iff_not_imp_left.2 fun e => ⟨e, hz⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))

/-- The table of digests of one node is uniform. -/
theorem table {_ : Fintype (Ch n R Y Z)} (u : Fin n) (E : (R → Y) → Prop) :
    (Pr fun z : Ch n R Y Z => E fun ρ => z.2.1 (u, .inl ρ)) = Pr E := by
  have hf : Injective fun ρ : R => ((u, .inl ρ) : Fin n × (R ⊕ Y)) := fun a b h => by simpa using h
  let l : Lens (Fin n × (R ⊕ Y) → Y) (R → Y) := Lens.sub hf
  let lG : Lens (Ch n R Y Z) (R → Y) := ⟨fun z => l.get z.2.1, fun z b => (z.1, l.set z.2.1 b, z.2.2),
    fun z b => l.get_set _ _, fun z => by simp only [l.set_get], fun z a b => by simp only [l.set_set]⟩
  exact lG.Pr_get E

omit [Nonempty R] in
theorem agree (S : Finset R) (y : Y) : (Pr fun g : R → Y => ∀ ρ, ρ ∈ S → g ρ = y) ≤ (1 / Fintype.card Y) ^ S.card := by
  rw [Pr_pi fun ρ t => ρ ∈ S → t = y, ← prod_const, ← prod_mul_prod_compl S]
  have a : ∏ ρ ∈ S, (Pr fun t : Y => ρ ∈ S → t = y) ≤ ∏ _ρ ∈ S, (1 / Fintype.card Y : ℝ) :=
    prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun ρ h => Pr_le_inv fun a b ha hb => (ha h).trans (hb h).symm
  have b : ∏ ρ ∈ Sᶜ, (Pr fun t : Y => ρ ∈ S → t = y) ≤ 1 := prod_le_one₀ (fun _ _ => Pr_nonneg _) fun _ _ => Pr_le_one _
  exact (mul_le_mul a b (prod_nonneg fun _ _ => Pr_nonneg _) (by positivity)).trans (mul_one _).le

omit [Fintype R] [Fintype Y] [Fintype Z] [Nonempty R] [Nonempty Y] [Nonempty Z] in
theorem point (G : Fin n × (R ⊕ Y) → Y) (u : Fin n) (r : Fin n → R) (ρ : R) (x : Fin n × (R ⊕ Y)) :
    x ∈ ({(u, .inr (G (u, .inl (update r u ρ u))))} : Finset (Fin n × (R ⊕ Y))) ↔ x = (u, .inr (G (u, .inl ρ))) := by
  rw [update_self, mem_singleton]

theorem many {E : R → Prop} {k : ℕ} (h : (k : ℝ) / Fintype.card R < Pr E) : ∃ S : Finset R, S.card = k + 1 ∧ ∀ ρ ∈ S, E ρ := by
  unfold Pr at h
  have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  obtain ⟨S, hS, hk⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (Nat.cast_lt.1 ((div_lt_div_iff_of_pos_right hc).1 h)))
  exact ⟨S, hk, fun ρ hρ => by simpa using hS hρ⟩

theorem lone {E : R → Prop} (h : Pr E ≤ 1 / Fintype.card R) {a b : R} (ha : E a) (hb : E b) : a = b := by
  unfold Pr at h
  have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have h2 := (div_le_div_iff_of_pos_right hc).1 h
  exact card_le_one.1 (by exact_mod_cast h2) a (by simpa using ha) b (by simpa using hb)

/-- If the salt fails at `k / |R|`, some `k + 1` salts of one node share a digest. -/
theorem crowd (k : ℕ) (ω) (G) (h : ¬ (hashed n R Y Z).Salted (k / Fintype.card R) ω G) :
    ∃ p ∈ (univ : Finset (Fin n × Y)) ×ˢ powersetCard (k + 1) (univ : Finset R), ∀ ρ, ρ ∈ p.2 → G (p.1.1, .inl ρ) = p.1.2 := by
  simp only [Merge.Salted, not_forall, not_le] at h
  obtain ⟨u, r, x, h⟩ := h
  obtain ⟨S, hk, hS⟩ := many R h
  obtain ⟨ρ₀, h₀⟩ := card_pos.1 (show 0 < S.card by omega)
  have key : ∀ ρ ∈ S, x = (u, .inr (G (u, .inl ρ))) := fun ρ hρ => (point n R Y G u r ρ x).1 (hS ρ hρ)
  refine ⟨((u, G (u, .inl ρ₀)), S), mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, hk⟩⟩, fun ρ hρ => ?_⟩
  simpa using (key ρ hρ).symm.trans (key ρ₀ h₀)

theorem rare {_ : Fintype (Ch n R Y Z)} (k : ℕ) : (Pr fun z : Ch n R Y Z =>
    ∃ p ∈ (univ : Finset (Fin n × Y)) ×ˢ powersetCard (k + 1) (univ : Finset R), ∀ ρ, ρ ∈ p.2 → z.2.1 (p.1.1, .inl ρ) = p.1.2) ≤
      n * Fintype.card Y * (Fintype.card R).choose (k + 1) * (1 / Fintype.card Y) ^ (k + 1) := by
  refine (Pr_exists _ fun (p : (Fin n × Y) × Finset R) (z : Ch n R Y Z) =>
    ∀ ρ, ρ ∈ p.2 → z.2.1 (p.1.1, .inl ρ) = p.1.2).trans ?_
  refine (sum_le_card_nsmul _ _ ((1 / Fintype.card Y : ℝ) ^ (k + 1)) fun p hp => ?_).trans (le_of_eq ?_)
  · refine (table n R Y Z p.1.1 fun g => ∀ ρ, ρ ∈ p.2 → g ρ = p.1.2).le.trans ?_
    exact (mem_powersetCard.1 (mem_product.1 hp).2).2 ▸ agree R Y p.2 p.1.2
  · simp [card_product, card_powersetCard]

/-- The premises hold at `s = k / |R|`, but for the oracles under which `k + 1` salts of one node share a digest. -/
theorem premises (k : ℕ) : (hashed n R Y Z).Premises n 0 (1 / Fintype.card Y + 1 / Fintype.card Z) 0 (k / Fintype.card R)
    (n * Fintype.card Y * (Fintype.card R).choose (k + 1) * (1 / Fintype.card Y) ^ (k + 1)) where
  calls ω a G := (check_run Y _ G _).2.2.trans (by simp)
  complete := sure fun z => (check_run Y _ z.2.1 _).2.1 fun x hx => by
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hx; rfl
  unforged u := by
    refine le_trans (mono fun z hz => ?_) (forge_le n R Y Z u)
    have := ((check_run Y _ z.2.1 _).1 hz).1 (u, .inr ((hashed n R Y Z).forged u z u).1) (List.mem_ofFn.2 ⟨u, rfl⟩)
    simpa [hashed, Merge.forged, Merge.simulated] using this
  own u z p hp := by
    obtain rfl := List.mem_singleton.1 hp; exact mem_singleton_self _
  simulates u := never fun z hz => hz.2 (u, .inr (z.2.1 (u, .inl (z.2.2.1 u))))
    (((check_run Y _ z.2.1 _).1 hz.1).2.symm ▸ List.mem_ofFn.2 ⟨u, rfl⟩) (mem_singleton_self _)
  salted := (mono fun z hz => crowd n R Y Z k z.1 z.2.1 hz).trans (rare n R Y Z k)

/-- A table from a set to itself is one to one with chance at most one over the size of the set. -/
theorem injective_le : (Pr fun g : Y → Y => Injective g) ≤ 1 / Fintype.card Y := by
  let a : Y := Classical.arbitrary Y
  refine (Lens.at a).Pr_le fun g => Pr_le_inv fun b b' hb hb' => ?_
  change Injective (update g a b) at hb
  change Injective (update g a b') at hb'
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hb') b
  by_cases e : x = a
  · rw [e, update_self] at hx; exact hx.symm
  · rw [update_of_ne e] at hx
    exact absurd (hb (by rw [update_of_ne e, update_self, hx])) e

/-- At `s = 1 / |R|` the salt asks that no two salts of a node share a digest. -/
theorem apart (ω) (G) (h : (hashed n R Y Z).Salted (1 / Fintype.card R) ω G) (u : Fin n) :
    Injective fun ρ : R => G (u, .inl ρ) := fun a b e =>
  lone R (h u (fun _ => a) (u, .inr (G (u, .inl a)))) ((point n R Y G u _ a _).2 rfl)
    ((point n R Y G u _ b _).2 (congrArg (fun y => ((u, .inr y) : Fin n × (R ⊕ Y))) e))

theorem rest {Ω : Type} {_ : Fintype Ω} [Nonempty Ω] {E : Ω → Prop} {c : ℝ} (h : Pr E ≤ c) : 1 - c ≤ Pr fun z => ¬ E z := by
  rw [Pr_not]; exact sub_le_sub_left h 1

theorem forced (h0 : 0 < n) {q : ℕ} {δ ε ζ β : ℝ} (p : (hashed n Y Y Z).Premises q δ ε ζ (1 / Fintype.card Y) β) :
    1 - 1 / Fintype.card Y ≤ β := by
  refine le_trans ?_ p.salted
  refine rest ((mono fun z hz => apart n Y Y Z z.1 z.2.1 hz ⟨0, h0⟩).trans ?_)
  exact (table n Y Y Z ⟨0, h0⟩ Injective).le.trans (injective_le Y)

/-- Salts and digests of 256 bits. -/
abbrev Word := Fin 256 → ZMod 2

theorem card_word : Fintype.card Word = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem card_tag : Fintype.card Tag = 2 ^ 128 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem few (hn : n ≤ 2 ^ 30) : (n : ℝ) * (1 / 2 ^ 127 + 0) ≤ 1 / 2 ^ 97 := by
  have n1 : (n : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)

/-- **Witness at the figures.** Up to `2^30` nodes whose 256-bit salts stand in the challenge points meet the premises of
`Bits` at `2^30` calls and `s = 2^-256`, and one less the errors exceeds one half in both parts. -/
theorem clear (hn : n ≤ 2 ^ 30) : (summed n Word Tag Tag).Premises (2 ^ 30) 0 (1 / 2 ^ 127) 0 (1 / 2 ^ 256) 0 ∧
    (1 / 2 : ℝ) < 1 - 0 - 0 - n * (1 / 2 ^ 127 + 0) ∧ (1 / 2 : ℝ) < 1 - 0 - 0 - 128 * (1 / 2 ^ 127 + 0) := by
  have p := (tight n Word Tag Tag).1
  rw [card_tag, card_word, Nat.cast_pow 2 256, Nat.cast_ofNat] at p
  exact ⟨⟨fun ω a G => (p.calls ω a G).trans hn, p.complete, fun u => (p.unforged u).trans (by norm_num), p.own,
    p.simulates, p.salted⟩, by linarith [few n hn, show (1 : ℝ) / 2 ^ 97 < 1 / 2 by norm_num], by norm_num⟩

theorem share (N : ℕ) (x : ℝ) (hx : x ≤ 2 ^ 30) (c : (N : ℝ) = 2 ^ 256) :
    x * N * N.choose (128 + 1) * (1 / N) ^ (128 + 1) ≤ 1 / 2 ^ 128 := by
  have f : (2 : ℝ) ^ 30 * 2 ^ 256 * 2 ^ 128 ≤ (128 + 1).factorial := by
    exact_mod_cast (show 2 ^ 30 * 2 ^ 256 * 2 ^ 128 ≤ (128 + 1).factorial by decide +kernel)
  have ch : (N.choose (128 + 1) : ℝ) ≤ (N : ℝ) ^ (128 + 1) / (128 + 1).factorial := Nat.choose_le_pow_div _ _
  have w : (0 : ℝ) < N := by rw [c]; positivity
  have one : (N : ℝ) ^ (128 + 1) * (1 / N) ^ (128 + 1) = 1 := by rw [← mul_pow, mul_one_div_cancel w.ne', one_pow]
  have C0 : (0 : ℝ) ≤ N.choose (128 + 1) := Nat.cast_nonneg _
  generalize (N.choose (128 + 1) : ℝ) = C at ch C0
  generalize ((128 + 1).factorial : ℝ) = F at ch f
  have i : (0 : ℝ) < (1 / N) ^ (128 + 1) := by positivity
  generalize (1 / N : ℝ) ^ (128 + 1) = I at one i
  generalize (N : ℝ) ^ (128 + 1) = P at one ch
  have F0 : 0 < F := lt_of_lt_of_le (by positivity) f
  have e : C * I ≤ 1 / F := (mul_le_mul_of_nonneg_right ch i.le).trans (by rw [div_mul_eq_mul_div, one])
  have e2 : (1 : ℝ) / F ≤ 1 / (2 ^ 30 * 2 ^ 256 * 2 ^ 128) := one_div_le_one_div_of_le (by positivity) f
  calc x * N * C * I = x * (N * (C * I)) := by ring
    _ ≤ 2 ^ 30 * (N * (C * I)) := mul_le_mul_of_nonneg_right hx (mul_nonneg w.le (mul_nonneg C0 i.le))
    _ ≤ 2 ^ 30 * (N * (1 / (2 ^ 30 * 2 ^ 256 * 2 ^ 128))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e.trans e2) w.le) (by positivity)
    _ = 1 / 2 ^ 128 := by rw [c]; norm_num

/-- **Witness for a hashed salt.** Up to `2^30` nodes whose 256-bit salts enter through a digest of 256 bits meet the premises
of `Bits` at `2^30` calls and `s = 2^-249`, but for a share `2^-128` of oracles. -/
theorem kept (hn : n ≤ 2 ^ 30) : (hashed n Word Word Tag).Premises (2 ^ 30) 0 (1 / 2 ^ 127) 0 (1 / 2 ^ 249) (1 / 2 ^ 128) ∧
    (1 / 2 : ℝ) < 1 - 0 - 1 / 2 ^ 128 - n * (1 / 2 ^ 127 + 0) := by
  have p := premises n Word Word Tag 128
  have n1 : (n : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hn
  have c : (Fintype.card Word : ℝ) = 2 ^ 256 := by rw [card_word]; norm_num
  have t : (Fintype.card Tag : ℝ) = 2 ^ 128 := by rw [card_tag]; norm_num
  have b := share (Fintype.card Word) n n1 c
  have s : ((128 : ℕ) : ℝ) / Fintype.card Word = 1 / 2 ^ 249 := by rw [c]; norm_num
  rw [s] at p
  refine ⟨⟨fun ω a G => (p.calls ω a G).trans hn, p.complete, fun u => (p.unforged u).trans (by rw [c, t]; norm_num), p.own,
    p.simulates, p.salted.trans b⟩, ?_⟩
  linarith [few n hn, show (1 : ℝ) / 2 ^ 97 + 1 / 2 ^ 128 < 1 / 2 by norm_num]

/-- **Control.** In the same tree the premises at `s = 2^-256` force `β ≥ 1 - 2^-256`, so the left side of `Size` is at most `2^-256`
before the errors of completeness, forgery and simulation are taken off. -/
theorem control (h0 : 0 < n) (q : ℕ) (δ ε ζ β : ℝ) (p : (hashed n Word Word Tag).Premises q δ ε ζ (1 / 2 ^ 256) β) :
    1 - 1 / 2 ^ 256 ≤ β := by
  have c : (Fintype.card Word : ℝ) = 2 ^ 256 := by rw [card_word]; norm_num
  have e : (1 : ℝ) / 2 ^ 256 = 1 / Fintype.card Word := congrArg _ c.symm
  exact e ▸ forced n Word Tag h0 (e ▸ p)
end LowerBounds.Aggregate.Salt.Hashed
