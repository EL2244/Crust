import Witness.Penalty
/-! Runs of the contract with a penalty under disabling: one that pays, and one that loses for each hypothesis of Appendix A. -/
namespace Upgrade.Cover.Penalty
open Tx Wit Key Item
variable (F : Flags) (d : Disabling) (Δ b m : ℕ) (τ : Tx) (ω : Wit) (θ : Option Wit)

/-- `cheat` is in block 0, `τ` in block `m`, and the theft, if any, in the next one. The party switches at `b`. -/
def story : Run (contract F) where
  events _ := ∅
  mined h t w := h = 0 ∧ t = cheat ∧ w = free ∨ h = m ∧ t = τ ∧ w = ω ∨ h = m + 1 ∧ t = theft ∧ θ = some w
  sent s t w := t = penalty ∧ (s = 0 ∧ (0 < b ∨ F.other ∨ F.locked) ∧ w = ecc ∨
    (s = 0 ∧ b = 0 ∨ s = b ∧ 0 < b ∧ b < m ∧ d.c < Δ) ∧ ¬ F.other ∧ ¬ F.locked ∧ w = pqc)

variable {F d Δ b m τ ω θ} {l : ℕ} {sh : ℕ → Prop} (hτ : τ = sweep ∧ F.δ ≤ m ∨ τ = penalty)
include hτ

omit hτ in
theorem first_iff {e} : First (story F d Δ b m τ ω θ).outline e ↔ e = 0 := by
  have : First (story F d Δ b m τ ω θ).outline 0 := ⟨⟨_, .inl ⟨rfl, rfl, rfl⟩⟩, by simp⟩
  exact ⟨(·.unique this), (· ▸ this)⟩

theorem settled_iff {h} : Settled (story F d Δ b m τ ω θ).outline penalty h ↔ m ≤ h := by
  constructor
  · rintro ⟨s, a, t, ⟨w, ⟨-, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩⟩, k⟩
    exacts [by simp at k, a, by simp at k]
  · exact fun a => ⟨m, a, τ, ⟨ω, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩, by rcases hτ with ⟨rfl, -⟩ | rfl <;> simp⟩

omit hτ in
theorem makes_iff {o s} : Makes (P := contract F) o s penalty pqc ↔ ¬ F.other ∧ ¬ F.locked :=
  ⟨fun k => ⟨k.1.2, fun l => let ⟨_, _, g⟩ := k.2 _ (.inl rfl); g l rfl⟩,
    fun k => ⟨⟨rfl, k.1⟩, fun _ _ => ⟨0, by omega, fun l => (k.2 l).elim⟩⟩⟩

/-- The story is a run under disabling, where the nodes hold `g h` for the penalty. -/
theorem disabled (m0 : 0 < m) (Δ0 : 0 < Δ) (g : ℕ → Option Wit)
    (v₁ : (story F d Δ b m τ ω θ).Spends m τ ω) (v₂ : ∀ w ∈ θ, (story F d Δ b m τ ω θ).Spends (m + 1) theft w)
    (cut : d.c + d.valid < m → (contract F).pqc ω)
    (origin : ∀ h w, g h = some w → (story F d Δ b m τ ω θ).Spends (h + 1) penalty w)
    (accept : ∀ h w, (story F d Δ b m τ ω θ).sent h penalty w → (contract F).pqc w ∨ h < d.c →
      m ≤ h ∨ ∃ w', g h = some w' ∧ (d.replace → (contract F).pqc w → (contract F).pqc w'))
    (keep : ∀ h w, g h = some w → g (h + 1) = some w ∨ m ≤ h + 1 ∨ ¬ (contract F).pqc w ∧
      (d.c + d.lag ≤ h + 1 ∨ d.replace ∧ ∃ w', g (h + 1) = some w' ∧ (contract F).pqc w'))
    (evict : ∀ h w, g h = some w → d.c + d.lag ≤ h → (contract F).pqc w)
    (confirm : ∀ s w, g s = some w → g (s + Δ - 1) = some w → (contract F).pqc w ∨ s + Δ ≤ d.c → m ≤ s + Δ) :
    Disabled d Δ b (story F d Δ b m τ ω θ) := by
  have call : ∀ t e, (contract F).called (story F d Δ b m τ ω θ).outline t = some e ↔ t = penalty ∧ e = 0 :=
    fun t e => by rw [called_iff, first_iff]
  have blk : ∀ h t, t ∈ (story F d Δ b m τ ω θ).outline.block h → t = cheat ∨ h = m ∧ t = τ ∨ t = theft := by
    rintro h t ⟨w, k | k | k⟩ <;> simp [k]
  refine ⟨⟨⟨fun h k => ⟨0, first_iff.2 rfl, ?_⟩, fun h k => ⟨0, first_iff.2 rfl, ?_⟩, ?_⟩, by simp [story],
    ?_, fun h t w x _ _ => ⟨0, by omega, by simp⟩, ?_, ?_⟩, ?_,
    ⟨fun h t => if t = penalty then g h else none, fun _ _ => none, ?_, ?_, ?_, ?_, nofun, ?_⟩, ?_⟩
  · have := blk _ _ k; rcases hτ with ⟨rfl, a⟩ | rfl <;> simp_all
  · have := blk _ _ k; simp at this; omega
  · rintro ⟨⟨h, k⟩, h', k'⟩
    have := blk _ _ k; have := blk _ _ k'; rcases hτ with ⟨rfl, a⟩ | rfl <;> simp_all
  · rintro h t w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, k⟩)
    · exact ⟨.inl rfl, by rintro _ rfl; exact .inr (.inl (by simp))⟩
    exacts [v₁, v₂ _ k]
  · rintro s t w ⟨rfl, ⟨rfl, -, rfl⟩ | ⟨-, a, a', rfl⟩⟩
    · exact ⟨⟨rfl, fun i k => ⟨0, le_rfl, by rintro - rfl; simp at k⟩⟩, 0, (call ..).2 ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨makes_iff.2 ⟨a, a'⟩, 0, (call ..).2 ⟨rfl, rfl⟩, .inr ⟨by omega, rfl⟩⟩
  · intro t e c
    obtain ⟨rfl, rfl⟩ := (call ..).1 c
    by_cases k : 0 < b ∨ F.other ∨ F.locked
    · exact ⟨ecc, rfl, .inl ⟨rfl, k, rfl⟩⟩
    · exact ⟨pqc, rfl, .inr (by simp_all)⟩
  · rintro h t w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, k⟩) c
    · simp
    · exact cut c
    · have := (v₂ _ k).1; cases w <;> simp_all
  · intro h t w k; split_ifs at k with a; exact a ▸ origin h w k
  · intro h t w k; obtain rfl := k.1
    simpa only [settled_iff hτ, ite_true] using fun c => (accept h w k c).imp_right .inl
  · intro h t w k; split_ifs at k with a; subst a
    simpa only [settled_iff hτ, ite_true] using (keep h w k).imp_right (·.imp_right .inl)
  · intro h t w k; split_ifs at k with a; exact evict h w k
  · intro t e s w c _ k k' p _ _
    obtain ⟨rfl, rfl⟩ := (call ..).1 c
    refine (settled_iff hτ).2 (confirm s w k ?_ p)
    exact k' _ (by omega) (by omega)
  · intro s t w
    by_cases a : t = penalty
    swap; · simp only [call]; simp [story, a]
    subst a
    simp only [call, Pending, settled_iff hτ, makes_iff]
    simp only [story]
    by_cases F.other <;> by_cases F.locked <;> simp [*, and_assoc]

omit hτ
/-- What the party has sent, the adversary has. -/
theorem spends_sent {h s w} (lt : s < h) (k : (story F d Δ b m τ ω θ).sent s penalty w) :
    (story F d Δ b m τ ω θ).Spends h penalty w := by
  refine ⟨by rcases k.2 with k | k <;> simp [k], fun i g => ?_⟩
  have : (story F d Δ b m τ ω θ).Seen h i := .inr ⟨s, lt, _, w, k, g⟩
  cases i
  exacts [this, .inl this]

theorem spends_own {h t w} (c : (contract F).completes t w) (k : w = free ∨ w = ecc' ∨ w = pqc') :
    (story F d Δ b m τ ω θ).Spends h t w :=
  ⟨c, by rcases k with rfl | rfl | rfl <;> rintro _ rfl <;> exact .inr (.inl (by simp))⟩

theorem pays_nothing (k : τ = sweep ∨ θ ≠ none) : ¬ 1 ≤ (contract F).payout (story F d Δ b m τ ω θ).outline := by
  have : In (story F d Δ b m τ ω θ).outline sweep ∨ In (story F d Δ b m τ ω θ).outline theft := by
    rcases k with rfl | k
    · exact .inl ⟨m, ω, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 k
      exact .inr ⟨m + 1, w, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
  rcases this with k | k <;> simp [k]

/-- The sweep wins at height `δ`, where the nodes hold `w` below height `j` and `w'` from there on. -/
theorem swept (δ0 : 0 < F.δ) (Δ0 : 0 < Δ) (j : ℕ) (w : Wit) (w' : Option Wit)
    (o : ∀ h < j, (story F d Δ b F.δ sweep free none).Spends (h + 1) penalty w)
    (o' : ∀ x ∈ w', ∀ h, j ≤ h → (story F d Δ b F.δ sweep free none).Spends (h + 1) penalty x)
    (np : w = ecc ∨ w = ecc') (p : ∀ x ∈ w', x = pqc ∨ x = pqc')
    (accept : ∀ h x, (story F d Δ b F.δ sweep free none).sent h penalty x → (contract F).pqc x ∨ h < d.c →
      F.δ ≤ h ∨ (h < j ∧ (d.replace → x ≠ pqc)) ∨ j ≤ h ∧ w' ≠ none)
    (go : d.c + d.lag = j ∨ j ≤ d.c + d.lag ∧ d.replace ∧ w' ≠ none)
    (early : ∀ s, s + Δ ≤ j → s + Δ ≤ d.c → F.δ ≤ s + Δ) (late : w' ≠ none → F.δ ≤ j + Δ) :
    ¬ Safe (contract F) 1 d Δ b := fun S => by
  refine pays_nothing (.inl rfl) (S _ (disabled (ω := free) (θ := none) (.inl ⟨rfl, le_rfl⟩) δ0 Δ0 (fun h => if h < j then some w else w')
    (spends_own (.inr rfl) (.inl rfl)) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_))
  · intro h x k; split_ifs at k with a
    exacts [Option.some.inj k ▸ o h a, o' x k h (by omega)]
  · intro h x k c
    rcases accept h x k c with a | ⟨a, r⟩ | ⟨a, r⟩
    · exact .inl a
    · refine .inr ⟨w, by simp [a], fun re q => ?_⟩
      rcases k.2 with k | k
      · simp [k] at q
      · exact (r re k.2.2.2).elim
    · obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 r
      exact .inr ⟨y, by simp [a], fun _ _ => by rcases p y rfl with rfl | rfl <;> simp⟩
  · intro h x k
    by_cases a : h + 1 = j
    · subst a
      obtain rfl : w = x := by simpa using k
      refine .inr (.inr ⟨by rcases np with rfl | rfl <;> simp, go.imp (by omega) fun ⟨_, re, r⟩ => ⟨re, ?_⟩⟩)
      obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 r
      exact ⟨y, by simp, by rcases p y rfl with rfl | rfl <;> simp⟩
    · left; rw [← k]; split_ifs <;> first | rfl | omega
  · intro h x k c; split_ifs at k with a
    · omega
    · rcases p x k with rfl | rfl <;> simp
  · intro s x k k' c
    split_ifs at k k' with a a'
    · obtain rfl := Option.some.inj k
      exact early s (by omega) (c.resolve_left (by rcases np with rfl | rfl <;> simp))
    · obtain rfl := Option.some.inj k
      rcases np with rfl | rfl <;> simpa using p _ k'
    · omega
    · have := late (by simp [k]); omega

/-- The party answers with the backup witness, which is mined at once. -/
theorem quick (Δ0 : 0 < Δ) (h₁ : ¬ F.other) (h₂ : ¬ F.locked)
    (v : ∀ w ∈ θ, (story F d Δ 0 1 penalty pqc θ).Spends 2 theft w) : Disabled d Δ 0 (story F d Δ 0 1 penalty pqc θ) := by
  have s : (story F d Δ 0 1 penalty pqc θ).sent 0 penalty pqc := ⟨rfl, .inr ⟨.inl ⟨rfl, rfl⟩, h₁, h₂, rfl⟩⟩
  refine disabled (.inr rfl) one_pos Δ0 (fun _ => some pqc) (spends_sent one_pos s) v (by simp) ?_ ?_ ?_ ?_ ?_
  · rintro h _ ⟨⟩; exact spends_sent (by omega) s
  · exact fun _ _ _ _ => .inr ⟨_, rfl, by simp⟩
  · exact fun _ _ k => .inl k
  · rintro h _ ⟨⟩; simp
  · intros; omega

theorem sent_ecc (h : 0 < b) : (story F d Δ b m τ ω θ).sent 0 penalty ecc := ⟨rfl, .inl ⟨rfl, .inl h, rfl⟩⟩
theorem sent_again (h : 0 < b) (h' : b < m) (c : d.c < Δ) (h₁ : ¬ F.other) (h₂ : ¬ F.locked) :
    (story F d Δ b m τ ω θ).sent b penalty pqc := ⟨rfl, .inr ⟨.inr ⟨rfl, h, h', c⟩, h₁, h₂, rfl⟩⟩

/-! ### The premises hold together -/

/-- The contract without flaws meets every hypothesis on the protocol, for any allowance below its delay. -/
theorem premises {D δ : ℕ} (le : Δ ≤ D) (lt : D < δ) : let P := contract {δ}
    Able P ∧ Covered P ∧ Ordered P ∧ Guarantees P 1 Δ D ∧ Alone P (¬ P.pqc ·) ∧ Alone P P.pqc :=
  ⟨able, covered id id id id id, ordered, guarantees le lt, alone_ecc id, alone_pqc id⟩

/-- Under any rule of disabling there is a run in which the adversary cheats and the party takes the penalty. -/
theorem run_exists (δ : ℕ) (Δ0 : 0 < Δ) : ∃ r : Run (contract {δ}), Disabled d Δ 0 r ∧ r.mined 0 cheat free ∧ r.mined 1 penalty pqc :=
  ⟨_, quick (θ := none) Δ0 id id (by simp), .inl ⟨rfl, rfl, rfl⟩, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Without notice, a penalty sent through the ECC leaf and sent again can take all of `2Δ - 1` blocks. -/
theorem run_takes_allowance (δ : ℕ) (h : 2 ≤ Δ) : ∃ r : Run (contract {δ}), Disabled ⟨Δ - 1, 0, False, l, sh⟩ Δ (Δ - 1) r ∧
    r.sent 0 penalty ecc ∧ r.sent (Δ - 1) penalty pqc ∧ (contract {δ}).called r.outline penalty = some 0 ∧
    ¬ Settled r.outline penalty (2 * Δ - 2) ∧ r.mined (2 * Δ - 1) penalty pqc := by
  have s₀ := sent_ecc (F := {δ}) (d := ⟨Δ - 1, 0, False, l, sh⟩) (Δ := Δ) (b := Δ - 1) (m := 2 * Δ - 1) (τ := penalty) (ω := pqc)
    (θ := none) (by omega)
  have s₁ := sent_again (F := {δ}) (d := ⟨Δ - 1, 0, False, l, sh⟩) (Δ := Δ) (b := Δ - 1) (m := 2 * Δ - 1) (τ := penalty) (ω := pqc)
    (θ := none) (by omega) (by omega) (by simp; omega) id id
  refine ⟨_, disabled (.inr rfl) (by omega) (by omega) (fun h => if h < Δ - 1 then some ecc else some pqc)
    (spends_sent (by omega) s₁) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_, s₀, s₁, called_iff.2 ⟨rfl, first_iff.2 rfl⟩,
    by rw [settled_iff (.inr rfl)]; omega, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
  · intro h w k; split_ifs at k <;> cases k
    exacts [spends_sent (by omega) s₀, spends_sent (by omega) s₁]
  · intro h w _ _; right; split_ifs <;> simp
  · intro h w k; split_ifs at k ⊢ <;> cases k <;> simp <;> omega
  · intro h w k; split_ifs at k <;> cases k <;> simp; omega
  · intro s w k k'; split_ifs at k k' <;> cases k <;> cases k' <;> simp <;> omega

/-- Under the rule of Appendix B, which fires at `t` with delay `D` and stops relay `m` blocks early, a block may hold the
ECC witness after relay has stopped, up to height `t + D - 1`. -/
theorem run_mined_late (δ : ℕ) {t D m c j : ℕ} (hc : c + m + 1 = t + D) (c0 : 0 < c) (late : c < Δ) (cj : c < j)
    (valid : j < t + D) (soon : j ≤ c + Δ) :
    ∃ r : Run (contract {δ}), Disabled ⟨c, 0, False, m, sh⟩ Δ c r ∧ r.mined j penalty ecc := by
  have s₀ := sent_ecc (F := {δ}) (d := ⟨c, 0, False, m, sh⟩) (Δ := Δ) (b := c) (m := j) (τ := penalty) (ω := ecc) (θ := none) c0
  have s₁ := sent_again (F := {δ}) (d := ⟨c, 0, False, m, sh⟩) (Δ := Δ) (b := c) (m := j) (τ := penalty) (ω := ecc)
    (θ := none) c0 cj late id id
  refine ⟨_, disabled (.inr rfl) (by omega) (by omega) (fun h => if h < c then some ecc else some pqc)
    (spends_sent (by omega) s₀) (by simp) (by simp; omega) ?_ ?_ ?_ ?_ ?_, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
  · intro h w k; split_ifs at k <;> cases k
    exacts [spends_sent (by omega) s₀, spends_sent (by omega) s₁]
  · intro h w _ _; right; split_ifs <;> simp
  · intro h w k; split_ifs at k ⊢ <;> cases k <;> simp <;> omega
  · intro h w k; split_ifs at k <;> cases k <;> simp; omega
  · intro s w k k'; split_ifs at k k' <;> cases k <;> cases k' <;> simp <;> omega

/-! ### Timing -/

/-- With `Δ - 2` blocks' notice from height 1 the party loses, wherever it switches. -/
theorem short_notice (h : 2 ≤ Δ) (b₁ : 1 ≤ b) (b₂ : b ≤ Δ - 1) : ¬ Safe (contract {δ := Δ + 1}) 1 ⟨Δ - 1, 0, False, l, sh⟩ Δ b := by
  refine swept (by simp) (by omega) (Δ - 1) ecc (if b = Δ - 1 then some pqc else none)
    (fun _ _ => spends_sent (by omega) (sent_ecc b₁)) (fun x k h _ => ?_) (.inl rfl) (by simp) ?_ (.inl rfl)
    (by omega) (fun _ => by simp; omega)
  · obtain ⟨e, rfl⟩ : b = Δ - 1 ∧ pqc = x := by simpa using k
    exact spends_sent (s := b) (by omega) (sent_again b₁ (by simp; omega) (by simp; omega) id id)
  · rintro h x ⟨-, k⟩ -; simp at k ⊢; omega

/-- Without notice, an allowance of `2Δ - 2` is too little. -/
theorem short_allowance (h : 2 ≤ Δ) : ¬ Safe (contract {δ := 2 * Δ - 1}) 1 ⟨Δ - 1, 0, False, l, sh⟩ Δ (Δ - 1) := by
  refine swept (by simp; omega) (by omega) (Δ - 1) ecc (some pqc)
    (fun _ _ => spends_sent (by omega) (sent_ecc (by omega))) ?_ (.inl rfl) (by simp) ?_ (.inl rfl)
    (by omega) (fun _ => by simp; omega)
  · rintro _ ⟨⟩ h _
    exact spends_sent (s := Δ - 1) (by omega) (sent_again (by omega) (by simp; omega) (by simp; omega) id id)
  · rintro h x ⟨-, k⟩ -; simp at k ⊢; omega

/-- If nodes hold ECC spends one block past the cutoff, an allowance of `2Δ - 1` is too little,
even for a party that waits for the eviction. -/
theorem held_spends (h : 2 ≤ Δ) (hb : b = Δ - 1 ∨ b = Δ) : ¬ Safe (contract {δ := 2 * Δ}) 1 ⟨Δ - 1, 1, False, l, sh⟩ Δ b := by
  refine swept (by simp; omega) (by omega) Δ ecc (if b = Δ then some pqc else none)
    (fun _ _ => spends_sent (by omega) (sent_ecc (by omega))) (fun x k h _ => ?_) (.inl rfl) (by simp) ?_
    (.inl (by simp; omega)) (by simp; omega) (fun _ => by simp; omega)
  · obtain ⟨e, rfl⟩ : b = Δ ∧ pqc = x := by simpa using k
    exact spends_sent (s := b) (by omega) (sent_again (by omega) (by simp; omega) (by simp; omega) id id)
  · rintro h x ⟨-, k⟩ -; simp at k ⊢; omega

/-- If another can make the ECC witness, `Δ - 1` blocks' notice from height 0 does not help. -/
theorem shared_ecc (h : 2 ≤ Δ) : ¬ Safe (contract {δ := Δ + 1, sharedEcc := True}) 1 ⟨Δ - 1, 0, False, l, sh⟩ Δ 0 := by
  refine swept (by simp) (by omega) (Δ - 1) ecc' none
    (fun _ _ => spends_own (by simp) (by simp)) (by simp) (.inr rfl) (by simp) ?_ (.inl rfl) (by omega) (by simp)
  rintro h x ⟨-, k⟩ -; simp at k ⊢; omega

/-- With replacement, `n + k = Δ - 2` is too little. The announcement is at `k + 1`. -/
theorem short_sum {n k : ℕ} (h : n + k + 2 = Δ) :
    ¬ Safe (contract {δ := Δ + k + 1}) 1 ⟨k + 1 + n, 0, True, l, sh⟩ Δ (k + 1) := by
  refine swept (by simp) (by omega) (k + 1) ecc (some pqc)
    (fun _ _ => spends_sent (by omega) (sent_ecc (by omega))) ?_ (.inl rfl) (by simp) ?_ (.inr (by simp))
    (by omega) (fun _ => by simp; omega)
  · rintro _ ⟨⟩ h _
    exact spends_sent (s := k + 1) (by omega) (sent_again (by omega) (by simp; omega) (by simp; omega) id id)
  · rintro h x ⟨-, ⟨rfl, -, rfl⟩ | k⟩ - <;> simp at *; omega

/-- With replacement, another who can make a PQC witness restarts the wait, however long the notice from height 1. -/
theorem shared_pqc {n : ℕ} (h : 2 ≤ Δ) (hn : Δ ≤ n + 1) :
    ¬ Safe (contract {δ := Δ + 1, sharedPqc := True}) 1 ⟨1 + n, 0, True, l, sh⟩ Δ 1 := by
  refine swept (by simp) (by omega) (Δ - 1) ecc (some pqc')
    (fun _ _ => spends_sent (by omega) (sent_ecc one_pos)) ?_ (.inl rfl) (by simp) ?_ (.inr (by simp; omega))
    (by omega) (fun _ => by simp; omega)
  · rintro _ ⟨⟩ h _; exact spends_own (by simp) (by simp)
  · rintro h x ⟨-, ⟨rfl, -, rfl⟩ | k⟩ - <;> simp at * <;> omega

/-! ### Cover -/

/-- The party loses if its backup witness is for another txid, or if it cannot make it, however long the delay. -/
theorem uncovered (δ0 : 0 < F.δ) (Δ0 : 0 < Δ) (h : F.other ∨ F.locked) : ¬ Safe (contract F) 1 ⟨0, 0, False, l, sh⟩ Δ 0 := by
  refine swept δ0 Δ0 0 ecc none (by simp) (by simp) (.inl rfl) (by simp) ?_ (.inl rfl) (by omega) (by simp)
  rintro _ x ⟨-, ⟨rfl, -, rfl⟩ | k⟩ c
  · simp at c
  · tauto

theorem stolen (Δ0 : 0 < Δ) (h₁ : ¬ F.other) (h₂ : ¬ F.locked) (w : Wit)
    (v : (∀ i ∈ (contract F).items pqc, (story F d Δ 0 1 penalty pqc (some w)).Seen 2 i) →
      (story F d Δ 0 1 penalty pqc (some w)).Spends 2 theft w) : ¬ Safe (contract F) 1 d Δ 0 := fun S =>
  pays_nothing (.inr (by simp)) (S _ (quick (θ := some w) Δ0 h₁ h₂ (by
    rintro _ ⟨⟩
    exact v fun i k => .inr ⟨0, two_pos, _, _, ⟨rfl, .inr ⟨.inl ⟨rfl, rfl⟩, h₁, h₂, rfl⟩⟩, k⟩)))

/-- It loses, under any rule of disabling, if the backup witness reveals a preimage, -/
theorem revealed_preimage (δ : ℕ) (Δ0 : 0 < Δ) : ¬ Safe (contract {δ, reveals := True}) 1 d Δ 0 :=
  stolen Δ0 id id bySecret fun v => ⟨rfl, by rintro _ rfl; exact v _ (by simp)⟩

/-- if a one-time key signs a second message, -/
theorem reused_key (δ : ℕ) (Δ0 : 0 < Δ) : ¬ Safe (contract {δ, reuses := True}) 1 d Δ 0 :=
  stolen Δ0 id id byOnce fun v => ⟨rfl, by
    rintro _ rfl; exact .inr (.inr ⟨rfl, 0, 1, by simp, .inl ⟨0, by omega, rfl⟩, v _ (by simp)⟩)⟩

/-- or if its signature completes another transaction. -/
theorem loose_signature (δ : ℕ) (Δ0 : 0 < Δ) : ¬ Safe (contract {δ, loose := True}) 1 d Δ 0 :=
  stolen Δ0 id id byLoose fun v => ⟨⟨rfl, trivial⟩, by rintro _ rfl; exact .inl (v _ (by simp))⟩

end Upgrade.Cover.Penalty

namespace Upgrade.Cover

/-- Two events, each with a secret of its own. The adversary is given one of the secrets at height 1. -/
@[reducible] def locks : Protocol where
  Event := Bool
  Tx := Empty
  Wit := Unit
  Secret := Bool
  Key := Unit
  Msg := Unit
  items _ := ∅
  pqc _ := True
  completes _ _ := True
  conflict _ _ := False
  ancestor _ _ := False
  consistent _ := True
  needs v := {v}
  own _ := True
  oneTime _ := False
  given _ s := {i | s = 1 ∧ i = .preimage true}
  gets _ _ := ∅
  called _ _ := none
  usual _ _ := ()
  backup _ _ := ()
  payout _ := 0

/-- The adversary can cause an event once it has the secret, and not before. -/
theorem event_needs_secret (h : ℕ) (v : Bool) :
    Run.Legal (P := locks) ⟨fun s => {x | s = h ∧ x = v}, fun _ t => t.elim, fun _ t => t.elim⟩ ↔ v = true ∧ 1 ≤ h := by
  refine ⟨fun L => ?_, fun ⟨e, le⟩ => ⟨trivial, ?_, fun _ t => t.elim, fun _ t => t.elim, fun _ t => t.elim, fun t => t.elim⟩⟩
  · obtain ⟨s, le, rfl, e⟩ | ⟨_, _, t, _⟩ := L.caused h v ⟨rfl, rfl⟩ v rfl
    exacts [⟨Item.preimage.inj e, le⟩, t.elim]
  · rintro _ _ ⟨rfl, rfl⟩ _ rfl
    exact .inl ⟨1, le, rfl, e ▸ rfl⟩

/-- A PQC witness can be a rival as soon as nodes can hold it. -/
theorem held_as_rival {P d Δ} {r : Run P} {held} (N : Nodes d Δ r held fun _ _ => none)
    (p : ∀ h t w, held h t = some w → P.pqc w) : Nodes d Δ r held held :=
  ⟨N.origin, N.accept, fun h t w k => (N.keep h t w k).imp_right (.imp_right (.imp_right (.imp_right nofun))), N.evict,
    fun h t w k => ⟨⟨t, N.origin h t w k⟩, fun _ => p h t w k⟩,
    fun t e s w c le k k' q _ up => N.confirm t e s w c le k k' q nofun fun a an =>
      (up a an).imp fun _ g h x y => (g h x y).imp_right fun g => ⟨g.1, g.2.1, nofun⟩⟩

end Upgrade.Cover
