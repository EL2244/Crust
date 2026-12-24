import Refine.Flat.Proof.Table.Rows
/-! # What the test on a block shows -/
namespace Refine.Flat.Table
open Refine.Flat.Tables Aggregate.Circuit.Rounds.Circ Aggregate.Iop.Inner
open scoped Classical

/-! ## Bits -/

theorem field_iff (a b s n : ℕ) : a / 2 ^ s % 2 ^ n = b / 2 ^ s % 2 ^ n ↔
    ∀ c, s ≤ c → c < s + n → a.testBit c = b.testBit c := by
  refine ⟨fun h c h1 h2 => ?_, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  · have := congrArg (·.testBit (c - s)) h
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show c - s < n by omega, decide_true, Bool.true_and,
      show c - s + s = c by omega] using this
  · simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < n
    · rw [h _ (by omega) (by omega)]
    · simp [hi]
theorem agree_iff {w : ℕ → ℕ} {fm k₀ x key : ℕ} : ∀ j, agree w fm k₀ x key j = true ↔ ∀ l < j,
    fm.testBit (coord w (k₀ + l)) = false → key.testBit (coord w (k₀ + l)) = x.testBit (coord w (k₀ + l))
  | 0 => by simp [agree]
  | j + 1 => by
    rw [agree, Bool.and_eq_true, agree_iff j, Nat.forall_lt_succ_right, and_comm]
    cases fm.testBit (coord w (k₀ + j)) <;> simp
theorem place_congr {w : ℕ → ℕ} {x y : ℕ} : ∀ k, (∀ l < k, x.testBit (coord w l) = y.testBit (coord w l)) →
    place w x k = place w y k
  | 0, _ => rfl
  | k + 1, h => by rw [place, place, place_congr k fun l hl => h l (by omega), h k (by omega)]

def uncell (y : ℕ) : ℕ := ((List.range 6).map fun i => (y / 2 ^ (2 * i) % 2 + 64 * (y / 2 ^ (2 * i + 1) % 2)) * 2 ^ i).sum
theorem uncell_cell : ∀ b < 64, ∀ b' < 64, uncell (cell b b') = b + 64 * b' := by decide +kernel
theorem cell_inj {a a' b b' : ℕ} (h1 : a < 64) (h2 : a' < 64) (h3 : b < 64) (h4 : b' < 64) (h : cell a a' = cell b b') :
    a = b ∧ a' = b' := by
  have := congrArg uncell h
  rw [uncell_cell a h1 a' h2, uncell_cell b h3 b' h4] at this
  omega
theorem place_cell : ∀ b < 64, ∀ b' < 64, place (headOf termsHead) (b' + 2 ^ 33 * b) 12 = cell b b' := by decide +kernel
theorem place_low : ∀ b < 64, place (headOf constantsHead) b 6 = b := by decide +kernel
theorem terms_coords : (∀ l < 12, coord (headOf termsHead) l < 6 ∨ 33 ≤ coord (headOf termsHead) l ∧ coord (headOf termsHead) l < 39) ∧
    (∀ l < 27, let c := coord (headOf termsHead) (12 + l); Nat.testBit 1015872 c = false → 7 ≤ c ∧ c < 15 ∨ 20 ≤ c ∧ c < 33) ∧
    ∀ c < 33, 7 ≤ c ∧ c < 15 ∨ 20 ≤ c → Nat.testBit 1015872 c = false ∧ ∃ l < 27, coord (headOf termsHead) (12 + l) = c := by
  decide +kernel
theorem constants_coords : (∀ l < 6, coord (headOf constantsHead) l < 6) ∧
    (∀ l < 14, let c := coord (headOf constantsHead) (6 + l); Nat.testBit 1015872 c = false → 7 ≤ c ∧ c < 15) ∧
    ∀ c < 15, 7 ≤ c → Nat.testBit 1015872 c = false ∧ ∃ l < 14, coord (headOf constantsHead) (6 + l) = c := by
  decide +kernel
theorem fixed_bits : ∀ c, Nat.testBit 1015872 c = true → c = 6 ∨ 15 ≤ c ∧ c < 20 := fun c h => by
  have : c < 20 := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1015872 < 2 ^ 20) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact nomatch h
  exact (by decide +kernel : ∀ c < 20, Nat.testBit 1015872 c = true → c = 6 ∨ 15 ≤ c ∧ c < 20) c this h

theorem agree_terms (x key : ℕ) : agree (headOf termsHead) 1015872 12 x key 27 = true ↔
    key / 2 ^ 7 % 2 ^ 8 = x / 2 ^ 7 % 2 ^ 8 ∧ key / 2 ^ 20 % 2 ^ 13 = x / 2 ^ 20 % 2 ^ 13 := by
  rw [agree_iff, field_iff, field_iff]
  refine ⟨fun h => ⟨fun c h1 h2 => ?_, fun c h1 h2 => ?_⟩, fun h l hl hf => ?_⟩
  · obtain ⟨f, l, hl, rfl⟩ := terms_coords.2.2 c (by omega) (.inl ⟨h1, h2⟩)
    exact h l hl f
  · obtain ⟨f, l, hl, rfl⟩ := terms_coords.2.2 c (by omega) (.inr h1)
    exact h l hl f
  · exact (terms_coords.2.1 l hl hf).elim (fun a => h.1 _ a.1 a.2) fun a => h.2 _ a.1 a.2
theorem agree_constants (x key : ℕ) : agree (headOf constantsHead) 1015872 6 x key 14 = true ↔
    key / 2 ^ 7 % 2 ^ 8 = x / 2 ^ 7 % 2 ^ 8 := by
  rw [agree_iff, field_iff]
  refine ⟨fun h c h1 h2 => ?_, fun h l hl hf => h _ (constants_coords.2.1 l hl hf).1 (constants_coords.2.1 l hl hf).2⟩
  obtain ⟨f, l, hl, rfl⟩ := constants_coords.2.2 c (by omega) h1
  exact h l hl f

/-! ## The table of a term -/

theorem gather_bit {m y i₀ : ℕ} {g : ℕ → ℕ} : ∀ n, (∀ i < n, g i = y → i = i₀) →
    (gather m g n).testBit y = decide (i₀ < n ∧ m.testBit i₀ = true ∧ g i₀ = y)
  | 0, _ => by simp [gather]
  | n + 1, h => by
    have ih := gather_bit (m := m) n fun i hi => h i (by omega)
    change (cond (clear m n) (gather m g n) ((1 <<< g n) ^^^ gather m g n)).testBit y = _
    rw [clear_eq]
    cases hb : m.testBit n
    · rw [Bool.not_false, cond_true, ih, decide_eq_decide]
      refine ⟨fun a => ⟨by omega, a.2⟩, fun a => ⟨?_, a.2⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 a.1 with b | rfl
      · exact b
      · rw [hb] at a; exact nomatch a.2.1
    · rw [Bool.not_true, cond_false, Nat.testBit_xor, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases e : g n = y
      · obtain rfl := h n (by omega) e
        simp [e, hb]
      · have : i₀ < n + 1 ∧ m.testBit i₀ = true ∧ g i₀ = y ↔ i₀ < n ∧ m.testBit i₀ = true ∧ g i₀ = y :=
          ⟨fun a => ⟨(Nat.lt_succ_iff_lt_or_eq.1 a.1).resolve_right fun b => e (b ▸ a.2.2), a.2⟩, fun a => ⟨by omega, a.2⟩⟩
        simp only [e, decide_false, Bool.false_xor, this]

/-- The entry of a term, its word, and the sizes that the test asks of it. -/
noncomputable def entry (idx : ℕ) : Term → ℕ × ℕ
  | .rot w m r => (keyOf idx w, rotTable m.toNat r)
  | .spread w s m => (keyOf idx w, spreadTable s m.toNat)
def wordOf : Term → ℕ
  | .rot w _ _ => w
  | .spread w _ _ => w
def Small : Term → Prop
  | .rot w _ _ => w ≤ 8191
  | .spread w s _ => w ≤ 8191 ∧ s ≤ 63

theorem entry_key (idx : ℕ) (t : Term) : (entry idx t).1 = 128 * idx + 1048576 * wordOf t := by cases t <;> rfl
theorem Small.word {t : Term} (h : Small t) : wordOf t ≤ 8191 := by cases t; exacts [h, h.1]
theorem entry_bit (idx : ℕ) {t : Term} (h : Small t) {w b b' : ℕ} (hb : b < 64) (hb' : b' < 64) :
    (decide (wordOf t = w) && (entry idx t).2.testBit (cell b b')) = decide (puts t w b b') := by
  cases t with
  | rot v m r =>
    have lt (i) : (i + r) % 64 < 64 := Nat.mod_lt _ (by norm_num)
    have e : (entry idx (.rot v m r)).2 = gather m.toNat (fun i => cell i ((i + r) % 64)) 64 := by
      rw [entry, rotTable]; rfl
    rw [e, gather_bit (i₀ := b) 64 fun i hi e => (cell_inj hi (lt i) hb hb' e).1, ← Bool.decide_and,
      decide_eq_decide]
    exact ⟨fun a => ⟨a.1.symm, a.2.2.1, (cell_inj hb (lt b) hb hb' a.2.2.2).2.symm⟩,
      fun a => ⟨a.1.symm, hb, a.2.1, by rw [a.2.2]⟩⟩
  | spread v s m =>
    have hs : s < 64 := by have := h.2; omega
    have e : (entry idx (.spread v s m)).2 = gather m.toNat (fun i => cell s i) 64 := by rw [entry, spreadTable]
    rw [e, gather_bit (i₀ := b') 64 fun i hi e => (cell_inj hs hi hb hb' e).2, ← Bool.decide_and,
      decide_eq_decide]
    exact ⟨fun a => ⟨a.1.symm, (cell_inj hs hb' hb hb' a.2.2.2).1.symm, a.2.2.1⟩,
      fun a => ⟨a.1.symm, hb', a.2.2, by rw [a.2.1]⟩⟩

/-! ## The entries of a block -/

theorem termEntries_spec (idx : ℕ) (k : Entries → Bool) : ∀ (ts : List Term) (a : Entries), termEntries idx k ts a = true →
    ∃ a', k a' = true ∧ (∀ t ∈ ts, Small t) ∧ ∀ f, par f a' = (par (fun t => f (entry idx t)) ts ^^ par f a)
  | [], a, h => ⟨a, h, by simp, fun f => by simp [par]⟩
  | t :: ts, a, h => by
    have step : Small t ∧ termEntries idx k ts (entry idx t :: a) = true := by
      cases t with
      | rot w m r =>
        change lit w (fun w => lit m.toNat fun m => lit r fun r => cond (Nat.ble w 8191)
          (lit (keyOf idx w) fun key => termEntries idx k ts ((key, rotTable m r) :: a)) false) = true at h
        simp only [lit_at, both, Nat.ble_eq] at h
        exact h
      | spread w s m =>
        change lit w (fun w => lit m.toNat fun m => lit s fun s => cond (Nat.ble w 8191) (cond (Nat.ble s 63)
          (lit (keyOf idx w) fun key => termEntries idx k ts ((key, spreadTable s m) :: a)) false) false) = true at h
        simp only [lit_at, both, Nat.ble_eq] at h
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    obtain ⟨a', h1, h2, h3⟩ := termEntries_spec idx k ts _ step.2
    refine ⟨a', h1, List.forall_mem_cons.2 ⟨step.1, h2⟩, fun f => ?_⟩
    rw [h3 f]
    simp [par, Bool.xor_comm, Bool.xor_left_comm]

def parTo (g : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => g n ^^ parTo g n
theorem parTo_none {g : ℕ → Bool} : ∀ n, (∀ i < n, g i = false) → parTo g n = false
  | 0, _ => rfl
  | n + 1, h => by rw [parTo, h n (by omega), parTo_none n fun i hi => h i (by omega)]; rfl
theorem parTo_one {g : ℕ → Bool} {j : ℕ} : ∀ n, j < n → (∀ i < n, i ≠ j → g i = false) → parTo g n = g j
  | n + 1, hj, h => by
    rw [parTo]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | rfl
    · rw [h n (by omega) (by omega), parTo_one n a fun i hi => h i (by omega), Bool.false_xor]
    · rw [parTo_none j fun i hi => h i (by omega) (by omega), Bool.xor_false]
theorem par_false {α : Type} {f : α → Bool} : ∀ {l : List α}, (∀ e ∈ l, f e = false) → par f l = false
  | [], _ => rfl
  | e :: l, h => by rw [par, h e (by simp), par_false fun e he => h e (by simp [he])]; rfl

theorem allEntries_spec (e : ℕ → WordExpr) (a : ℕ) (k : Entries → Entries → Bool) : ∀ n x y, allEntries e a k n x y = true →
    ∃ x' y', k x' y' = true ∧ (∀ j < n, ∀ t ∈ (e (a + j)).terms, Small t) ∧ ∀ f,
      par f x' = (parTo (fun j => par (fun t => f (entry (a + j) t)) (e (a + j)).terms) n ^^ par f x) ∧
      par f y' = (parTo (fun j => f (128 * (a + j), (e (a + j)).konst.toNat)) n ^^ par f y)
  | 0, x, y, h => ⟨x, y, h, by simp, fun f => by simp [parTo]⟩
  | n + 1, x, y, h => by
    change lit (a + n) (fun idx => lit (e idx).konst.toNat fun c => lit (128 * idx) fun key =>
      termEntries idx (fun x' => allEntries e a k n x' ((key, c) :: y)) (e idx).terms x) = true at h
    simp only [lit_at] at h
    obtain ⟨x₁, h1, h2, h3⟩ := termEntries_spec _ _ _ _ h
    obtain ⟨x', y', g1, g2, g3⟩ := allEntries_spec e a k n _ _ h1
    refine ⟨x', y', g1, Nat.forall_lt_succ_right.2 ⟨g2, h2⟩, fun f => ?_⟩
    rw [(g3 f).1, (g3 f).2, h3 f]
    simp [par, parTo, Bool.xor_comm, Bool.xor_left_comm]

theorem terms_serves {t : Tree} (h : ∀ i, t.get i = termsParts.getD (i % 2 ^ 7) 0) :
    Serves (integer terms) 39 (kidsOf 39 t) := by
  have f := terms_fit
  have k : integer terms 0 = 39 := (terms_head 0 (by norm_num)).trans (by decide +kernel)
  rw [← start_head (K := 39) terms_head 39 le_rfl] at f
  rw [terms] at f k ⊢
  exact serves h (by norm_num) k (by norm_num) f
theorem constants_serves {t : Tree} (h : ∀ i, t.get i = constantsParts.getD (i % 2 ^ 2) 0) :
    Serves (integer constants) 20 (kidsOf 20 t) := by
  have f := constants_fit
  have k : integer constants 0 = 20 := constants_head 0 (by norm_num)
  rw [← start_head (K := 20) constants_head 20 le_rfl] at f
  unfold constants at f k ⊢
  exact serves h (by norm_num) k (by norm_num) f

theorem blockOk_sound {e : ℕ → WordExpr} {cr R : ℕ} (h : blockOk e cr R = true) (hcr : cr < 2) (hR : R < 32)
    {j b' : ℕ} (hj : j < 256) (hb' : b' < 64) : let ρ := b' + 64 * cr + 128 * (256 * R + j)
    (∀ w < 8192, ∀ b < 64, nodeBit (integer terms) (ρ + 2 ^ 20 * (w + 2 ^ 13 * b)) 39 15808 =
      par (fun t => decide (puts t w b b')) (e (256 * R + j)).terms) ∧
    nodeBit (integer constants) ρ 20 449 = (e (256 * R + j)).konst.getLsbD b' := by
  intro ρ
  obtain ⟨t, t1, t2⟩ := grow_spec 7 termsParts
  obtain ⟨u, u1, u2⟩ := grow_spec 2 constantsParts
  have st := terms_serves t2
  have su := constants_serves u2
  simp only [blockOk, t1, u1, forced_at, lit_at] at h
  rw [← lower_head (K := 39) terms_head 12 (by norm_num), ← upper_head (K := 39) terms_head 12 27 le_rfl,
    ← lower_head (K := 20) constants_head 6 (by norm_num), ← upper_head (K := 20) constants_head 6 14 le_rfl] at h
  obtain ⟨x, y, h1, h2, h3⟩ := allEntries_spec _ _ _ _ _ _ h
  rw [both] at h1
  have fixed (z : ℕ) (hz : z % 2 ^ 20 = ρ) (c) (hc : Nat.testBit 1015872 c = true) :
      z.testBit c = Nat.testBit (64 * cr + 32768 * R) c :=
    (fixed_bits c hc).elim (fun a => (field_iff _ _ 6 1).1 (by omega) c (by omega) (by omega))
      fun a => (field_iff _ _ 15 5).1 (by omega) c a.1 a.2
  refine ⟨fun w hw b hb => ?_, ?_⟩
  · set z := ρ + 2 ^ 20 * (w + 2 ^ 13 * b) with hz
    have pl : place (integer terms) z 12 = cell b b' := by
      rw [place_head (K := 39) terms_head z 12 (by norm_num), ← place_cell b hb b' hb']
      exact place_congr 12 fun l hl => (terms_coords.1 l hl).elim
        (fun a => (field_iff _ _ 0 6).1 (by omega) _ (by omega) (by omega)) fun a => (field_iff _ _ 33 6).1 (by omega) _ a.1 a.2
    rw [upper_sound st (fixed z (by omega)) 27 le_rfl _ _ h1.1, (h3 _).1, pl]
    simp only [par, Bool.xor_false, agree_head (K := 39) terms_head _ 12 _ _ 27 le_rfl]
    change parTo (fun i => par (fun t => _ && (entry (256 * R + i) t).2.testBit _) (e (256 * R + i)).terms) 256 = _
    rw [parTo_one 256 hj fun i hi ne => par_false fun t ht => ?_]
    · refine par_congr fun t ht => ?_
      have s := h2 j hj t ht
      have := s.word
      rw [← entry_bit (256 * R + j) s hb hb']
      congr 1
      rw [Bool.eq_iff_iff, agree_terms, entry_key, decide_eq_true_eq]
      change (128 * (256 * R + j) + _) / _ % _ = _ ∧ (128 * (256 * R + j) + _) / _ % _ = _ ↔ _
      omega
    · rw [Bool.and_eq_false_imp, agree_terms, entry_key]
      change (128 * (256 * R + i) + _) / _ % _ = _ ∧ _ → _
      omega
  · have pl : place (integer constants) ρ 6 = b' := by
      rw [place_head (K := 20) constants_head ρ 6 (by norm_num), ← place_low b' hb']
      exact place_congr 6 fun l hl => (field_iff _ _ 0 6).1 (by omega) _ (by omega) (constants_coords.1 l hl)
    rw [upper_sound su (fixed ρ (by omega)) 14 le_rfl _ _ h1.2, (h3 _).2, pl]
    simp only [par, Bool.xor_false, agree_head (K := 20) constants_head _ 6 _ _ 14 le_rfl]
    change parTo (fun i => agree _ _ _ _ (128 * (256 * R + i)) _ && (e (256 * R + i)).konst.toNat.testBit _) 256 = _
    rw [parTo_one 256 hj fun i hi ne => ?_, (agree_constants _ _).2 (by omega), Bool.true_and]
    · rfl
    · rw [Bool.and_eq_false_imp, agree_constants]
      omega

end Refine.Flat.Table
