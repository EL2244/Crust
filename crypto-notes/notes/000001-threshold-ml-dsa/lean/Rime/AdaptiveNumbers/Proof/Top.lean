import Rime.AdaptiveNumbers.Proof.Full
import Rime.Proof.Adaptive.Top
/-! # The guesses joined to the static bound with numbers -/
open Common.Hop
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.AdaptiveNumbers
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Model Rime.Model.Closed
open Model.Adaptive (Guess pairs guesses mem_pairs cutStreams)
variable {ρ : Row} {W : World ρ.n}

def advantages (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (B : Typed ρ W) (ε id : ℝ) : Advantages where
  identity := id
  kem r := ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher weak U i r j l B)
  prf r := ∑ κ, prfAdv W.prf (prfDistinguisher weak U i r κ B)
  mlwe r := mlweAdv ρ.dist.exact (mlweDistinguisher weak U i r B)
  last r := endTerm U i r B ε
def keySum (δ : ℝ) (d : W.identity.Sig) (B : Typed ρ W) (ε : ℝ) (N : ℕ) : ℝ :=
  ∑ i, Identity.hedged W.identity (Identity.forger (signer ρ W) i d B) +
    ∑ i, Identity.hedged W.identity (Identity.forger (signer ρ W) i d ((Whole.toRec (signer ρ W)).run B)) +
    2 * ρ.n * ((2 * N + 4) * δ + (1 + W.qRun / 2 ^ 22) * ε)
theorem covers {U : PieceSet (setting ρ W)} {i} (weak : Bool) {B : Typed ρ W} {Q : ℕ} {id : ℝ}
    (h : ∑ i, euf W.identity ((toSigner W.identity i).run ((Shell.toEuf (signer ρ W)).run B)) +
      ∑ i, euf W.identity ((toSigner W.identity i).run ((Shell.toEuf (signer ρ W)).run ((Whole.toRec (signer ρ W)).run B))) ≤ id) :
    Covers U i weak B (eps Q) (advantages weak U i B (eps Q) id) where
  identity := h
  kem _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => ((Tool.Hyb.cca_late _ _ _ _ _).symm.trans (cca_eq _ _)).le
  prf _ := sum_le_sum fun _ _ => (prf_eq _ _).le
  mlwe _ := (mlweAt_eq _ _).le
  last r := by
    rw [power_eq, selfTarget_eq]
    rcases min_choice (stmsisAdv (selfTargetSolver U i r B) ^ power)
      (nmaAdv (keyOnlyForger U i r B) ^ power + stockMlweAdv (keyOnlyForger U i r B) ^ power + eps Q) with e | e
    · exact .inl e.ge
    · refine .inr (le_trans (add_le_add ?_ le_rfl) e.ge)
      exact (Real.rpow_le_rpow (forge_nonneg _ _) (forge_le _) power_mem.1).trans
        (Real.rpow_add_le_add_rpow (nmaAdv_nonneg _) (abs_nonneg _) power_mem.1 power_mem.2)
theorem covers_hedged (hρ : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {i δ d} (fit : Bound.Fit U i) (c : W.qRun ≤ 2 ^ 64) (g : Rime.GivesUp W δ)
    (weak : Bool) {v f} (L : Lin v f) {N Q : ℕ} (lo : 2 ^ 86 ≤ Q) (hf : f 1 (calls (setting ρ W) (Share.work ρ) (2 * N)) ≤ Q) {B : Typed ρ W}
    (b : v.Bounds Call.isOra B) (n : Sends Call.isOra B (2 * N)) (h : Identity.Hedged B) :
    Covers U i weak B (eps Q) (advantages weak U i B (eps Q) (keySum δ d B (eps Q) N)) :=
  covers weak (Model.Identity.both_keys (T := signer ρ W) Model.Identity.keys.1 (fitMasked hρ fit) c g L lo hf b n h le_rfl)
theorem named_le (hρ : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {i w k} (p : Premises (W := W) U i w k) (c : Rime.Capped W)
    (weak : Bool) {q N Q : ℕ} (sz : (ρ.t + 2) * q + 34000000000 * (N + 1) + 2 ^ 86 ≤ Q) {A : Player (Shake.full (code w)) (Output ρ W)}
    (hq : ∀ vk, Law.Calls Sum.isLeft (A vk) q) (n : Sends Sum.isLeft A N) :
    chance checks (Shake.full (code w)) k False weak A ≤ namedTerms weak U i (Shake.typedOf A) (eps Q) := by
  refine (full_le hρ p.fit ⟨c.runs, c.offers, c.commits, c.sessions⟩ p.counts p.wired weak sz ((tools.meets _ _ _ _ _).1 A q hq) n
    (covers weak le_rfl)).trans_eq ?_
  generalize Shake.typedOf A = B
  unfold Closed.side namedTerms
  refine congrArg₂ _ (congrArg₂ _ rfl sum_add_distrib.symm) (sum_congr rfl fun r _ => ?_)
  rw [power_eq, one_div_mul_eq_div]; rfl
theorem side_eq (weak : Bool) (U : PieceSet (setting ρ W)) (i δ d) (B : Typed ρ W) (ε : ℝ) (N : ℕ) :
    Closed.side ρ W weak ε (advantages weak U i B ε (keySum δ d B ε N)) = guessTerms weak U i δ d B ε N := by
  unfold Closed.side guessTerms
  refine congrArg₂ _ (congrArg₂ _ rfl (congrArg₂ _ sum_add_distrib.symm rfl)) (sum_congr rfl fun r _ => ?_)
  rw [power_eq, one_div_mul_eq_div]; rfl
theorem typed_eq {w : Encoding.Wire (setting ρ W)} (A : Player (Shake.full (code w)) (Output ρ W)) :
    Shake.typedOf A = Model.Identity.fromBytes (Shake.narrowed (code w) A) := by unfold Shake.typedOf Model.Identity.fromBytes; rfl
theorem static_le (hρ : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {i w k δ d} (p : Premises (W := W) U i w k) (c : Rime.Capped W) (g : Rime.GivesUp W δ)
    (weak : Bool) {q N Q : ℕ} (sz : (ρ.t + 2) * q + 34000000000 * (N + 1) + 2 ^ 86 ≤ Q) {A : Player (Shake.full (code w)) (Output ρ W)}
    (hq : ∀ vk, Law.Calls Sum.isLeft (A vk) q) (n : Sends Sum.isLeft A N) :
    chance checks (Shake.full (code w)) k False weak A ≤ guessTerms weak U i δ d (Shake.typedOf A) (eps Q) N := by
  have b := (tools.meets _ _ _ _ _).1 A q hq
  obtain ⟨b₀, n₀⟩ := Shake.Fully.spots_pass (code w) b n
  obtain ⟨b₁, n₁⟩ := (Wide.passing tools).1 _ _ _ _ Sum.isLeft (Shake.Plain (ρ := ρ) (W := W)) (fun rho => .inl (.a rho)) (fun _ A => A) _ _ N
    (fun _ => rfl) b₀ n₀
  obtain ⟨b₂, n₂⟩ := Model.Identity.bytes_pass (C := code w) (whole := true) (Shake.narrowed (code w) A)
    (by unfold Shake.narrowed; exact b₁) (by unfold Shake.narrowed; exact n₁)
  have h := (((Model.Identity.faced ρ W).2 (code w)).1 true (Shake.narrowed (code w) A)).1
  rw [← typed_eq] at b₂ n₂ h
  have M := (sized (W := W) (entry ρ hρ).1).2 (2 * N)
  have tq : (ρ.t + 2) * q = ρ.t * q + 2 * q := add_mul ..
  have t1 : 1 * q ≤ ρ.t * q := Nat.mul_le_mul_right _ (row_sizes ρ hρ).1
  have lo : 2 ^ 86 ≤ Q := by omega
  have hf : (1 + 2) * q + calls (setting ρ W) (Share.work ρ) (2 * N) ≤ Q := by omega
  have K := covers_hedged (d := d) (N := N) (B := Shake.typedOf A) hρ p.fit c.runs g weak (lin_full q) lo hf b₂
    (by with_reducible exact n₂) (by with_reducible exact h)
  rw [← side_eq]
  exact full_le hρ p.fit ⟨c.runs, c.offers, c.commits, c.sessions⟩ p.counts p.wired weak sz b n K
theorem some_pair (hρ : ρ ∈ allowed) (fewest : Prop) (weak : Bool) : ∃ cs, cs ∈ pairs W ρ.t fewest weak := by
  obtain ⟨t1, tn, -⟩ := row_sizes ρ hρ
  cases weak with
  | false => exact ⟨(∅, W.h), mem_pairs.2 ⟨by simp [guesses]; omega, by simp, .inr rfl⟩⟩
  | true =>
    obtain ⟨C, s, e⟩ := exists_subset_card_eq (s := univ.erase W.h) (n := ρ.t - 1) (by simp; omega)
    exact ⟨(C, W.h), mem_pairs.2 ⟨by simp [guesses, e], fun m => by simpa using s m, .inr rfl⟩⟩
theorem summed (hρ : ρ ∈ allowed) {w k fewest weak} {U : ∀ cs : Guess ρ, PieceSet (setting ρ (recast W cs))} {i : Guess ρ → Fin ρ.n}
    (p : ∀ cs ∈ pairs W ρ.t fewest weak, Premises (W := recast W cs) (U cs) (i cs) (Model.Adaptive.Moves.wire cs w) k) {A : Adversary w} {qH qM}
    (calls : ∀ keys, Law.Calls Sum.isLeft (A keys) qH) (moves : Sends Sum.isLeft A qM) {f : Guess ρ → ℝ}
    (one : ∀ cs ∈ pairs W ρ.t fewest weak, ∀ q, (ρ.t + 2) * q + 34000000000 * (qM + 1) + 2 ^ 86 ≤ (ρ.t + 2) * qH + 2 ^ 35 * (qM + 1) + 2 ^ 86 →
      (∀ vk, Law.Calls Sum.isLeft ((cutStreams w).reduce checks cs A vk) q) → Sends Sum.isLeft ((cutStreams w).reduce checks cs A) qM →
      (cutStreams w).static checks k False weak cs A ≤ f cs) : forgeChance w k fewest weak A ≤ ∑ cs ∈ pairs W ρ.t fewest weak, f cs := by
  obtain ⟨cs₀, m₀⟩ := some_pair (W := W) hρ fewest weak
  have w₀ := (p cs₀ m₀).wired
  have hw : Wired w := ⟨⟨w₀.1.vk, w₀.1.ek, w₀.1.ct, w₀.1.vkLen, w₀.1.ekLen⟩, w₀.2.1, w₀.2.2⟩
  refine ((((Model.Adaptive.parties ρ W).2 w hw).2.2.2) checks ρ.t k fewest weak A fun _ => (row_sizes ρ hρ).2.1).trans
    (sum_le_sum fun cs m => ?_)
  obtain ⟨n, q, -⟩ := ((Model.Adaptive.costs ρ W).2 w hw).2.2.2 checks cs A qM moves
  have M := (sized (W := W) (entry ρ hρ).1).2 qM
  have t := (entry ρ hρ).1.t.2
  refine one cs m _ ?_ (q qH calls) n
  have o : (cutStreams w).own qM ≤ 30 * (92850 * (qM + 2)) := Nat.mul_le_mul_left 30 M
  have : (ρ.t + 2) * (cutStreams w).own qM ≤ 7 * (30 * (92850 * (qM + 2))) := Nat.mul_le_mul (by omega) o
  rw [mul_add]; omega
theorem numbers : Numbers := fun _ hρ W _ _ _ _ _ weak _ _ c g p _ _ _ calls moves =>
  summed hρ p calls moves fun cs m _ sz q n => static_le (W := recast W cs) hρ (p cs m) ⟨c.1, c.2, c.3, c.4⟩ g weak sz q n
theorem named : NumbersNamedRnd := fun _ hρ W _ _ _ weak _ _ c p _ _ _ calls moves =>
  summed hρ p calls moves fun cs m _ sz q n => named_le (W := recast W cs) hρ (p cs m) ⟨c.1, c.2, c.3, c.4⟩ weak sz q n

theorem counted : ∀ n ≤ 5, ∀ t ≤ n, 1 ≤ t → ∀ (h : Fin n) (fewest weak : Bool),
    #((guesses n t weak ×ˢ univ).filter fun cs => cs.2 ∉ cs.1 ∧ (fewest = true ∨ cs.2 = h)) = factor n t fewest weak ∧ factor n t fewest weak ≤ 80 := by
  decide +kernel
theorem card_pairs (hρ : ρ ∈ allowed) (fewest : Prop) (weak : Bool) : #(pairs W ρ.t fewest weak) = factor ρ.n ρ.t (decide fewest) weak := by
  rw [← (counted ρ.n (entry ρ hρ).1.n ρ.t (row_sizes ρ hρ).2.1 (row_sizes ρ hρ).1 W.h _ weak).1]
  exact congrArg _ (Finset.ext fun _ => by simp [pairs])
theorem factors : Factors :=
  ⟨fun ρ hρ W f weak => ⟨by simpa using card_pairs (W := W) hρ (f = true) weak,
    (counted ρ.n (entry ρ hρ).1.n ρ.t (row_sizes ρ hρ).2.1 (row_sizes ρ hρ).1 W.h f weak).2⟩, by decide⟩

theorem terms_le (pass : ρ.dist = .uniform ∨ ρ.t < ρ.n) {weak} {U : PieceSet (setting ρ W)} {i d} {B : Typed ρ W} {x y a ε δ : ℝ} {qM}
    (H : Hard weak U i d B x y a) (a0 : 0 ≤ a) : guessTerms weak U i δ d B ε qM ≤ written ρ weak W.qG W.qRun qM ε δ x y a := by
  have p : Core.passRate (setting ρ W) = 1 := figures.2 ρ W pass
  have c₁ : Fintype.card (HonestParty (setting ρ W)) ≤ ρ.n := (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  have c₂ : Fintype.card (HiddenKey (setting ρ W)) ≤ ρ.n + (ρ.n ^ 2 + 1) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
    refine add_le_add c₁ (add_le_add ((Fintype.card_subtype_le _).trans ?_) le_rfl)
    rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul c₁ c₁
  have e₁ : ∑ l, (identityAdv W.identity (identityForger false l d B) + identityAdv W.identity (identityForger true l d B)) ≤ ρ.n * (a + a) := by
    refine (sum_le_card_nsmul _ _ _ fun l _ => add_le_add (H.identity _ l) (H.identity _ l)).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast c₁) (by positivity)
  have l0 : 0 ≤ Rime.endFactor ρ weak := by unfold Rime.endFactor; split_ifs <;> norm_num
  have e₂ (r) : runTerms weak U i r B ε ≤ (1001 / 1000 * W.qRun + 11) * ε + (ρ.n ^ 2 * (W.qRun + 1) + ρ.n + 1) * a + 151 / 100 * x ^ power +
      Rime.endFactor ρ weak * y ^ power := by
    have k : ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher weak U i r j l B) ≤ ρ.n ^ 2 * (W.qRun * a) :=
      (sum_le_card_nsmul _ _ _ fun j _ => sum_le_card_nsmul _ _ _ fun l _ => H.kem r j l).trans (le_of_eq (by simp))
    have f : ∑ κ, prfAdv W.prf (prfDistinguisher weak U i r κ B) ≤ (ρ.n + (ρ.n ^ 2 + 1)) * a := by
      refine (sum_le_card_nsmul _ _ _ fun κ _ => H.prf r κ).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast c₂) a0
    have m := rpow_le_rpow (abs_nonneg _) (H.mlwe r) power_mem.1
    have s : endTerm U i r B ε ≤ y ^ power := (min_le_left _ _).trans (rpow_le_rpow ENNReal.toReal_nonneg (H.target r) power_mem.1)
    have s' := mul_le_mul_of_nonneg_left s l0
    unfold runTerms; rw [p, div_one]
    change mlweAdv _ _ ^ power ≤ _ at m
    linarith only [k, f, m, s']
  have e₃ := (sum_le_card_nsmul (range W.qG) _ _ fun r _ => e₂ r).trans_eq (nsmul_eq_mul ..)
  rw [card_range] at e₃
  unfold guessTerms written
  linarith only [e₁, e₃]
theorem writtenOut : Written := by
  intro ρ hρ W w k δ d fewest weak U i c g p A qH qM calls moves pass x y a H
  refine (numbers ρ hρ W w k δ d fewest weak U i c g p A qH qM calls moves).trans ?_
  rw [← card_pairs (W := W) hρ]
  exact Model.Adaptive.sum_le_card_mul _ _ _ fun cs m => terms_le (W := recast W cs) pass (H cs m)
    (le_trans (abs_nonneg _) ((H cs m).prf 0 (.inr (.inr ()))))
theorem unit_le (t : ρ.t ≤ 5) : 0 ≤ unit ρ (2 ^ 128) (2 ^ 93) ∧ unit ρ (2 ^ 128) (2 ^ 93) ≤ 80001 / 10000 / 2 ^ 128 := by
  have : (ρ.t : ℝ) ≤ 5 := by exact_mod_cast t
  refine ⟨by unfold unit; positivity, ?_⟩
  unfold unit; push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith
theorem written_le (n : ρ.n ≤ 5) (weak) (g r qM : ℕ) {ε ε' δ x x' y y' a : ℝ} (ε0 : 0 ≤ ε) (e : ε ≤ ε') (δ0 : 0 ≤ δ) (a0 : 0 ≤ a) (x0 : 0 ≤ x)
    (hx : x ^ power ≤ x') (y0 : 0 ≤ y) (hy : y ^ power ≤ y') : 0 ≤ written ρ weak g r qM ε δ x y a ∧ written ρ weak g r qM ε δ x y a ≤
      (85 + r / 2 ^ 15) * ε' + 2 * 5 * (a + (2 * qM + 4) * δ + (1 + r / 2 ^ 22) * ε') +
      g * ((1001 / 1000 * r + 11) * ε' + (5 ^ 2 * (r + 1) + 5 + 1) * a + 151 / 100 * x' + 53 / 10 * y') := by
  have n' : (ρ.n : ℝ) ≤ 5 := by exact_mod_cast n
  have l0 : 0 ≤ Rime.endFactor ρ weak := by unfold Rime.endFactor; split_ifs <;> norm_num
  have l1 : Rime.endFactor ρ weak ≤ 53 / 10 := by unfold Rime.endFactor; split_ifs <;> norm_num
  have p0 := rpow_nonneg x0 power
  have p1 := rpow_nonneg y0 power
  have ε1 := ε0.trans e
  unfold written
  exact ⟨by positivity, by gcongr⟩
theorem values : Values := by
  intro ρ hρ fewest weak x y c x0 y0 c0
  obtain ⟨z, -⟩ := entry ρ hρ
  obtain ⟨e0, e1⟩ := unit_le z.t.2
  have f : (factor ρ.n ρ.t fewest weak : ℝ) ≤ 80 := by
    exact_mod_cast (counted ρ.n z.n ρ.t (row_sizes ρ hρ).2.1 (row_sizes ρ hρ).1 ⟨0, by have := row_sizes ρ hρ; omega⟩ fewest weak).2
  have p0 := rpow_nonneg x0 power
  have p1 := rpow_nonneg y0 power
  obtain ⟨a0, a⟩ := written_le z.n weak 1 5 (2 ^ 93) (δ := 1 / 2 ^ 240) e0 e1 (by positivity) c0 x0 le_rfl y0 le_rfl
  obtain ⟨b0, b⟩ := written_le z.n weak (2 ^ 24) (2 ^ 24) (2 ^ 93) (δ := 1 / 2 ^ 240) e0 e1 (by positivity) c0 x0 le_rfl y0 le_rfl
  exact ⟨(mul_le_mul f a a0 (by norm_num)).trans (by push_cast; linarith), (mul_le_mul f b b0 (by norm_num)).trans (by push_cast; linarith)⟩
theorem power_le (n : ℕ) (h : n ≤ 100) : (1 / 2 ^ n : ℝ) ^ power ≤ 104 / 100 / 2 ^ n := by
  have p : (9996 / 10000 : ℝ) ≤ power := power_eq ▸ expo_mem.2.2
  have n' : (n : ℝ) ≤ 100 := by exact_mod_cast h
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have b : ((1 : ℝ) + 1) ^ (4 / 100 : ℝ) ≤ 1 + 4 / 100 * 1 := rpow_one_add_le_one_add_mul_self (by norm_num) (by norm_num) (by norm_num)
  have e : (1 / 2 ^ n : ℝ) ^ power = 2 ^ (n * (1 - power)) / 2 ^ n := by
    rw [one_div, ← rpow_natCast, ← rpow_neg (by norm_num), ← rpow_mul (by norm_num), ← rpow_sub (by norm_num)]
    congr 1; ring
  rw [e]
  have c : (2 : ℝ) ^ (n * (1 - power)) ≤ 2 ^ (4 / 100 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  rw [one_add_one_eq_two] at b
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
theorem reads (n m b c : ℕ) (h : n ≤ 98) (k : m ≤ 128)
    (one : (1 / 2 ^ 111 + 640 * (104 / 100 / 2 ^ n) + 2 ^ 14 * (1 / 2 ^ m) : ℝ) ≤ 1 / 2 ^ b)
    (many : (1 / 2 ^ 70 + 640 * 2 ^ 24 * (104 / 100 / 2 ^ n) + 2 ^ 59 * (1 / 2 ^ m) : ℝ) ≤ 1 / 2 ^ c) : Reads (1 / 2 ^ n) (1 / 2 ^ m) b c := by
  refine ⟨⟨?_, ?_⟩, fun ρ hρ fewest weak => ?_⟩
  · have ball : (2 : ℝ) ^ 225 ≤ #Common.Ball := by exact_mod_cast Common.le_card_Ball
    calc (2 : ℝ) ^ 127 / #Common.Ball ≤ 2 ^ 127 / 2 ^ 225 := by gcongr
      _ = 1 / 2 ^ 98 := by norm_num
      _ ≤ 1 / 2 ^ n := by gcongr; norm_num
  · calc (2 : ℝ) ^ 128 / 2 ^ 256 = 1 / 2 ^ 128 := by norm_num
      _ ≤ 1 / 2 ^ m := by gcongr; norm_num
  · obtain ⟨u, v⟩ := values ρ hρ fewest weak (1 / 2 ^ n) (1 / 2 ^ n) (1 / 2 ^ m) (by positivity) (by positivity) (by positivity)
    have p := power_le n (by omega)
    exact ⟨by linarith, by linarith⟩
theorem readings : Readings := by
  refine ⟨reads 97 116 87 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num), fun s => ?_, ?_⟩
  · have ball : #Common.Ball < 2 ^ 226 := by rw [Common.card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
    have b : (#Common.Ball : ℝ) < 2 ^ 226 := by exact_mod_cast ball
    have b0 : (0 : ℝ) < #Common.Ball := by exact_mod_cast Common.Ball_nonempty.card_pos
    have := (div_le_iff₀ b0).1 s.1
    linarith
  · rw [show (2 ^ 134 / 2 ^ 181 : ℝ) = 1 / 2 ^ 47 by norm_num, show (2 ^ 134 / 2 ^ 250 : ℝ) = 1 / 2 ^ 116 by norm_num]
    exact reads 47 116 37 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem fits : Fits := by
  intro ρ hρ W U₀ i₀ w k p fewest weak
  obtain ⟨U, i, f⟩ := Model.Adaptive.fitting ρ hρ W p.sound p.runs fewest weak
  exact ⟨U, i, fun cs m => ⟨(f cs m).honest, (f cs m).sub, (f cs m).lead, p.sound, p.encodes, p.form, p.counts, p.runs⟩⟩
theorem claim : Claim := ⟨numbers, factors, writtenOut, ⟨values, readings⟩, fits, named⟩
end Rime.AdaptiveNumbers
