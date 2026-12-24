import RobustTables.Witness.RateNumbers
import RobustTables.Proof.Luck.Flat

/-! # The counts on the rate are not empty

The claims on the rate bound tested positions by passes, and also hold for a coordinator that tests nothing. Under the written rule about half of all steps are lists, and each list with no
event tests a position or has no pick. So the mean number of passes grows with the number of steps, whatever the cheaters do. A pass is a verdict on true values and no signature. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

namespace Rows
/-- The list ended in a dispute that names nobody. -/
def stalls (_ : ℕ) : Ending p → ℕ | .stalled => 1 | _ => 0
theorem count_afterList (B : Books p) (l r c) : (B.afterList l r).count c = c l.positions.length r + B.count c := by cases r <;> rfl
theorem count_afterBatch (B : Books p) (b r c) : (B.afterBatch X b r).count c = B.count c := by cases r <;> rfl
/-- What `t` steps of the rule leave in the books. -/
structure Busy (X : Firm p) (Q k t : ℕ) (B : Books p) : Prop where
  tries : B.tries ≤ 36 * t
  few : B.lists.length ≤ t
  ends : B.lists.length ≤ B.count Ending.tested + B.count Ending.blank + B.count stalls + B.events
  skipped : B.count Ending.skipped ≤ 3 * k * B.count Ending.blank
  many : 36 * t ≤ Q → p.T ≤ #B.active → t ≤ B.events + 2 * B.lists.length + if Enough X B k then 1 else 0
theorem session_busy {ε : ℝ} (h : Laid X) (ok : X.Ok ε) {k : ℕ} (k1 : 1 ≤ k) (k5 : k ≤ 5) (msg : Books p → Bytes) (key : Public) (Q n : ℕ) :
    Holds free (Busy X Q k n) (session (X := X) key Q (rule X k msg) n {}) := by
  rw [← Nat.zero_add n]
  refine (Nat.zero_add n).symm ▸ session_keeps h (I := Busy X Q k) (fun t B a i => ?_) (fun t B b size r e a i hr => ?_) (fun t B l plan r e a i => ?_) key n (t := 0)
    ⟨le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  · have := i.tries
    exact ⟨by omega, i.few.trans (Nat.le_succ _), i.ends, i.skipped, fun c hT => (a (rule_admitted h k1 k5 msg B hT fun _ => by omega)).elim⟩
  · obtain ⟨-, rfl, all, -⟩ := rule_batches h msg B b size e
    have short : ¬ Enough X B k := fun c => by rw [rule, if_pos c] at e; cases e
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := i
    rw [if_neg short] at a₅
    have len : (X.attempts b).length = 36 := by simp [h.attempts]
    rcases r with y | x
    · refine ⟨show B.tries + _ ≤ _ by omega, a₂.trans (Nat.le_succ _), a₃.trans (Nat.le_succ _), a₄, fun c hT => ?_⟩
      have := a₅ (by omega) (hT.trans (card_le_card (suffer_active B y)))
      show _ ≤ B.events + 1 + 2 * B.lists.length + _
      omega
    · refine ⟨show B.tries + _ ≤ _ by omega, a₂.trans (Nat.le_succ _), a₃, a₄, fun c hT => ?_⟩
      obtain ⟨K, sub, one, y⟩ := hr x rfl
      obtain ⟨g₁, g₂, g₃⟩ := length_gives h sub one y
      have next := rule_lists (k := k) h ok k5 msg (all hT).ge g₁ g₂ (by omega)
      have := a₅ (by omega) hT
      rw [if_pos (by_contra fun c => by dsimp only at next; rw [rule, if_neg c] at next; cases next)]
      show _ ≤ B.events + 2 * B.lists.length + 1
      omega
  · have len := (rule_sized h k msg).2 B l plan e
    have pos := List.length_pos_iff.2 a.2.2.2.2.1
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := i
    have act : (B.afterList l r).active ⊆ B.active := by
      cases r
      case event e _ => exact suffer_active { B with attempts := _, kits := _, coins := _, lists := _ } e
      all_goals exact Subset.rfl
    have ⟨b₁, b₂, b₃⟩ : (B.afterList l r).tries = B.tries ∧ (B.afterList l r).lists.length = B.lists.length + 1 ∧
        (B.afterList l r).events = B.events + match r with | .event .. => 1 | _ => 0 := by cases r <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, ?_, ?_, fun c hT => ?_⟩
    · simp only [count_afterList, b₂, b₃]
      cases r <;> simp only [Ending.tested, Ending.blank, stalls] <;> omega
    · simp only [count_afterList, mul_add]
      cases r <;> simp only [Ending.skipped, Ending.blank] <;> omega
    · have := a₅ (by omega) (hT.trans (card_le_card act))
      split_ifs at this <;> omega
/-- Under a key that passes its test the session runs. -/
theorem ends_holds {P : Books p → Prop} {Q n : ℕ} {next : Books p → Turn p} (h : ∀ k, Holds free P (session (X := X) k Q next n {})) (C C' : Finset p.Party)
    (Z : X.Cheats) (H : Bytes → Out) (ν : Shares → PMF Pair) {key : Key} (hk : KeyTest key.2) : ∀ r ∈ (ends C Z C' Q H ν key next n).support, P r.1.1 := by
  unfold ends closed
  refine Holds.fixed _ (Holds.aside _ (Holds.aside _ (Holds.aside _ (Holds.bind (P := fun r : (Books p × X.Net Z.σ) × X.State => P r.1.1) ?_
    fun ⟨_, _⟩ hr => Holds.seq _ fun _ => Holds.pure hr))))
  rw [Firm.played, together, coordinator, serve_seq, order, serve_call, network, aloud, signers, play, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, serve_seq, serve_call]
  refine (key_shown C' Q hk _).bind fun r hr => Holds.served (P := fun r : Books p × X.Net Z.σ => P r.1) _ ?_ _
  simp only [LawfulMonad.bind_assoc, pure_bind, hr]
  exact Holds.seq _ fun _ => Holds.seq _ fun _ => Holds.served _ (h _) _
section
variable {Y α β : Type} {V : Y → Type} (ν : (z : Y) → PMF (V z)) (a : Prog Y V α)
theorem lazy_ro (T : Tab V) : lazy ν a T = (lawWith (ro ν) a T).map Prod.fst := lazy_eq_lawWith ν a T
theorem lazy_seq (f : α → Prog Y V β) (T : Tab V) (φ : β → ℝ≥0∞) :
    mean (lazy ν (a >>= f) T) φ = mean (lawWith (ro ν) a T) fun r => mean (lazy ν (f r.1) r.2) φ := by simp only [lazy_ro, mean_map, mean_lawWith_seq]
theorem lazy_one (T : Tab V) (φ : α → ℝ≥0∞) : mean (lazy ν a T) φ = mean (lawWith (ro ν) a T) fun r => φ r.1 := by simp only [lazy_ro, mean_map]
theorem lazy_map (f : α → β) (T : Tab V) (φ : β → ℝ≥0∞) : mean (lazy ν (f <$> a) T) φ = mean (lazy ν a T) fun r => φ (f r) := by
  simp only [lazy_ro, mean_map, mean_lawWith_map]
end
/-- A bound on an event under each function in place of the hash holds under a random oracle. -/
theorem ran_rare (E : Books p → Prop) {δ : ℝ≥0∞} {C C' : Finset p.Party} {Z : X.Cheats} {Q n ν key next}
    (h : ∀ H, mean (ends C Z C' Q H ν key next n) (fun r => ind (E r.1.1)) ≤ δ) : mean (ran C Z C' Q ν key next n) (fun B => ind (E B)) ≤ δ := by
  have := Luck.lazy_le_sum_of_fixed (ν := fun _ : Bytes => unif Out) (ι := Unit) univ (closed ν (Firm.played C C' Q key (together C Z Q next n))) (fun _ => pure ())
    (fun r => ind (E r.1.1)) (fun _ => δ) fun H => by
      rw [Fintype.sum_unique, mean_const]
      refine le_trans (le_of_eq ?_) (h H)
      rw [ends, Luck.flat, Luck.flat, lazy_seq, lazy_one]
      refine mean_congr _ fun ⟨⟨r, s⟩, T⟩ _ => ?_
      dsimp only
      rw [bind_pure_comp, lazy_map]
      exact (mean_const _ _).symm
  rw [Fintype.sum_unique, mean_const] at this
  rwa [ran, law_eq_lazy, lazy_map]
end Rows

/-- About half of `n` steps were lists, and all but `f` lists tested a position or had no pick. -/
def Halved (n : ℕ) (B : Books p) : Prop := n ≤ p.f + 2 * B.lists.length + 1 ∧ B.lists.length ≤ B.count Ending.tested + B.count Ending.blank + p.f
theorem Rows.Busy.halved {Q k n : ℕ} {B : Books p} (i : Busy X Q k n B) (cap : 36 * n ≤ Q) (hT : p.T ≤ #B.active) (c : B.events ≤ p.f) {C H key V}
    (sound : ∀ y ∈ B.lists, y.2.2.Sound C H key V y.1 y.2.1) : Halved n B := by
  have none : B.count stalls = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨⟨l, e, r⟩, hy, rfl⟩ := List.mem_map.1 hx
    cases r
    case stalled => exact (sound _ hy).elim
    all_goals rfl
  have a := i.many cap hT
  have b := i.ends
  refine ⟨?_, by omega⟩
  split_ifs at a <;> omega
variable (h : Met p d X) (hf : p.f ≤ 8) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) {Z : X.Cheats} (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
  {Q : ℕ} (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) (cap : 36 * n ≤ Q) (ν : Shares → PMF Pair) {key : Key} (ht : KeyTest key.2)
include h hf fine hZ hn cap ht
/-- **About half of all steps are lists, and most lists test a position or have no pick.** This fails with a chance of at most `2^-61`, under each key that passes its test. -/
theorem lists_run_of (hP : Progress) {k : ℕ} (k1 : 1 ≤ k) (k5 : k ≤ 5) : 
    (ran C Z C' Q ν key (rule X k msg) n).toOuterMeasure {B | ¬ Halved n B} ≤ .ofReal (bits 61) := by
  have small := (card_le_card fine.sub).trans fine.card.le
  obtain ⟨-, calls, slip, -⟩ := progress_met h hf C small Z hZ Q k msg hn
  have each (H) : mean (ends C Z C' Q H ν key (rule X k msg) n) (fun r => ind (¬ Halved n r.1.1)) ≤ .ofReal (bits 61) := ?_
  · have := ran_rare (fun B => ¬ Halved n B) each
    rwa [mean_ind] at this
  have unsound := (hP p X C C' Z Q _ H ν key _ n _ _ _ fine calls).trans (ENNReal.ofReal_le_ofReal slip.le)
  rw [← mean_ind] at unsound
  have busy := ends_holds (P := Busy X Q k n) (fun c => session_busy h.laid h.ok k1 k5 msg c Q n) C C' Z H ν ht
  generalize ends C Z C' Q H ν key (rule X k msg) n = law at unsound busy ⊢
  have : ∀ r ∈ law.support, ¬ Halved n r.1.1 → ¬ Sound C (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2 := fun r hr bad sound =>
    bad ((busy r hr).halved cap (enough_active h.ok small sound.blame) sound.events sound.lists)
  exact (mean_ind_mono _ this).trans unsound
/-- **The mean number of passes grows with the number of steps,** under the rule with lists of three positions, a usable key and a cap of `36 n` or more attempts. Here `x` is any lower bound on
the share of admitted challenges. The factor is at least 0.005 by the proved share, and 0.559 from `x = 0.6` on. -/
theorem passes_grow_of (hP : Progress) (hT : TestedPass) (hB : FewBlank) (hk : Usable key) {x : ℝ} (hx : x ≤ challengeShare) :
    ENNReal.ofReal ((0.56 - 5.64 * (1 - max x 0.135) ^ 16) * ((n - 10) / 2) - 145) ≤ meanCount (ran C Z C' Q ν key (rule X 1 msg) n) (·.count Ending.passed) := by
  have rare := lists_run_of h hf fine hZ msg hn cap ν ht hP le_rfl (by norm_num)
  have tested := tested_numbers_of (Q := Q) h hf fine hZ msg hn ν hT hk
  obtain ⟨blank, share⟩ := blank_numbers_of (Q := Q) h hf fine hZ msg hn ν hB hk.1 hx
  have all := ran_holds (P := fun B => B.lists.length ≤ n ∧ B.count Ending.skipped ≤ 3 * B.count Ending.blank) ⟨Nat.zero_le _, Nat.zero_le _⟩
    (fun c => (session_busy h.laid h.ok le_rfl (by norm_num) msg c Q n).mono fun B i => ⟨i.few, i.skipped⟩) C C' Z ν key
  set μ := ran C Z C' Q ν key (rule X 1 msg) n
  rw [← mean_ind] at rare
  have step {u v : Books p → ℕ} (top : ∀ B ∈ μ.support, u B ≤ n) (good : ∀ B, n ≤ p.f + 2 * B.lists.length + 1 →
      B.lists.length ≤ B.count Ending.tested + B.count Ending.blank + p.f → u B ≤ v B) : meanCount μ u ≤ meanCount μ v + n * .ofReal (bits 61) := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right rare _) _)
    rw [← mean_mul, meanCount, meanCount, ← mean_add]
    refine mean_mono _ fun B hB => ?_
    by_cases g : Halved n B
    · exact le_add_right (Nat.cast_le.2 (good B g.1 g.2))
    · rw [ind_pos g, mul_one]; exact le_add_left (Nat.cast_le.2 (top B hB))
  have s₁ := step (u := fun _ => n) (v := fun B => 9 + 2 * B.lists.length) (fun _ _ => le_rfl) fun B a _ => by omega
  have s₂ := step (u := (·.lists.length)) (v := fun B => B.count Ending.tested + B.count Ending.blank + 8) (fun B hB => (all B hB).1) fun B _ b => by omega
  have s₃ : meanCount μ (·.count Ending.skipped) ≤ 3 * meanCount μ (·.count Ending.blank) := by
    rw [meanCount, meanCount, ← mean_mul]; exact mean_mono _ fun B hB => by exact_mod_cast (all B hB).2
  have s₄ : meanCount μ (·.lists.length) ≤ n := mean_le _ fun B hB => Nat.cast_le.2 (all B hB).1
  simp only [meanCount, Nat.cast_add, Nat.cast_mul, mean_add, mean_mul, mean_const, Nat.cast_ofNat] at s₁ s₂ s₃ s₄ tested blank ⊢
  generalize mean μ (fun B => (B.lists.length : ℝ≥0∞)) = L, mean μ (fun B => (B.count Ending.tested : ℝ≥0∞)) = T, mean μ (fun B => (B.count Ending.blank : ℝ≥0∞)) = G,
    mean μ (fun B => (B.count Ending.skipped : ℝ≥0∞)) = S, mean μ (fun B => (B.count Ending.passed : ℝ≥0∞)) = P at *
  have y0 : 0 ≤ (1 - max x 0.135) ^ 16 := by positivity
  generalize (1 - max x 0.135) ^ 16 = y at *
  have tiny : n * bits 61 ≤ 0.001 := by
    have a := Rows.bits_nat 61
    push_cast at a
    have n' : (n : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hn
    rw [a]; nlinarith
  have δ : (n : ℝ≥0∞) * .ofReal (bits 61) ≤ .ofReal 0.001 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]; exact ENNReal.ofReal_le_ofReal tiny
  replace s₁ := s₁.trans (add_le_add_right δ _)
  replace s₂ := s₂.trans (add_le_add_right δ _)
  cases P with
  | top => exact le_top
  | coe P =>
  lift L to NNReal using ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) s₄
  lift G to NNReal using ne_top_of_le_ne_top (by finiteness) blank
  lift S to NNReal using ne_top_of_le_ne_top (by finiteness) s₃
  lift T to NNReal using fun e => by
    rw [e, ENNReal.mul_top (by norm_num), top_le_iff] at tested
    exact absurd tested (by finiteness)
  have real {a b : ℝ≥0∞} (hb : b ≠ ⊤) (e : a ≤ b) := ENNReal.toReal_mono hb e
  replace s₁ := real (by finiteness) s₁
  replace s₂ := real (by finiteness) s₂
  replace s₃ := real (by finiteness) s₃
  replace tested := real (by finiteness) tested
  replace blank := real (by finiteness) blank
  refine ENNReal.ofReal_le_of_le_toReal ?_
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] at s₁ s₂ s₃ tested blank ⊢
  have k : (0.56 - 5.64 * y) * ((n - 10) / 2) ≤ (0.56 - 5.64 * y) * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith
/-- **In numbers.** After `2^30` steps more than `2^21` positions have passed in the mean. If the share of admitted challenges is 0.6 or more, as programs show, `n` steps give at least
`0.279 n - 148` passes. -/
theorem passes_numbers_of (hP : Progress) (hT : TestedPass) (hB : FewBlank) (hk : Usable key) :
    let passes := meanCount (ran C Z C' Q ν key (rule X 1 msg) n) (·.count Ending.passed)
    (n = 2 ^ 30 → 2 ^ 21 ≤ passes) ∧ (0.6 ≤ challengeShare → .ofReal (0.279 * n - 148) ≤ passes) := by
  refine ⟨fun e => le_trans ?_ (passes_grow_of h hf fine hZ msg hn cap ν ht hP hT hB hk MoulinTables.Witness.shares_ge.2),
    fun e => le_trans (ENNReal.ofReal_le_ofReal ?_) (passes_grow_of h hf fine hZ msg hn cap ν ht hP hT hB hk e)⟩
  · rw [show (2 ^ 21 : ℝ≥0∞) = .ofReal (2 ^ 21) by norm_num, max_self, e]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [max_eq_left (by norm_num)]
    norm_num
    linarith [n.cast_nonneg (α := ℝ)]

end RobustTables.Witness
