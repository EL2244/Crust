import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardMath
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem wait_pos (h : Is c t seat keeps V vq cov γ n mw ms) {k : ℕ} (hk : k < (waitRecs c.wide).length) :
    0 < ((waitRecs c.wide)[k]).len.val :=
  h.records.1 _ (List.mem_of_mem_drop (List.getElem_mem hk))
theorem recP_lt (h : Is c t seat keeps V vq cov γ n mw ms) {k k' : ℕ} (hkk : k < k') (hk' : k' ≤ (waitRecs c.wide).length) :
    recP c.wide k < recP c.wide k' := by
  have h1 := recP_succ c.wide (k := k) (by omega)
  have h2 := recP_mono c.wide (k := k + 1) (k' := k') (by omega)
  have h3 := wait_pos h (k := k) (by omega)
  omega
theorem recP_inj (h : Is c t seat keeps V vq cov γ n mw ms) {k k' : ℕ} (hk : k ≤ (waitRecs c.wide).length)
    (hk' : k' ≤ (waitRecs c.wide).length) (e : recP c.wide k = recP c.wide k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hl | he | hg
  · exact absurd e (Nat.ne_of_lt (recP_lt h hl hk'))
  · exact he
  · exact absurd e (Nat.ne_of_gt (recP_lt h hg hk))
theorem named_rec (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw)
    {e : Usize × packed.reveal.Reveal × packed.program.Ends} (he : e ∈ c.named.val.drop c.next.val) :
    ∃ k < (waitRecs c.wide).length, e.1.val = placesTo t n + recP c.wide k ∧
      ((waitRecs c.wide)[k]?.map (·.len.val)) = some e.2.1.covers.val.length := by
  obtain ⟨j0, -, -, f, hf, hs, hl⟩ := hb.named e he
  have hfl : f < c.wide.claims.val.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hl; simp at hl
  refine ⟨f - c.wide.received.val, by simp [waitRecs]; omega, ?_, ?_⟩
  · rw [← hs, ← recStart_wait h (by simp [waitRecs]; omega), Nat.add_sub_cancel' hf]
  · rw [← hl]; simp [waitRecs, List.getElem?_drop, Nat.add_sub_cancel' hf]

theorem unnamed_add (t : MoulinMajority.Task G) (n P L : ℕ) :
    unnamedBefore t n (P + L) = unnamedBefore t n P + ((List.range L).filter fun x => !decide (Named t n (P + x))).length := by
  unfold unnamedBefore
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl
theorem unnamed_named (t : MoulinMajority.Task G) (n P L : ℕ) (h : ∀ x < L, Named t n (P + x)) :
    unnamedBefore t n (P + L) = unnamedBefore t n P := by
  rw [unnamed_add, List.filter_eq_nil_iff.2 (fun x hx => by simp [h x (List.mem_range.1 hx)])]
  rfl
theorem unnamed_unnamed (t : MoulinMajority.Task G) (n P L : ℕ) (h : ∀ x < L, ¬ Named t n (P + x)) :
    unnamedBefore t n (P + L) = unnamedBefore t n P + L := by
  rw [unnamed_add, List.filter_eq_self.2 (fun x hx => by simp [h x (List.mem_range.1 hx)]), List.length_range]
theorem unnamed_eq (t : MoulinMajority.Task G) {n v : ℕ} (hn : 4 ≤ n ∧ n ≤ 11) (hv : ¬ Named t n v) :
    unnamedBefore t n v = v - Packed.ahead t n := by
  have hA : Packed.ahead t n ≤ v := by
    by_contra hc; exact hv (.inr (.inl (by omega)))
  have h11 : n = 11 → v < 2 * attemptGroups t := fun e => by
    by_contra hc; exact hv (.inr (.inr ⟨e, by omega⟩))
  have e0 : unnamedBefore t n (0 + Packed.ahead t n) = unnamedBefore t n 0 :=
    unnamed_named t n 0 _ fun x hx => .inr (.inl (by omega))
  have e1 := unnamed_unnamed t n (Packed.ahead t n) (v - Packed.ahead t n) fun x hx => by
    rintro (h3 | hl | ⟨h11', h2⟩)
    · omega
    · omega
    · have := h11 h11'; omega
  rw [Nat.add_sub_cancel' hA] at e1
  rw [e1, ← Nat.zero_add (Packed.ahead t n), e0]
  simp [unnamedBefore]
theorem unnamed_all (ht : Ok t) {n : ℕ} (hn : 3 ≤ n ∧ n ≤ 11) :
    unnamedBefore t n (openedIn t n) = if n = 3 then 0 else zeroed t n := by
  have hz0 : unnamedBefore t n 0 = 0 := by simp [unnamedBefore]
  by_cases h3 : n = 3
  · subst h3
    rw [if_pos rfl, ← Nat.zero_add (openedIn t 3), unnamed_named t 3 0 _ fun x _ => .inl rfl, hz0]
  rw [if_neg h3]
  by_cases h11 : n = 11
  · subst h11
    have hs : openedIn t 11 = 2 * attemptGroups t + 242 * attemptGroups t := by simp [openedIn, Packed.ahead, zeroed]
    have hz : zeroed t 11 = 2 * attemptGroups t := by simp [zeroed]
    rw [hs, hz, unnamed_named t 11 (2 * attemptGroups t) _ fun x _ => .inr (.inr ⟨rfl, by omega⟩),
      ← Nat.zero_add (2 * attemptGroups t), unnamed_unnamed t 11 0 _ fun x hx => by
        rintro (h | h | ⟨-, h⟩) <;> simp [Packed.ahead] at h <;> omega, hz0]
  · have hs : openedIn t n = Packed.ahead t n + zeroed t n := by simp [openedIn, h11]
    rw [hs, unnamed_unnamed t n (Packed.ahead t n) _ fun x hx => by
        rintro (h | h | ⟨h', -⟩)
        · exact h3 h
        · omega
        · exact h11 h',
      ← Nat.zero_add (Packed.ahead t n), unnamed_named t n 0 _ fun x hx => .inr (.inl (by omega)), hz0, Nat.zero_add]

theorem unnamed_mono (t : MoulinMajority.Task G) (n : ℕ) {a b : ℕ} (h : a ≤ b) : unnamedBefore t n a ≤ unnamedBefore t n b := by
  have := unnamed_add t n a (b - a)
  rw [Nat.add_sub_cancel' h] at this
  omega
theorem start_succ (t : MoulinMajority.Task G) {n : ℕ} (h : 3 ≤ n) : start t (n + 1) = start t n + zeroed t n := by
  unfold start; rw [Finset.sum_Ico_succ_top h]
theorem start_mono (t : MoulinMajority.Task G) {a b : ℕ} (h : a ≤ b) : start t a ≤ start t b := by
  unfold start
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl h)

def formsOf (c : program.Program) : List (ℕ × ℕ) :=
  Prog.formsWaiting (c.claims.val.map fun r => (r.len.val, r.per.val)) c.received.val
theorem formsOf_eq (c : program.Program) :
    formsOf c = (waitRecs c).map fun r => (r.len.val, r.len.val * r.per.val) := by
  simp [formsOf, Prog.formsWaiting, waitRecs, List.map_drop]
  rfl
theorem formsOf_length (c : program.Program) : (formsOf c).length = (waitRecs c).length := by
  rw [formsOf_eq, List.length_map]
theorem formsOf_getElem (c : program.Program) {k : ℕ} (hk : k < (formsOf c).length) :
    (formsOf c)[k] = (((waitRecs c)[k]'(by rw [formsOf_length] at hk; exact hk)).len.val,
      ((waitRecs c)[k]'(by rw [formsOf_length] at hk; exact hk)).len.val *
      ((waitRecs c)[k]'(by rw [formsOf_length] at hk; exact hk)).per.val) := by
  simp [formsOf_eq]
end Refine.MoulinMajorityFull.Packed
