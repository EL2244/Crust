-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SizePlaces`.
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeSized
open MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : Task G}

theorem split_eq {W x y a b : ℕ} (ha : a < W) (hb : b < W) (h : W * x + a = W * y + b) : x = y ∧ a = b := by
  have hW : 0 < W := by omega
  have d (z e : ℕ) (he : e < W) : (W * z + e) / W = z ∧ (W * z + e) % W = e := by
    constructor
    · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt he, zero_add]
    · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  have e1 := d x a ha; have e2 := d y b hb
  rw [h] at e1
  exact ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩
theorem split_lt {W q a M : ℕ} (ha : a < W) (hq : q < M) : W * q + a < W * M := by
  have : W * (q + 1) ≤ W * M := Nat.mul_le_mul_left W hq
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

variable (F : Facts t)
include F

theorem Facts.mixAt_inj {p p' : ℕ} (h : mixAt t p = mixAt t p') : p = p' := by
  have hW := F.width_le.1; have hc := F.c_pos
  unfold mixAt at h
  obtain ⟨h1, h2⟩ := split_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
  obtain ⟨h3, h4⟩ := split_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
  have hu : p / polysPerUnit t = p' / polysPerUnit t := by
    rw [← Nat.div_add_mod (p / polysPerUnit t) (width t), ← Nat.div_add_mod (p' / polysPerUnit t) (width t), h3, h2]
  rw [← Nat.div_add_mod p (polysPerUnit t), ← Nat.div_add_mod p' (polysPerUnit t), hu, h4]
theorem Facts.mixAt_lt {p : ℕ} (hp : p < polysPerVector t) : mixAt t p < rest t false := by
  have hW := F.width_le.1; have hc := F.c_pos
  obtain ⟨rf, hR, -⟩ := F.rests
  have hu : p / polysPerUnit t < 11 * t.attempts := (Nat.div_lt_iff_lt_mul (by omega)).2 (by unfold polysPerVector at hp; rw [Nat.mul_comm]; linarith)
  have hq : p / polysPerUnit t / width t < ceilDiv (11 * t.attempts) (width t) := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; omega)
  have : polysPerUnit t * (p / polysPerUnit t / width t) + p % polysPerUnit t < polysPerUnit t * ceilDiv (11 * t.attempts) (width t) :=
    split_lt (Nat.mod_lt _ (by omega)) hq
  rw [rf, show polysPerUnit t * (width t * ceilDiv (11 * t.attempts) (width t)) = width t * (polysPerUnit t * ceilDiv (11 * t.attempts) (width t)) by ring]
  exact split_lt (Nat.mod_lt _ (by omega)) this
theorem Facts.tieAt_lt {n s : ℕ} (hn : n < 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (hs : s < t.slots) : tieAt t n s < rest t true := by
  have hW := F.width_le.1
  obtain ⟨-, -, -, rt, ht, -⟩ := F.rests
  have hq : n / width t < tied t := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; omega)
  have : t.slots * (n / width t) + s < t.slots * tied t := split_lt hs hq
  rw [rt, show t.slots * (width t * tied t) = width t * (t.slots * tied t) by ring]
  exact split_lt (Nat.mod_lt _ (by omega)) this

theorem Facts.B_blocks : polysPerVector t = 44 * polysPerUnit t * (t.attempts / 4) := by
  obtain ⟨q, hq⟩ := F.Kdvd
  unfold polysPerVector; rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]; ring
theorem Facts.inBlock_lt {n e p : ℕ} (he : e < n) (hp : p < polysPerVector t) : inBlock t n e p < n * polysPerVector t := by
  have hc := F.c_pos
  rw [F.B_blocks] at hp ⊢
  have hq : p / (44 * polysPerUnit t) < t.attempts / 4 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; exact hp)
  have : n * (p / (44 * polysPerUnit t)) + e < n * (t.attempts / 4) := split_lt he hq
  unfold inBlock
  rw [show n * (44 * polysPerUnit t * (t.attempts / 4)) = 44 * polysPerUnit t * (n * (t.attempts / 4)) by ring]
  exact split_lt (Nat.mod_lt _ (by omega)) this
omit F in
theorem live_facts {r : Broadcast G} (h : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) :
    (∀ k < t.attempts, candidateOf t r k < t.candidates ∧ candidateOf t r k ∉ r.audited) ∧
    ∀ k < t.attempts, ∀ k' < t.attempts, candidateOf t r k = candidateOf t r k' → k = k' := by
  set L := (List.range t.candidates).filter (· ∉ r.audited) with hL
  have nd : L.Nodup := (List.nodup_range).filter _
  have len : L.length = t.attempts := by
    have e1 : L.toFinset = range t.candidates \ r.audited := by
      ext x; simp [hL, Finset.mem_sdiff]
    have e2 := List.toFinset_card_of_nodup nd
    rw [e1, Finset.card_sdiff, Finset.inter_eq_left.2 h.2, Finset.card_range, h.1] at e2
    unfold Task.candidates at e2; omega
  have get (k : ℕ) (hk : k < t.attempts) : candidateOf t r k = L[k]'(by omega) := by
    unfold candidateOf; rw [← hL, List.getD_eq_getElem _ _ (by omega)]
  refine ⟨fun k hk => ?_, fun k hk k' hk' e => ?_⟩
  · rw [get k hk]
    have := List.getElem_mem (l := L) (by omega : k < L.length)
    simp only [hL, List.mem_filter, List.mem_range, decide_eq_true_eq] at this
    exact this
  · rw [get k hk, get k' hk'] at e
    exact (List.Nodup.getElem_inj_iff nd).1 e
omit F in
theorem live_lt (r : Broadcast G) (k : ℕ) (h : 0 < t.candidates) : candidateOf t r k < t.candidates := by
  unfold candidateOf
  rw [List.getD_eq_getElem?_getD]
  cases e : ((List.range t.candidates).filter (· ∉ r.audited))[k]? with
  | none => exact h
  | some x =>
    have := List.mem_of_getElem? e
    simp only [List.mem_filter, List.mem_range] at this
    exact this.1
theorem Facts.tiedOf6 (r : Broadcast G) (j : ℕ) : tiedOf t r 6 j < 11 * polysPerUnit t * t.candidates := by
  have hc := F.c_pos; have hC := F.cands_le.2.1
  have hl := live_lt (t := t) r (j / (11 * polysPerUnit t)) (by unfold Task.candidates; omega)
  show 11 * polysPerUnit t * candidateOf t r (j / (11 * polysPerUnit t)) + j % (11 * polysPerUnit t) < 11 * polysPerUnit t * t.candidates
  exact split_lt (Nat.mod_lt _ (by omega)) hl
theorem Facts.tiedOf6_inj {r : Broadcast G} (h : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) {j j' : ℕ}
    (hj : j < polysPerVector t) (hj' : j' < polysPerVector t) (e : tiedOf t r 6 j = tiedOf t r 6 j') : j = j' := by
  have hc := F.c_pos
  change 11 * polysPerUnit t * candidateOf t r (j / (11 * polysPerUnit t)) + j % (11 * polysPerUnit t) = 11 * polysPerUnit t * candidateOf t r (j' / (11 * polysPerUnit t)) + j' % (11 * polysPerUnit t) at e
  obtain ⟨e1, e2⟩ := split_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
  have lt (x : ℕ) (hx : x < polysPerVector t) : x / (11 * polysPerUnit t) < t.attempts := (Nat.div_lt_iff_lt_mul (by omega)).2 (by unfold polysPerVector at hx; linarith)
  have := (live_facts h).2 _ (lt j hj) _ (lt j' hj') e1
  rw [← Nat.div_add_mod j (11 * polysPerUnit t), ← Nat.div_add_mod j' (11 * polysPerUnit t), this, e2]
omit F in
theorem tiedOf11 (r : Broadcast G) (j : ℕ) : tiedOf t r 11 j = 11 * polysPerUnit t * t.candidates + j - 2 * attemptGroups t := rfl

omit F in
theorem top_false : top t false = rest t false + start t 11 := by simp [top, count]
omit F in
theorem count_true : (count t true).1 = top t true + 40 + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1 := by simp [top, count]; ring
omit F in
theorem mid_eq : mid t = top t true + 32 + 16 * (plan t).k1 + 16 * (plan t).k2 ∧ (count t true).1 = mid t + t.macCount.1 + 8 := by
  have := count_true (t := t); unfold mid; omega
end MoulinHelped.Adaptive.Packed
