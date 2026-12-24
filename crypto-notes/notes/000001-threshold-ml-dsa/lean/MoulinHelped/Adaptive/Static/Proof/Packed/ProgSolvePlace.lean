-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgSolvePlace`.
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
open MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog.Solve
open Classical Finset Moulin.Proof
variable {G : Setup} {t : Task G}

theorem radix_lt {w r X Y : ℕ} (hr : r < w) (h : X < Y) : w * X + r < w * Y :=
  calc w * X + r < w * (X + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ w * Y := Nat.mul_le_mul_left _ h
theorem radix_div {w r X : ℕ} (hr : r < w) : (w * X + r) / w = X := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
theorem radix_mod {w r X : ℕ} (hr : r < w) : (w * X + r) % w = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
theorem radix_inj {w r r' X X' : ℕ} (hr : r < w) (hr' : r' < w) (h : w * X + r = w * X' + r') : X = X' ∧ r = r' :=
  ⟨by rw [← radix_div (X := X) hr, h, radix_div hr'], by rw [← radix_mod (X := X) hr, h, radix_mod hr']⟩
theorem eq_of_div_mod {w x y : ℕ} (h : x / w = y / w) (h' : x % w = y % w) : x = y := by
  rw [← Nat.div_add_mod x w, h, h', Nat.div_add_mod]
theorem div_lt_per {n w x : ℕ} (hw : 0 < w) (h : x < n) : x / w < ceilDiv n w := by
  unfold ceilDiv
  rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm]
  have := Nat.div_add_mod (n + w - 1) w
  have := Nat.mod_lt (n + w - 1) hw
  omega

variable (hz : Sized t)
include hz
theorem k_pos : 0 < t.slots := by have := hz.sizes.2.1; omega
theorem width_pos : 0 < width t := by
  have := hz.sizes.2.1; have := hz.sizes.2.2.2.1; unfold deg at this; unfold width; omega
theorem c_pos : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun e => by have := hz.units.1; rw [e] at this; omega
theorem unit_lt {p : ℕ} (hp : p < polysPerVector t) : p / polysPerUnit t < 11 * t.attempts := by
  rw [Nat.div_lt_iff_lt_mul (c_pos hz)]; unfold polysPerVector at hp; rw [Nat.mul_right_comm]; exact hp
omit hz in
theorem lt_B {u i : ℕ} (hu : u < 11 * t.attempts) (hi : i < polysPerUnit t) : polysPerUnit t * u + i < polysPerVector t :=
  (radix_lt hi hu).trans_eq (by unfold polysPerVector; ring)
theorem mixAt_lt {p : ℕ} (hp : p < polysPerVector t) : mixAt t p < rest t false :=
  radix_lt (Nat.mod_lt _ (width_pos hz)) (radix_lt (Nat.mod_lt _ (c_pos hz)) (div_lt_per (width_pos hz) (unit_lt hz hp)))
theorem mixAt_inj {p p' : ℕ} (h : mixAt t p = mixAt t p') : p = p' := by
  obtain ⟨h1, h2⟩ := radix_inj (Nat.mod_lt _ (width_pos hz)) (Nat.mod_lt _ (width_pos hz)) h
  obtain ⟨h3, h4⟩ := radix_inj (Nat.mod_lt _ (c_pos hz)) (Nat.mod_lt _ (c_pos hz)) h1
  exact eq_of_div_mod (eq_of_div_mod h3 h2) h4
theorem tieAt_lt {x s : ℕ} (hx : x < 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (hs : s < t.slots) : tieAt t x s < rest t true :=
  radix_lt (Nat.mod_lt _ (width_pos hz)) (radix_lt hs (div_lt_per (width_pos hz) hx))
theorem tieAt_inj {x s x' s' : ℕ} (hs : s < t.slots) (hs' : s' < t.slots) (h : tieAt t x s = tieAt t x' s') : x = x' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := radix_inj (Nat.mod_lt _ (width_pos hz)) (Nat.mod_lt _ (width_pos hz)) h
  obtain ⟨h3, h4⟩ := radix_inj hs hs' h1
  exact ⟨eq_of_div_mod h3 h2, h4⟩
omit hz in
theorem live_ok {r : Broadcast G} (h : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) :
    (∀ i < t.attempts, candidateOf t r i < t.candidates) ∧ ∀ i < t.attempts, ∀ j < t.attempts, candidateOf t r i = candidateOf t r j → i = j := by
  set L := (List.range t.candidates).filter (· ∉ r.audited) with hL
  have hnd : L.Nodup := List.nodup_range.filter _
  have hlen : L.length = t.attempts := by
    rw [← List.toFinset_card_of_nodup hnd, show L.toFinset = range t.candidates \ r.audited by ext; simp [L],
      card_sdiff_of_subset h.2, card_range, h.1, Task.candidates, Nat.add_sub_cancel]
  have hget (i) (hi : i < t.attempts) : candidateOf t r i = L[i]'(hlen ▸ hi) := List.getD_eq_getElem _ _ (hlen ▸ hi)
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
  · rw [hget i hi]; exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1
  · rw [hget i hi, hget j hj] at e; exact hnd.getElem_inj_iff.1 e
theorem try_lt {p : ℕ} (hp : p < polysPerVector t) : p / (11 * polysPerUnit t) < t.attempts := by
  rw [Nat.div_lt_iff_lt_mul (by have := c_pos hz; omega), Nat.mul_comm]; exact hp
theorem cx_lt {r : Broadcast G} (h : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) {p : ℕ} (hp : p < polysPerVector t) :
    tiedOf t r 6 p < 11 * polysPerUnit t * t.candidates :=
  radix_lt (Nat.mod_lt _ (by have := c_pos hz; omega)) ((live_ok h).1 _ (try_lt hz hp))
theorem cx_inj {r : Broadcast G} (h : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) {p p' : ℕ} (hp : p < polysPerVector t) (hp' : p' < polysPerVector t)
    (e : tiedOf t r 6 p = tiedOf t r 6 p') : p = p' := by
  have pos : 0 < 11 * polysPerUnit t := by have := c_pos hz; omega
  obtain ⟨h1, h2⟩ := radix_inj (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) e
  exact eq_of_div_mod ((live_ok h).2 _ (try_lt hz hp) _ (try_lt hz hp') h1) h2
theorem inBlock_lt (h4 : 4 ∣ t.attempts) {n e p : ℕ} (he : e < n) (hp : p < polysPerVector t) : inBlock t n e p < n * polysPerVector t := by
  obtain ⟨q, hq⟩ := h4
  have pos : 0 < 44 * polysPerUnit t := by have := c_pos hz; omega
  have hB : polysPerVector t = 44 * polysPerUnit t * q := by unfold polysPerVector; rw [hq]; ring
  have hb : p / (44 * polysPerUnit t) < q := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm, ← hB]; exact hp
  exact (radix_lt (Nat.mod_lt _ pos) (radix_lt he hb)).trans_eq (by rw [hB]; ring)

omit hz
theorem start_succ {n : ℕ} (h : 3 ≤ n) : start t (n + 1) = start t n + zeroed t n := sum_Ico_succ_top h _
theorem start_mono {n n' : ℕ} (h : n ≤ n') : start t n ≤ start t n' := sum_le_sum_of_subset (Ico_subset_Ico_right h)
theorem start_four : start t 4 = roots t := by rw [start_succ le_rfl]; simp [start, zeroed]
theorem zeroed_four : zeroed t 4 = 3 * polysPerVector t + 764 * attemptGroups t := rfl
theorem mask_lt {n j : ℕ} (hn : n ∈ Icc 4 10) (hj : j < zeroed t n) : roots t ≤ start t n + j ∧ start t n + j < start t (n + 1) ∧
    start t (n + 1) ≤ start t 11 := by
  obtain ⟨h4, h10⟩ := mem_Icc.1 hn
  refine ⟨?_, by rw [start_succ (by omega)]; omega, start_mono (by omega)⟩
  rw [← start_four]; exact (start_mono h4).trans (Nat.le_add_right _ _)
theorem mask_inj {n j n' j' : ℕ} (hn : n ∈ Icc 4 10) (hj : j < zeroed t n) (hn' : n' ∈ Icc 4 10) (hj' : j' < zeroed t n')
    (e : start t n + j = start t n' + j') : n = n' ∧ j = j' := by
  have a := mask_lt hn hj
  have a' := mask_lt hn' hj'
  rcases lt_trichotomy n n' with h | h | h
  · have := start_mono (t := t) (show n + 1 ≤ n' from h); omega
  · subst h; exact ⟨rfl, by omega⟩
  · have := start_mono (t := t) (show n' + 1 ≤ n from h); omega
theorem count_false : (count t false).1 = rest t false + start t 11 + 24 := rfl
theorem count_le_place {b : Bool} {n : ℕ} (h : 3 ≤ n) : (count t b).1 ≤ place t b n := by
  have : gives t b 2 = (count t b).1 := if_pos rfl
  rw [← this]
  exact single_le_sum (f := gives t b) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
theorem count_true : rest t true + 2816 + 256 * t.attempts ≤ (count t true).1 := by
  show _ ≤ rest t true + 2856 + 256 * t.attempts + _ + _ + _
  omega
theorem mid_facts : top t true ≤ mid t ∧ mid t + t.macCount.1 + 8 = (count t true).1 := by
  have : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1 := rfl
  unfold mid top
  rw [if_pos rfl]
  omega
end MoulinHelped.Adaptive.Packed.Prog.Solve
