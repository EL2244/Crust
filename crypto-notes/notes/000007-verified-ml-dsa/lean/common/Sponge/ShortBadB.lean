import Sponge.ShortBadA
import Sponge.Blocks
import Sponge.ShortGraph
/-! The potential, and one new value of the oracle on blocks. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
abbrev Tab := Table XQ St
/-- What a new value of the oracle may cost. -/
def newCost (N : Nat) : Rat := (N + 1) * (e32 * e32) + 2 * N * e168
theorem bit_nonneg (p : Prop) [Decidable p] : (0 : Rat) ≤ if p then 1 else 0 := by split <;> decide
theorem bit_nonneg' (p : Prop) [Decidable p] : (0 : Rat) ≤ if p then 0 else 1 := by split <;> decide
theorem newCost_nonneg (N : Nat) : 0 ≤ newCost N := by
  have a := Rat.mul_nonneg e32_nonneg e32_nonneg
  have n : (0 : Rat) ≤ N := Rat.natCast_nonneg
  exact Rat.add_nonneg (Rat.mul_nonneg (by grind) a) (Rat.mul_nonneg (by grind) e168_nonneg)
theorem cast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := Rat.natCast_le_natCast.2 h
theorem two_cast (N : Nat) : ((2 * N : Nat) : Rat) = 2 * N := Rat.natCast_mul ..
/-- Keys and first 168 bytes differ. -/
structure Apart (τ : Tab) : Prop where
  keys : (τ.map (·.1)).Nodup
  vals : (τ.map (front 168 ·.2)).Nodup
/-- τ' is τ after a query at x with the value v. -/
structure Grown (τ : Tab) (x : XQ) (v : St) (τ' : Tab) : Prop where
  apart : Apart τ'
  has : (x, v) ∈ τ'
  old : ∀ e ∈ τ, e ∈ τ'
  new : ∀ e ∈ τ', e ∈ τ ∨ e.1 = x
theorem look_mem {τ : Tab} {x : XQ} {v : St} (h : look τ x = some v) : (x, v) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨y, w⟩ := e
    simp only [look] at h
    split at h
    · cases h; rename_i k; rw [k]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem look_none {τ : Tab} {x : XQ} (h : look τ x = none) : x ∉ τ.map (·.1) := by
  induction τ with
  | nil => exact nofun
  | cons e τ ih =>
    obtain ⟨y, w⟩ := e
    simp only [look] at h
    split at h
    · cases h
    · rename_i k; exact List.not_mem_cons_of_ne_of_not_mem (fun z => k z.symm) (ih h)
theorem num_new {a b w w' t f c e g p k N : Rat} (he : 0 ≤ e) (hw : w' ≤ w + t) (ht : t ≤ (N + 1) * e) (hf : f ≤ 2 * N * g)
    (hc : c = (N + 1) * (e * e) + 2 * N * g) : f + ((a + w') * e + b + (p - (k + 1)) * c) ≤ (a + w) * e + b + (p - k) * c := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hw he
  have h2 := Rat.mul_le_mul_of_nonneg_right ht he
  grind

def Sim.labels (s : Sim) : List XQ := s.nodes.filterMap (parse ·.2)
def Sim.fronts (s : Sim) : List Bytes := (s.nodes.filter (is128 ·.2)).map (front 168 ·.1)
/-- The states whose first 168 bytes are those of no node of SHAKE128. -/
noncomputable def Sim.free (s : Sim) : Rat := lsum s.states fun x => if front 168 x ∈ s.fronts then 0 else 1
/-- The nodes of the other kind that agree with v in bytes 136 to 167. -/
noncomputable def Sim.twins (s : Sim) (v : St) : Rat := lsum s.nodes fun n => if is128 n.2 = false ∧ mid v = mid n.1 then 1 else 0
noncomputable def Sim.waits (s : Sim) (τ : Tab) : Rat := lsum τ fun e => if e.1 ∈ s.labels then 0 else s.twins e.2
noncomputable def pot (N : Nat) (s : Sim) (τ : Tab) (n : Nat) : Rat :=
  (3 * n + s.free + s.waits τ) * e32 + (n * (n + 1 + 2 * s.pairs.length) + 2 * N * n) * (e32 * e32) + (2 * N - τ.length) * newCost N

theorem twins_nonneg (s : Sim) (v : St) : 0 ≤ s.twins v := lsum_nonneg fun _ _ => bit_nonneg _
theorem waits_nonneg (s : Sim) (τ : Tab) : 0 ≤ s.waits τ := lsum_nonneg fun e _ => by split; exact Rat.le_refl; exact twins_nonneg s _
theorem free_nonneg (s : Sim) : 0 ≤ s.free := lsum_nonneg fun _ _ => bit_nonneg' _
theorem pot_nonneg {N : Nat} (s : Sim) {τ : Tab} (h : τ.length ≤ 2 * N) (n : Nat) : 0 ≤ pot N s τ n := by
  have a := cast_le h
  have := free_nonneg s
  have := waits_nonneg s τ
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have N0 : (0 : Rat) ≤ N := Rat.natCast_nonneg
  have l0 : (0 : Rat) ≤ s.pairs.length := Rat.natCast_nonneg
  rw [two_cast] at a
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (by grind) e32_nonneg) (Rat.mul_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg n0 (by grind)) (Rat.mul_nonneg (by grind) n0)) (Rat.mul_nonneg e32_nonneg e32_nonneg)))
    (Rat.mul_nonneg (by grind) (newCost_nonneg N))

theorem twins_e (s : Sim) : (unifT St).E s.twins ≤ s.nodes.length * e32 := by
  unfold Sim.twins
  rw [E_lsum]
  refine lsum_le_length _ fun n _ => Rat.le_trans (E_mono _ fun u => ?_) (mid_e (mid n.1))
  split
  · rename_i k; rw [if_pos k.2]
  · exact bit_nonneg _
/-- One query to the oracle on blocks keeps the potential, in the mean. -/
theorem sample {N n : Nat} {s : Sim} {τ : Tab} (hτ : Apart τ) (hs : s.nodes.length ≤ N + 1) (x : XQ)
    (hx : x ∉ τ.map (·.1) → τ.length < 2 * N) {F : St × Tab → Rat} (h1 : ∀ r, F r ≤ 1)
    (hF : ∀ v τ', Grown τ x v τ' → F (v, τ') ≤ pot N s τ' n) : (lazy (FinSum.univ St) τ x).E F ≤ pot N s τ n := by
  cases e : look τ x with
  | some v => rw [E_lazy_some e]; exact hF v τ ⟨hτ, look_mem e, fun _ h => h, fun _ h => .inl h⟩
  | none =>
    have nk := look_none e
    have hl := hx nk
    rw [E_lazy_none e]
    have a : ∀ v, F (v, (x, v) :: τ) ≤ (if front 168 v ∈ τ.map (front 168 ·.2) then 1 else 0) + pot N s ((x, v) :: τ) n := fun v => by
      split
      · have := pot_nonneg (N := N) s (τ := (x, v) :: τ) hl n
        have := h1 (v, (x, v) :: τ)
        grind
      · rename_i k
        rw [Rat.zero_add]
        exact hF v _ ⟨⟨List.nodup_cons.2 ⟨nk, hτ.keys⟩, List.nodup_cons.2 ⟨k, hτ.vals⟩⟩, List.mem_cons_self, fun _ => List.mem_cons_of_mem _,
          fun _ h => (List.mem_cons.1 h).elim (fun z => .inr (z ▸ rfl)) .inl⟩
    have b : (unifT St).E (fun v => if front 168 v ∈ τ.map (front 168 ·.2) then 1 else 0) ≤ 2 * N * e168 := by
      refine Rat.le_trans (union_le _ τ _ (fun e v => front 168 v = front 168 e.2) (fun _ => e168) (fun v h => ?_) fun e _ => front_e e.2) ?_
      · obtain ⟨e, he, k⟩ := List.mem_map.1 h; exact ⟨e, he, k.symm⟩
      · rw [lsum_const, ← two_cast]; exact Rat.mul_le_mul_of_nonneg_right (cast_le (by omega)) e168_nonneg
    have c : (unifT St).E s.twins ≤ (N + 1) * e32 := Rat.le_trans (twins_e s)
      (Rat.mul_le_mul_of_nonneg_right (by have := cast_le hs; rwa [Rat.natCast_add] at this) e32_nonneg)
    have w : ∀ v, s.waits ((x, v) :: τ) ≤ s.waits τ + s.twins v := fun v => by
      have := twins_nonneg s v
      unfold Sim.waits
      rw [lsum_cons]
      split <;> grind
    have w' : (unifT St).E (fun v => s.waits ((x, v) :: τ)) ≤ s.waits τ + (unifT St).E s.twins := by
      refine Rat.le_trans (E_mono _ w) ?_
      rw [E_add]
      exact Rat.add_le_add_right.2 (E_le_const _ (waits_nonneg s τ) fun _ _ => Rat.le_refl)
    have m : (unifT St).mass = 1 := mass_unif Problems.PF.univ_ne
    have p : (unifT St).E (fun v => pot N s ((x, v) :: τ) n) = (3 * n + s.free + (unifT St).E fun v => s.waits ((x, v) :: τ)) * e32 +
        (n * (n + 1 + 2 * s.pairs.length) + 2 * N * n) * (e32 * e32) + (2 * N - (τ.length + 1)) * newCost N := by
      simp only [pot, E_add, E_mul_right, E_const, m, Rat.one_mul, List.length_cons, Rat.natCast_add]; rfl
    refine Rat.le_trans (E_mono (unifT St) a) ?_
    rw [E_add, p]
    exact num_new e32_nonneg w' c b rfl
end MlDsa.Sponge
