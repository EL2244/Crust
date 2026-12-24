import LargeTables.Proof.Engine.Swap.Defs
import LargeTables.Proof.Engine.Swap.Lift

/-! The change of ϱ at a lift: it exists, and it is unique. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}

section Residues
variable {N n m : ℕ} [NeZero N]
theorem gap_iff (hN : N = 2 ^ n) (hm : m ≤ n) (x : ZMod N) : (2 : ZMod N) ^ (n - m) * x = 0 ↔ (2 : ZMod N) ^ m ∣ x := by
  have z : (2 : ZMod N) ^ n = 0 := by have := ZMod.natCast_self N; rw [hN] at this ⊢; exact_mod_cast this
  refine ⟨fun c => ?_, fun ⟨c, hc⟩ => by rw [hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm, z, zero_mul]⟩
  have : ((2 ^ (n - m) * x.val : ℕ) : ZMod N) = 0 := by push_cast; rwa [ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_zero_iff] at this
  have e : 2 ^ (n - m) * 2 ^ m = N := by rw [← pow_add, Nat.sub_add_cancel hm, hN]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity) ((dvd_of_eq e).trans this)
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; rfl⟩
theorem dvd_iff_mod (hN : N = 2 ^ n) (hm : m ≤ n) (x x' : ZMod N) : (2 : ZMod N) ^ m ∣ x - x' ↔ x.val ≡ x'.val [MOD 2 ^ m] := by
  have dv : 2 ^ m ∣ N := hN ▸ pow_dvd_pow 2 hm
  constructor
  · rintro ⟨c, hc⟩
    have := congrArg (ZMod.castHom dv (ZMod (2 ^ m))) hc
    have z : (2 : ZMod (2 ^ m)) ^ m = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ m)
    rw [map_sub, map_mul, map_pow, map_ofNat, z, zero_mul, sub_eq_zero, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val] at this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this
  · intro c
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 c.symm)
    refine ⟨(k : ZMod N), ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod N) hk
    push_cast at this
    simpa only [ZMod.natCast_zmod_val] using this
theorem odd_unit (hN : N = 2 ^ n) (a : ZMod N) : IsUnit (2 * a + 1) := by
  have z : (2 : ZMod N) ^ n = 0 := by have := ZMod.natCast_self N; rw [hN] at this ⊢; exact_mod_cast this
  exact IsNilpotent.isUnit_add_one ⟨n, by rw [mul_pow, z, zero_mul]⟩
theorem even_square (a : ZMod N) : 2 ∣ a ^ 2 + a := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self a.val
  refine ⟨k, ?_⟩
  have := congrArg (Nat.cast : ℕ → ZMod N) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  linear_combination this
theorem parity_iff {N' : ℕ} (hN' : N' = 2) (a b : ℕ) : (a : ZMod N') = (b : ZMod N') ↔ a ≡ b [MOD 2 ^ 1] := by
  rw [ZMod.natCast_eq_natCast_iff, hN', pow_one]
end Residues

variable {ρ : G.Rg}
theorem laned_has (card : #C' = G.f) (p : G.σ → (G.kind ρ).Lane → G.V ρ) :
    (G.kind ρ).Has (.id _) univ G.f' (laned C' ρ p) fun s => (G.kind ρ).inn (p s) := by
  obtain ⟨m, a, b⟩ := (G.kind ρ).has_fill univ C' (fun s => (G.kind ρ).inn (p s)) 0 univ
  rw [card, card_univ] at b
  exact b.congr (fun _ _ => rfl) fun s => a s (mem_univ s)
theorem laned_mem (p : G.σ → (G.kind ρ).Lane → G.V ρ) {j} (hj : j ∈ C') : laned C' ρ p j = 0 := (G.kind ρ).fill_mem _ _ _ hj
theorem laned_shift (p c : G.σ → (G.kind ρ).Lane → G.V ρ) (k : G.V ρ) (j : G.H) :
    laned C' ρ (fun s b => p s b + k * c s b) j = laned C' ρ p j + k • laned C' ρ c j := by
  have e : (fun s => (G.kind ρ).inn fun b => p s b + k * c s b) = (fun s => (G.kind ρ).inn (p s)) + fun s => k • (G.kind ρ).inn (c s) := by
    funext s; rw [Pi.add_apply, ← map_smul, ← map_add]; rfl
  have z : (0 : G.H → G.P ρ) = 0 + 0 := (add_zero _).symm
  rw [laned, e, z, Ring.fill_add]
  congr 1
  simp only [laned, Ring.fill, lagrange, smul_sum]
  refine sum_congr rfl ?_
  rintro (s | l) - <;> simp
/-- The part of the square that is doubled. -/
def psi (C' : Finset G.H) (α β : G.H → G.P ρ) (q : G.Pos ρ → G.V ρ) (i : G.Pos ρ) : G.V ρ :=
  (G.kind ρ).out (slotsOf ρ (fun j => α j * laned C' ρ (curry q) j + β j * laned C' ρ (curry q) j ^ 2) i.1) i.2
theorem psi_steady (α β : G.H → G.P ρ) : Steady (psi C' α β) := by
  intro k p p' hp i
  choose c hc using hp
  have e : curry p = fun s b => curry p' s b + 2 ^ k * curry c s b := by funext s b; simp only [curry]; linear_combination hc (s, b)
  refine ⟨(G.kind ρ).out (slotsOf ρ (fun j => let d := laned C' ρ (curry p') j; let u := laned C' ρ (curry c) j
    α j * u + β j * (2 * d * u + ((2 : G.V ρ) ^ k • u) * u)) i.1) i.2, ?_⟩
  rw [psi, psi, ← Pi.sub_apply, ← map_sub, slotsOf, slotsOf, ← Ring.extend_sub, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, slotsOf, ← Ring.extend_smul]
  refine congrArg (fun a => (G.kind ρ).out a i.2) (Ring.extend_congr (fun j _ => ?_) _)
  simp only [e, laned_shift, Algebra.smul_def]
  ring
theorem square_out (ok : G.Ok) (card : #C' = G.f) {α β Q : G.H → G.P ρ} {q : G.Pos ρ → G.V ρ}
    (hQ : ∀ j, let d := laned C' ρ (curry q) j; Q j = d * d + d + 2 * (α j * d + β j * d ^ 2)) (i : G.Pos ρ) :
    (G.kind ρ).out (slotsOf ρ Q i.1) i.2 = q i ^ 2 + q i + 2 * psi C' α β q i := by
  have a := laned_has card (curry q); have two := ok.two_lt
  have b := (a.mul a).extend subset_rfl (by omega) i.1
  have c := a.extend subset_rfl (by omega) i.1
  rw [funext hQ, slotsOf, Ring.extend_add, Ring.extend_add, Ring.extend_mul, b, c, map_add, map_add, Ring.out_mul, Ring.out_inn, two_mul, two_mul, map_add]
  simp only [Pi.add_apply, Pi.mul_apply, curry, sq, psi, slotsOf]

/-- The sizes of a lift in use. -/
theorem lift_sizes (g : Pr.Good) {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) : let m := ((Pr.lift ρ l).map (·.m)).getD 0
    1 ≤ m ∧ m ≤ (G.down ρ l).n := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (isSome_of_liftRound hl)
  have := g.lifts ρ l u hu
  simp only [hu, Option.map_some, Option.getD_some]
  exact ⟨this.2.2.1, this.2.2.2.1⟩
theorem squared_eq (l : G.Lift ρ) (q : G.Pos ρ → G.V ρ) (j : G.H) : let d := laned C' ρ (curry q) j
    squared C' y ρ l (laned C' ρ (curry q)) j = d * d + d + 2 * (y j ρ (.seed l) * d + (0 : G.H → G.P ρ) j * d ^ 2) := by
  simp only [squared]; split_ifs with c
  · simp [laned_mem _ c]
  · simp only [Pi.zero_apply]; ring
theorem roots_exist' (ok : G.Ok) (g : Pr.Good) (card : #C' = G.f) {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) (π) : ∃ p, Roots C' Pr y ρ l π p := by
  obtain ⟨m1, mn⟩ := lift_sizes g hl
  obtain ⟨hN, n1, hN'⟩ := (G.down ρ l).size
  set m := ((Pr.lift ρ l).map (·.m)).getD 0 with hm
  have st := psi_steady (C' := C') (fun j => y j ρ (.seed l)) 0
  obtain ⟨p, a, b⟩ := root_exists st (fun i => ((π i.1 ((G.down ρ l).lane i.2)).val : G.V ρ)) even_square (m - 1)
  rw [Nat.sub_add_cancel m1] at b
  have lt (i) : (p i).val % 2 ^ m < (G.kind ρ).N := (Nat.mod_lt _ (by positivity)).trans_le (hN ▸ pow_le_pow_right₀ one_le_two mn)
  let q : G.Pos ρ → G.V ρ := fun i => ((p i).val % 2 ^ m : ℕ)
  have val (i) : (q i).val = (p i).val % 2 ^ m := ZMod.val_cast_of_lt (lt i)
  have near (i) : (2 : G.V ρ) ^ m ∣ q i - p i := (dvd_iff_mod hN mn _ _).2 (by rw [val]; exact Nat.mod_modEq _ _)
  refine ⟨curry q, fun s c => ⟨by rw [curry, val]; exact Nat.mod_lt _ (by positivity), ?_, ?_⟩⟩
  · have two : (2 : G.V ρ) ^ 1 ∣ q (s, c) - ((π s ((G.down ρ l).lane c)).val : G.V ρ) := by
      have := dvd_add ((pow_dvd_pow 2 m1).trans (near (s, c))) (pow_one (2 : G.V ρ) ▸ a (s, c))
      rwa [sub_add_sub_cancel] at this
    have small : (π s ((G.down ρ l).lane c)).val < (G.kind ρ).N :=
      (ZMod.val_lt _).trans_le (by rw [hN, hN']; exact le_self_pow₀ one_le_two (by omega))
    rw [dvd_iff_mod hN n1, ZMod.val_cast_of_lt small, ← parity_iff hN', ZMod.natCast_zmod_val] at two
    exact two
  · rw [square_out ok card (squared_eq l q) (s, c), Setting.Program.gap, ← hm, gap_iff hN mn]
    obtain ⟨u, hu⟩ := near (s, c)
    obtain ⟨w, hw⟩ := st m q p near (s, c)
    obtain ⟨x, hx⟩ := b (s, c)
    exact ⟨x + u * (q (s, c) + p (s, c) + 1) + 2 * w, by linear_combination hx + (q (s, c) + p (s, c) + 1) * hu + 2 * hw⟩
theorem roots_unique (ok : G.Ok) (g : Pr.Good) (card : #C' = G.f) {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) {π p p'} (a : Roots C' Pr y ρ l π p)
    (a' : Roots C' Pr y' ρ l π p') (same : ∀ j ∉ C', y j ρ (.seed l) = y' j ρ (.seed l) ∨
      y j ρ (.seed l) + laned C' ρ p j = y' j ρ (.seed l) + laned C' ρ p' j) : p = p' := by
  obtain ⟨m1, mn⟩ := lift_sizes g hl
  obtain ⟨hN, n1, hN'⟩ := (G.down ρ l).size
  set m := ((Pr.lift ρ l).map (·.m)).getD 0 with hm
  let α (j : G.H) : G.P ρ := if y j ρ (.seed l) = y' j ρ (.seed l) then y j ρ (.seed l) else y j ρ (.seed l) + laned C' ρ p j
  let β (j : G.H) : G.P ρ := if y j ρ (.seed l) = y' j ρ (.seed l) then 0 else -1
  have e (i : G.Pos ρ) := square_out ok card (α := α) (β := β) (Q := squared C' y ρ l (laned C' ρ p)) (q := uncurry p) (fun j => by
    simp only [squared, curry_uncurry, α, β]; split_ifs with c
    all_goals first | simp [laned_mem _ c] | ring) i
  have e' (i : G.Pos ρ) := square_out ok card (α := α) (β := β) (Q := squared C' y' ρ l (laned C' ρ p')) (q := uncurry p') (fun j => by
    simp only [squared, curry_uncurry, α, β]
    by_cases c : j ∈ C'
    · simp [c, laned_mem _ c]
    by_cases c' : y j ρ (.seed l) = y' j ρ (.seed l)
    · rw [if_neg c, if_pos c', if_pos c', c']; ring
    · rw [if_neg c, if_neg c', if_neg c', (same j c).resolve_left c']; ring) i
  have near := root_unique (psi_steady (C' := C') α β) (odd_unit hN) (p := uncurry p) (p' := uncurry p') (fun i => by
    rw [← pow_one 2, dvd_iff_mod hN n1, ← parity_iff hN']; exact (a i.1 i.2).2.1.trans (a' i.1 i.2).2.1.symm) (m := m) fun i => by
    rw [← e, ← e']
    exact dvd_sub ((gap_iff hN mn _).1 (a i.1 i.2).2.2) ((gap_iff hN mn _).1 (a' i.1 i.2).2.2)
  funext s b
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt ((dvd_iff_mod hN mn _ _).1 (near (s, b))) (a s b).1 (a' s b).1)
end LargeTables.Engine.Swap
