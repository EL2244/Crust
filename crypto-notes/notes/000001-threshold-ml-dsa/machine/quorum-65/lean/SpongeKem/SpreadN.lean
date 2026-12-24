import SpongeKem.SpreadS
/-! Three draws of noise whose differences are given. -/
namespace Threshold.Moulin.Perm.Sp
open Skel Skel.Dist E2E Classical Kem
open Orc (octets)

theorem rank_law (G : Nat → Rat) : ((unifNat 16).E fun x => G (rank x)) = (G 0 + 4 * G 1 + 6 * G 2 + 4 * G 3 + G 4) / 16 := by
  rw [unifNat, ← PF.unif_map, show (List.range 16).map rank = [2, 3, 3, 4, 1, 2, 2, 3, 1, 2, 2, 3, 0, 1, 1, 2] by decide, E_unif]
  simp only [lsum_cons, lsum_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Rat.natCast_ofNat]
  grind
theorem trio : ∀ a, a < 5 → ∀ b, b < 5 → ∀ c, c < 5 → ((unifNat 16).E fun x => (unifNat 16).E fun y => (unifNat 16).E fun z =>
    yes (rank y + a = b + rank x ∧ rank z + a = c + rank x)) ≤ 173 / 2048 := by
  simp only [yes_and, E_mul_left, E_mul_right]
  simp only [fun a b c => rank_law fun x => ((unifNat 16).E fun y => yes (rank y + a = b + x)) * (unifNat 16).E fun z => yes (rank z + a = c + x)]
  simp only [fun a t => rank_law fun y => yes (y + a = t)]
  simp only [fun a t : Nat => (ind_yes (a = t) (d := Nat.decEq a t)).symm]
  decide +kernel
theorem nib_law (G : (Nat → Nat) → Rat) (h : ∀ f g, (∀ n < 128, f n = g n) → G f = G g) :
    ((unifT Y).E fun y => G (nib y)) = (iid (unifNat 16) 128).E fun l => G (l.getD · 0) := by
  have k : ∀ n (G : List Nat → Rat), ((octets n).E fun s => G (s.flatMap fun b => [b % 16, b / 16 % 16])) = (iid (unifNat 16) (2 * n)).E G := by
    intro n
    induction n with
    | zero => intro G; simp only [octets, iid, E_pure, List.flatMap_nil]
    | succ n ih =>
      intro G
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      simp only [octets, iid, E_bind, E_map, List.flatMap_cons] at ih ⊢
      rw [split_law 16 16, E_comm (unifNat 16)]
      refine E_congr_supp fun a ha => E_congr_supp fun b hb => ?_
      have := PF.unifNat_supp ha; have := PF.unifNat_supp hb
      rw [← ih, show (a + 16 * b) % 16 = a by omega, show (a + 16 * b) / 16 % 16 = b by omega]; rfl
  have g : ∀ (s : Bytes) n, (s.flatMap fun b => [b % 16, b / 16 % 16]).getD n 0 = s.getD (n / 2) 0 / 16 ^ (n % 2) % 16 := by
    intro s
    induction s with
    | nil => simp
    | cons b s ih => exact fun
      | 0 => by simp
      | 1 => by simp
      | n + 2 => by rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega, List.getD_cons_succ, ← ih]; rfl
  rw [← k 64, ← Orc.unifT_bytes]
  refine E_congr _ fun y => h _ _ fun n a => ?_
  rw [g, PF.bytesOf_getD _ (by omega), nib]
  congr 4
  exact Fin.ext (Nat.mod_eq_of_lt (by omega))
theorem three_iid (d : Dist Nat) {w : Rat} (hw : 0 ≤ w) (n : Nat) (P : Nat → Nat → Nat → Nat → Prop)
    (h : ∀ i, (d.E fun x => d.E fun y => d.E fun z => yes (P i x y z)) ≤ w) :
    ((iid d n).E fun a => (iid d n).E fun b => (iid d n).E fun c => yes (∀ i < n, P i (a.getD i 0) (b.getD i 0) (c.getD i 0))) ≤ w ^ n := by
  induction n generalizing P with
  | zero => simp [iid, yes]
  | succ n ih =>
    simp only [iid, E_bind, E_map, Nat.forall_lt_succ_left, List.getD_cons_zero, List.getD_cons_succ, yes_and, E_mul_left, E_mul_right]
    rw [Rat.pow_succ, Rat.mul_comm _ w]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (h 0) (E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => yes_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left (ih (fun i => P (i + 1)) fun i => h (i + 1)) hw)
/-- The noise from the chunks x, y, z has the differences of that from a, b, c. -/
def Like (a b c x y z : Nat → Nat) : Prop :=
  ∀ n < 128, rank (y n) + rank (a n) = rank (b n) + rank (x n) ∧ rank (z n) + rank (a n) = rank (c n) + rank (x n)
theorem rank_lt (x : Nat) : rank x < 5 := by unfold rank; omega
theorem like_le (a b c : Nat → Nat) :
    ((unifT Y).E fun x => (unifT Y).E fun y => (unifT Y).E fun z => yes (Like a b c (nib x) (nib y) (nib z))) ≤ (173 / 2048) ^ 128 := by
  have e : ∀ {x x' y y' z z'}, (∀ n < 128, x n = x' n ∧ y n = y' n ∧ z n = z' n) → yes (Like a b c x y z) = yes (Like a b c x' y' z') := fun h =>
    congrArg yes (propext (forall_congr' fun n => forall_congr' fun k => by rw [(h n k).1, (h n k).2.1, (h n k).2.2]))
  rw [nib_law (fun x => (unifT Y).E fun y => (unifT Y).E fun z => yes (Like a b c x (nib y) (nib z)))
    fun _ _ h => E_congr _ fun _ => E_congr _ fun _ => e fun n k => ⟨h n k, rfl, rfl⟩]
  simp only [fun x => nib_law (fun y => (unifT Y).E fun z => yes (Like a b c x y (nib z)))
    fun _ _ h => E_congr _ fun _ => e fun n k => ⟨rfl, h n k, rfl⟩]
  simp only [fun x y => nib_law (fun z => yes (Like a b c x y z)) fun _ _ h => e fun n k => ⟨rfl, rfl, h n k⟩]
  exact three_iid _ (by decide +kernel) 128 (fun n x y z => rank y + rank (a n) = rank (b n) + rank x ∧ rank z + rank (a n) = rank (c n) + rank x)
    fun _ => trio _ (rank_lt _) _ (rank_lt _) _ (rank_lt _)
end Threshold.Moulin.Perm.Sp
