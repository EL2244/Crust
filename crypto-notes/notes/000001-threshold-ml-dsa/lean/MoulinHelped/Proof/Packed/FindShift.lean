import MoulinHelped.Proof.Packed.AlgZs
import MoulinHelped.Proof.Packed.FindAny
import MoulinHelped.Proof.Packed.SizePlaces
open Moulin Moulin.Engine MoulinMajority MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

theorem through_add' (s : Finset (Party G)) (f g : Party G → Vals) (e : ℕ) :
    MoulinMajority.through G.point s (fun j => f j + g j) e = MoulinMajority.through G.point s f e + MoulinMajority.through G.point s g e := by
  unfold MoulinMajority.through
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => smul_add _ _ _

def Untied (t : Task G) (δ : Bool → Vals) : Prop :=
  (∀ n < t.slots * rest t false, δ false n = 0) ∧ ∀ n < rest t true, δ true n = 0
theorem Untied.tie (ht : Ok t) {δ : Bool → Vals} (h : Untied t δ) {s : ℕ} (hs : s < t.slots) (n : ℕ) : tieMove t δ s n = 0 := by
  have F := ht.facts
  have hW := F.width_le.1; have hc := F.c_pos; have hck := F.c_k
  unfold tieMove
  dsimp only
  split_ifs with a b
  · have zero : ∀ p < polysPerUnit t * t.slots, (δ false (t.slots * (width t * (n / width t - n / width t % polysPerUnit t + p % polysPerUnit t) +
        n % width t) + p / polysPerUnit t)).1 = 0 := by
      intro p hp
      have h1 : p / polysPerUnit t < t.slots := Nat.div_lt_of_lt_mul hp
      have h2 : n / width t - n / width t % polysPerUnit t + p % polysPerUnit t < mixing t := by
        have e := Nat.div_add_mod (n / width t) (polysPerUnit t)
        have l : n / width t / polysPerUnit t < ceilDiv (11 * t.attempts) (width t) := Nat.div_lt_of_lt_mul a
        have := split_lt (Nat.mod_lt p (by omega : 0 < polysPerUnit t)) l
        unfold mixing; omega
      have h3 := split_lt (Nat.mod_lt n (by omega : 0 < width t)) h2
      rw [h.1 _ (split_lt h1 h3)]; rfl
    have lt : polysPerUnit t * s + n / width t % polysPerUnit t < polysPerUnit t * t.slots := split_lt (Nat.mod_lt _ (by omega)) hs
    unfold unmix mix
    split_ifs
    · rw [Finset.sum_eq_zero fun v hv => by beta_reduce; rw [zero v (by have := mem_range.1 hv; omega), smul_zero], smul_zero]
    · exact zero _ lt
  · have lt : tieAt t (n - width t * mixing t) s < rest t true := by
      have l : (n - width t * mixing t) / width t < tied t := by
        rw [Nat.sub_mul_div]; omega
      exact split_lt (Nat.mod_lt _ (by omega)) (split_lt hs l)
    rw [h.2 _ lt]; rfl
  · rfl

theorem packed_shift (shifts : Packed.Shifts) (ht : Ok t) : ∃ shift : (Bool → Vals) → Table G, ∀ δ, Untied t δ →
    Blind t (shift δ) ∧ ∀ S : SessionView G, S.Keyed t.parties t.parties → ∀ T b n, (if b then n else n / t.slots) < (count t b).1 →
      totalsOf t (S.holds (T + shift δ)) b n = totalsOf t (S.holds T) b n + (δ b n).1 := by
  obtain ⟨shift, veil, -, -, spec⟩ := shifts G t ht
  have hk := ht.packed
  refine ⟨shift, fun δ hδ => ⟨fun S hS T j hj => ?_, fun S hS T b n hn => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := spec S hS T δ j hj
    have := (h2 0 (Deg.zero _) (fun _ _ => rfl) (fun s hs n _ => (hδ.tie ht hs n).symm)).1
    rw [show T + shift δ + veil 0 = T + shift δ by rw [veil.map_zero]; funext i j u n; exact add_zero _] at this
    simp only [dealSent, hk, if_false, this, fun b => (h1 b).1]
  · have move (e : ℕ) : MoulinMajority.through G.point (core t b) (pointsOf t (S.holds (T + shift δ)) b) e =
        MoulinMajority.through G.point (core t b) (pointsOf t (S.holds T) b) e + moveAt t δ b e := by
      have inj : Set.InjOn G.point (core t b : Set (Party G)) :=
        (point_injOn_old ht).mono fun j hj => (mem_sdiff.1 (core_mem hj).2).1
      rw [← through_deg inj (fun j _ => (ht.setup.1 j).2) (core_facts ht b).2.ge (moveAt_deg ht.setup ht δ b) e,
        ← through_add']
      exact Finset.sum_congr rfl fun j hj => by
        rw [pointsOf, ((spec S hS T δ j (core_mem hj).2).1 b).2 (core_mem hj).1]; rfl
    simp only [totalsOf, hk, if_false, values]
    cases b
    · simp only [Bool.false_eq_true, if_false] at hn ⊢
      rw [move, moveAt_slot ht.setup ht δ (Nat.mod_lt _ (by omega))]
      simp only [Pi.add_apply, Prod.fst_add, MoulinMajority.cut, if_pos hn, Nat.div_add_mod]
    · simp only [if_true] at hn ⊢
      rw [move, moveAt_zero]
      simp only [Pi.add_apply, Prod.fst_add, MoulinMajority.cut, if_pos hn]

def spot (b : Bool) (n : ℕ) (x : Fp) : Bool → Vals := fun b' e => if b' = b ∧ e = n then (x, 0) else 0
def spot4 (n : ℕ) (y : Fin 8 → Fp) : Bool → Vals := fun b e => if b = true ∧ n ≤ e then (nth y (e - n), 0) else 0
theorem spot_untied {n : ℕ} (h : t.slots * rest t false ≤ n) (x : Fp) : Untied t (spot false n x) :=
  ⟨fun e he => if_neg (by omega), fun e _ => if_neg (by simp)⟩
theorem spot4_untied {n : ℕ} (h : rest t true ≤ n) (y : Fin 8 → Fp) : Untied t (spot4 n y) :=
  ⟨fun e _ => if_neg (by simp), fun e he => if_neg (by omega)⟩
theorem ch_spot4 {V V' : Dealt} {m : ℕ} {y : Fin 8 → Fp}
    (h : ∀ c : Fin 8, V' true (top t true + m + c) = V true (top t true + m + c) +
      (spot4 (top t true + m) y true (top t true + m + c)).1) :
    Check.coords (ch t V' true m) = Check.coords (ch t V true m) + y := by
  have inv : ∀ w : Fin 8 → Fp, Check.coords (ofCoords w) = w := Check.coords.apply_symm_apply
  unfold ch
  rw [inv, inv]
  funext c
  rw [h c, Pi.add_apply]
  simp [spot4, nth]
end MoulinHelped.Find
