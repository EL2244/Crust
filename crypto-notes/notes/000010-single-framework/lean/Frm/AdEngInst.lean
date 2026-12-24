import Frm.AdEngMain
import Frm.LssInst
namespace Frm.Ad.Eng
open Skel Skel.Dist Classical Lean.Grind
open Frm.Lss (ksum msum coef vanish coef_spec vanish_mem weights msum_congr msum_add smul_msum ksum_smul msum_swap ksum_lin ksum_congr msum_zero)
variable {K Pt X O M : Type} [CommRing K] [Mod K X] [Mod K O] [Mod K M]

def poly (pt : Pt → K) (d : Nat) (ρ : Nat → M) (i : Pt) : M := msum K (List.range d) fun j => pt i ^ (j + 1) ⋆ ρ j
theorem poly_add (pt : Pt → K) (d : Nat) (ρ : Nat → M) (κ : Nat → K) (x : M) (i : Pt) :
    poly pt d (fun j => ρ j + κ j ⋆ x) i = poly pt d ρ i + ksum (List.range d) (fun j => pt i ^ (j + 1) * κ j) ⋆ x := by
  simp only [poly, Mod.smul_add, ← Mod.mul_smul]; rw [msum_add, ksum_smul]
/-- Degree d, points pt with inverses inv, at most d adaptive corruptions, records below m. -/
def shamir (X O : Type) [Mod K X] [Mod K O] (pt inv : Pt → K) (d m : Nat) : Sch K Pt X O :=
  ⟨fun u => ∃ ρ, ∀ i, u i = poly pt d ρ i, fun e y => ∃ ρ, ∀ i, e i = y + poly pt d ρ i, fun c i => vanish inv c (pt i),
    fun c => c.length ≤ d, m⟩
variable {pt inv : Pt → K} {d m : Nat}
theorem poly_move {c c' : List Pt} (h : c.length ≤ d) (h' : c'.length ≤ d) (ρ : Nat → M) (x : M) (i : Pt) :
    poly pt d (fun j => ρ j + (coef inv c j - coef inv c' j) ⋆ x) i =
      poly pt d ρ i + (vanish inv c (pt i) - vanish inv c' (pt i)) ⋆ x := by
  rw [poly_add, ← (coef_spec inv c (pt i) d h).2, ← (coef_spec inv c' (pt i) d h').2,
    ksum_congr (g := fun j => 1 * (pt i ^ (j + 1) * coef inv c j) + (-1) * (pt i ^ (j + 1) * coef inv c' j)) fun _ _ => by grind, ksum_lin]
  congr 2; grind
theorem read0 {H : List Pt} {a : Pt → K} (ha : ∀ n, n < H.length → ksum H (fun b => a b * pt b ^ n) = 0 ^ n) (hl : d + 1 ≤ H.length)
    (y : M) (ρ : Nat → M) : msum K H (fun i => a i ⋆ (y + poly pt d ρ i)) = y := by
  have h0 := ha 0 (by omega)
  simp only [Semiring.pow_zero] at h0
  simp only [Mod.smul_add, poly, smul_msum, ← Mod.mul_smul]
  rw [msum_add, ← ksum_smul, ksum_congr (g := fun b => a b * 1) fun _ _ => by grind, h0, Mod.one_smul, msum_swap,
    msum_congr (g := fun _ => 0) fun j hj => by
      rw [← ksum_smul, ha (j + 1) (by have := List.mem_range.1 hj; omega), Semiring.pow_succ, show (0 : K) ^ j * 0 = 0 by grind,
        Mod.zero_smul], msum_zero, Key.add_zero K]
theorem shamir_ok (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) {B : BoxPar Pt X O}
    (ha : ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ g ∈ G, g < m) (hq : ∀ W, B.Q W → W.Nodup ∧ 2 * d + 1 ≤ W.length) :
    (shamir X O pt inv d m).Ok B := by
  refine ⟨Nat.zero_le _, ha, fun c _ i hi => vanish_mem hi (hu i), fun c c' h h' u x ⟨ρ, e⟩ => ⟨_, fun i =>
    (congrArg (· + _) (e i)).trans (poly_move (inv := inv) h h' ρ x i).symm⟩, fun c h G φ hφ u y hu' => ?_, fun c h W q e y e' y' ⟨ρ, s⟩ ⟨ρ', s'⟩ ee => ?_⟩
  · refine ⟨fun j => φ (fun g => choose (hu' g) j) + coef inv c j ⋆ y, fun i => ?_⟩
    have : (fun g => u g i) = fun g => msum K (List.range d) fun j => pt i ^ (j + 1) ⋆ choose (hu' g) j :=
      funext fun g => choose_spec (hu' g) i
    show φ (fun g => u g i) + vanish inv c (pt i) ⋆ y = _
    rw [this, hφ.msum, poly_add, ← (coef_spec inv c (pt i) d h).2, Mod.add_smul, Mod.one_smul, ← Mod.add_assoc (K := K),
      ← Mod.add_assoc (K := K), Mod.add_comm (K := K) y]; rfl
  · obtain ⟨hn, hl⟩ := hq W q
    have h1 : (W.filter (· ∈ c)).length ≤ c.length :=
      List.Nodup.length_le_of_subset (hn.filter _) fun j hj => by simpa using (List.mem_filter.1 hj).2
    have h2 : ∀ W : List Pt, (W.filter (· ∈ c)).length + (W.filter (· ∉ c)).length = W.length := fun W => by
      induction W with
      | nil => rfl
      | cons a W ih => by_cases ha : a ∈ c <;> simp [ha] at ih ⊢ <;> omega
    have h3 : c.length ≤ d := h
    have h4 := h2 W
    obtain ⟨a, w⟩ := weights pt 0 (W.filter (· ∉ c)) (hn.filter _) fun i _ j _ => hd i j
    rw [← read0 (d := d) w (by omega) y ρ, ← read0 (d := d) w (by omega) y' ρ']
    exact msum_congr fun i hi => by
      rw [← s, ← s', ee i (List.mem_filter.1 hi).1 (by simpa using (List.mem_filter.1 hi).2)]

/-- Uniform coefficients for the records below m. xs lists all elements of X once. -/
noncomputable def uniform (xs : List X) (pt : Pt → K) (d m : Nat) : Dist (Hid Pt X) :=
  (prodF (fun _ => prodF (fun _ => unif xs) (fun _ => 0) (List.range d)) (fun _ _ => 0) (List.range m)).map fun ρ g => poly pt d (ρ g)
theorem unif_add {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) (K : Type) [CommRing K] [Mod K X] (a : X) (G : X → Rat) :
    (unif xs).E (fun x => G (x + a)) = (unif xs).E G := by
  have p : (xs.map (· + a)).Perm xs := by
    refine (List.perm_ext_iff_of_nodup (List.pairwise_map.2 (hn.imp fun h e => h (Lss.add_cancel (K := K) e))) hn).2 fun y => ?_
    refine ⟨fun _ => hx _, fun _ => List.mem_map.2 ⟨y + (-1 : K) ⋆ a, hx _, ?_⟩⟩
    rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) _ a, Lss.add_neg, Key.add_zero K]
  simp only [E_unif]
  rw [← Unif.lsum_perm' p G, Skel.lsum_map]
theorem uniform_fair {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) : (shamir X O pt inv d m).Fair (uniform xs pt d m) := by
  refine ⟨fun u hu g => ?_, fun c c' h h' y G => ?_⟩
  · obtain ⟨ρ, _, rfl⟩ := supp_map hu; exact ⟨_, fun _ => rfl⟩
  · have z : ∀ j, ¬ j < d → coef inv c j - coef inv c' j = 0 := fun j hj => by
      have a : c.length ≤ d := h
      have a' : c'.length ≤ d := h'
      rw [(coef_spec inv c 0 j (by omega)).1, (coef_spec inv c' 0 j (by omega)).1]; grind
    simp only [uniform, E_map]
    refine Eq.trans (E_congr _ fun ρ => ?_) (Comp.Ad.prodF_shift _ _ _ List.nodup_range
      (fun g ρ j => ρ j + (coef inv c j - coef inv c' j) ⋆ (shamir X O pt inv d m).cut y g)
      (fun g _ => Comp.Ad.prodF_shift _ _ _ List.nodup_range (fun j x => x + (coef inv c j - coef inv c' j) ⋆ _)
        (fun j _ => unif_add hn hx K _) fun j hj => by rw [z j (by simpa using hj), add_zs])
      (fun g hg => by
        funext j
        rw [Sch.cut, if_neg (show ¬ g < (shamir X O pt inv d m).m from fun x => hg (List.mem_range.2 x)), add_s0]) fun ρ => G fun g => poly pt d (ρ g))
    congr 1; funext g i; exact (poly_move h h' _ _ i).symm

theorem uniform_mass {xs : List X} (hx : xs ≠ []) (d : Nat) : (uniform (K := K) xs pt d m).mass = 1 := by
  have := prodF_mass (k := fun _ : Nat => prodF (fun _ : Nat => unif xs) (fun _ => (0 : X)) (List.range d)) (fun _ _ => 0)
    (fun _ => prodF_mass _ (fun _ => mass_unif hx) _) (List.range m)
  simpa only [uniform, Dist.mass, E_map] using this

end Frm.Ad.Eng
