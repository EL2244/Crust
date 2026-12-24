import MoulinHelped.Witness.PackedControls.Spec
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation
open Classical Finset Function Polynomial Shared.Games Moulin.Proof
variable {G : Setup}

theorem showingF_true (t : Task G) i r n l o : showingF t i true r n l o = covered t i r n l o := rfl

theorem showingF_pair (t : Task G) i r n (l : List SlotRelation) (o : PartyState G) j (hj : j % 2 = 0) (hl : j + 1 < l.length) :
    (showingF t i false r n l o j).1 - (showingF t i false r n l o (j + 1)).1 = claimAt t i l o j - claimAt t i l o (j + 1) := by
  have h0 : j - j % 2 = j := by omega
  have h1 : j + 1 - (j + 1) % 2 = j := by omega
  simp only [showingF, claimAt, coverOfF, ofP, Bool.false_eq_true, if_false, h0, h1,
    List.getElem?_eq_getElem hl, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hl), Option.elim]
  ring

theorem showingF_through (t : Task G) r n (l : List SlotRelation) (o : Party G → PartyState G) j (c : ℕ → Twin) (hG : G.Ok) (ht : t.Ok)
    (hj : j % 2 = 0) (hl : j + 1 < l.length)
    (hc : ∀ i ∈ t.parties, ((claimAt t i l (o i) j - claimAt t i l (o i) (j + 1), 0) : Twin) = curve (#t.parties - 1) c (G.point i)) (e : ℕ) :
    through G.point t.parties (fun i => (((showingF t i false r n l (o i) j).1 - (showingF t i false r n l (o i) (j + 1)).1, 0) : Twin)) e =
      curve (#t.parties - 1) c e := by
  have hx : Set.InjOn G.point t.parties := ((hG.2 t.committee).1.injOn).mono ht.1
  have h128 : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  have hn : #t.parties - 1 + 1 ≤ #t.parties := by have := card_pos.2 ht.2.1; omega
  have e1 : through G.point t.parties (fun i => (((showingF t i false r n l (o i) j).1 - (showingF t i false r n l (o i) (j + 1)).1, 0) : Twin)) e =
      through G.point t.parties (fun i => curve (#t.parties - 1) c (G.point i)) e := by
    unfold through
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [showingF_pair t i r n l (o i) j hj hl, hc i hi]
  rw [e1]
  exact through_curve hx h128 hn c e

theorem twice : Twice := ⟨fun _ => showingF_true, fun _ => showingF_pair, fun _ => showingF_through⟩

theorem cover_twin (m : ℕ) (q q' Z : Fp[X]) (S : Finset Fp) (hq : q.natDegree < m) (hq' : q'.natDegree < m)
    (hZ : Z.natDegree < m) (hS : ∀ x ∈ S, q.eval x = q'.eval x) :
    ∃ Z' : Fp[X], Z'.natDegree < m ∧ (∀ x ∈ S, Z'.eval x = Z.eval x) ∧ q' - Z' = q - Z := by
  refine ⟨Z + (q' - q), ?_, fun x hx => ?_, by ring⟩
  · calc (Z + (q' - q)).natDegree ≤ max Z.natDegree (q' - q).natDegree := natDegree_add_le _ _
      _ ≤ max Z.natDegree (max q'.natDegree q.natDegree) := max_le_max le_rfl (natDegree_sub_le _ _)
      _ < m := max_lt hZ (max_lt hq' hq)
  · simp only [eval_add, eval_sub, hS x hx]; ring

theorem low_cover_shows (d : ℕ) (q q' Z Z' : Fp[X]) (S : Finset Fp) (hd : d < (q' - q).natDegree)
    (hS : (q' - q).natDegree < #S) (hZ : Z.natDegree ≤ d) (hZ' : Z'.natDegree ≤ d) :
    ∃ x ∈ S, (q' - Z').eval x ≠ (q - Z).eval x := by
  by_contra h
  push Not at h
  have hD : ((q' - q) - (Z' - Z)).natDegree = (q' - q).natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le hZ' hZ)) hd)
  have h0 : (q' - q) - (Z' - Z) = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    (fun x hx => by have := h x hx; simp only [eval_sub] at this ⊢; linear_combination this) (hD ▸ hS)
  have : (q' - q).natDegree = 0 := by rw [← hD, h0, natDegree_zero]
  omega

theorem squares_apart : ∃ a a' : Fp[X], a.natDegree ≤ 2 ∧ a'.natDegree ≤ 2 ∧ (a ^ 2).eval (slotAt 0 : Fp) = (a' ^ 2).eval (slotAt 0 : Fp) ∧
    (a ^ 2).eval (slotAt 1 : Fp) = (a' ^ 2).eval (slotAt 1 : Fp) ∧ a.eval 1 = a'.eval 1 ∧ (a' ^ 2 - a ^ 2).natDegree = 4 := by
  refine ⟨64 * Polynomial.X, -Polynomial.X ^ 2 + 65 * Polynomial.X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · compute_degree!
  · compute_degree!
  · simp [slotAt]
  · simp only [slotAt, one_ne_zero, if_false, eval_pow, eval_mul, eval_add, eval_neg, eval_X, eval_ofNat]
    push_cast; ring
  · simp only [eval_mul, eval_add, eval_neg, eval_pow, eval_X, eval_ofNat]; ring
  · have e : (-Polynomial.X ^ 2 + 65 * Polynomial.X : Fp[X]) ^ 2 - (64 * Polynomial.X) ^ 2 =
        Polynomial.X ^ 4 - 130 * Polynomial.X ^ 3 + 129 * Polynomial.X ^ 2 := by ring
    rw [e]
    compute_degree!

theorem lowCover : LowCover := ⟨cover_twin, low_cover_shows, squares_apart⟩

theorem tie_tied (t : Task G) i o g s (h1 : mixing t ≤ g) (h2 : g < mixing t + tied t) :
    tie t i o g s = (poly t i o true 0 (t.slots * (g - mixing t) + s)).1 := by
  rw [tie, if_neg (by omega), if_pos h2]

theorem tieAt_div (t : Task G) (n s : ℕ) (hw : 0 < width t) : tieAt t n s / width t = t.slots * (n / width t) + s := by
  rw [tieAt, Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw), add_zero]
theorem tieAt_mod (t : Task G) (n s : ℕ) : tieAt t n s % width t = n % width t := by
  rw [tieAt, Nat.mul_add_mod, Nat.mod_mod]

theorem tiesAt_line (t : Task G) (v : Party G → ℕ → Fp) (n s : ℕ) (hw : 0 < width t) :
    tiesAt t true v n s = outAt t v (tieAt t n s / width t) (tieAt t n s % width t) := by
  rw [tieAt_div t n s hw, tieAt_mod t n s]
  simp only [tiesAt, outAt, if_true, add_zero]

theorem point_ne (hG : G.Ok) (j : Party G) : (G.point j : Fp) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hlt : G.point j < P := lt_of_le_of_lt (hG.1 j).2 (by norm_num [P])
  exact absurd (Nat.eq_zero_of_dvd_of_lt h hlt) (by have := (hG.1 j).1; omega)

theorem tie_lost (t : Task G) (n s : ℕ) (hG : G.Ok) (ht : t.Ok) (hw : 0 < width t) :
    ∃ v, tiesAt t false v n s ≠ outAt t v (tieAt t n s / width t) (tieAt t n s % width t) := by
  obtain ⟨j₀, hj₀⟩ := ht.2.1
  refine ⟨fun j x => if j = j₀ ∧ x = t.slots * (n / width t) + s then 1 else 0, ?_⟩
  rw [← tiesAt_line t _ n s hw]
  simp only [tiesAt, outAt, Bool.false_eq_true, if_true, if_false, add_zero]
  have hl : ∀ j, (if j = j₀ ∧ t.slots * (n / width t) + s + 1 = t.slots * (n / width t) + s then (1 : Fp) else 0) = 0 :=
    fun j => if_neg (by omega)
  simp only [hl, mul_zero, sum_const_zero]
  rw [sum_eq_single j₀ (fun j _ h => by simp [h]) (fun h => absurd hj₀ h)]
  simp only [and_self, if_true, mul_one]
  exact (pow_ne_zero _ (point_ne hG j₀)).symm

theorem loseTie : LoseTie := ⟨fun _ => tie_tied, fun _ => tiesAt_line, fun _ t n s => tie_lost t n s⟩

end MoulinHelped.Packed.Ablation
