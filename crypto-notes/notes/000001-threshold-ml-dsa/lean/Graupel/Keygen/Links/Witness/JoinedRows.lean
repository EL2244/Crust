import Graupel.Keygen.Links.Witness.JoinedPlan
/-! # Values of the cells that give small secrets and true bits -/
noncomputable section
namespace Graupel.Keygen.Links.Control.Cells
open Classical Finset Common Layout Program Program.Witness
open Moulin (Fp)
open Moulin.Engine (Setup Scene Results Var)
open MoulinUnaided.Engine.Witness (InRun fresh)
open MoulinUnaided.Box (cubeRoot)
attribute [local irreducible] Layout.shown forms free twin

/-- The places of the first signs of ok hold 1, and all others hold -1. -/
def Up (a : ℕ) : Prop := ∃ k < 15360, a = free (122880 + k)
def cells : Cells := fun x => if ∃ a, Up a ∧ x = spot a then 1 else -1
def told (i : ℕ) : Fp := (came (places cells) 14).getD i 0
theorem low {a : ℕ} (h : a < 16384 * 95) : places cells a = if Up a then 1 else -1 := by
  rw [places_low _ h, cells]
  refine if_congr ⟨fun ⟨b, u, e⟩ => ?_, fun u => ⟨a, u, rfl⟩⟩ rfl rfl
  obtain ⟨k, hk, rfl⟩ := u
  have := free_lt (n := 122880 + k) (by omega)
  exact ⟨k, hk, spot_inj (by omega) (by omega) e⟩
theorem at_twin {t s : ℕ} (ht : t < 343680) (hs : s < 2) : places cells (twin t s) = -1 := by
  rw [low ((twin_lt ht hs).trans (by decide)), if_neg fun ⟨_, _, e⟩ => twin_ne_free ht hs e]
theorem up_free {n : ℕ} : Up (free n) ↔ 122880 ≤ n ∧ n < 138240 :=
  ⟨fun ⟨_, _, e⟩ => by have := free_inj e; omega, fun h => ⟨n - 122880, by omega, congrArg free (by omega)⟩⟩
theorem truly : Truly (places cells) told := truly_of (places_one _) (places_prod _) (came_openings _)
theorem square {a} (s : Source a) : Program.sq told a = 1 := by
  rw [truly.toOpened.sq a s, low (meets_source s).2]; split_ifs <;> ring
theorem bit_at {a} (s : Source a) : bit told a (places cells) = if Up a then 1 else 0 := by
  simp only [bit, Pi.smul_apply, Pi.add_apply, smul_eq_mul, unit, cell, places_one, square s, Moulin.Proof.Wit.root_one, low (meets_source s).2]
  split_ifs
  · linear_combination half_two
  · ring
theorem tests : Tests told := by
  have h := truly.toOpened
  have S : Squares told := fun a s => by rw [square s]; exact ⟨IsSquare.one, one_ne_zero⟩
  have good (c) (hc : c < 6) : Program.told told .good c = 1 := by
    rw [truly.good c hc, h.good S hc, if_pos]
    rw [numeral, sum_eq_zero fun j hj => ?_]
    · decide
    have := mem_range.1 hj
    have : bitOf told c j (places cells) = 0 := (bit_at (.inr ⟨_, by omega, rfl⟩)).trans (if_neg fun u => by have := up_free.1 u; omega)
    rw [bitsOf, this, if_neg zero_ne_one, mul_zero]
  refine ⟨S, fun n => ⟨fun _ i hi => ?_, fun _ => ⟨fun c hc => .inr (good c hc), ?_⟩⟩⟩
  · rw [h.cubes i hi, at_twin (by omega) (by decide)]
    exact ⟨⟨_, rfl⟩, by decide +kernel⟩
  · rw [goods, List.filter_eq_self.2 fun c hc => decide_eq_true (good c (List.mem_range.1 hc))]; decide
def outputs : Results := ⟨[], listed (form ∘ Program.kept told)⟩
variable {G : Setup}
theorem yields (t : Moulin.Engine.Task G) : Yields (layout t) cells outputs := fun D g x e hz => by
  have run (c g) (h : ∀ p i, (layout t).Shown D.t p i → c p i = (layout t).exact cells (.inr (p, i))) :
      (layout t).run c g = steps 14 4 t.to.isSome (came (places cells) 0) := by
    have : (Layout.shown.map fun a => c (.ofNat 192 (a / 16384 - 95)) (.ofNat 16384 a)) = came (places cells) 0 :=
      List.map_congr_left fun a ha => by
        have := shown_iff.1 ha
        rw [h _ _ (show _ ∈ Layout.shown by convert ha; simp only [Fin.val_ofNat]; omega),
          exact_at t cells (v := .inr (.ofNat 192 (a / 16384 - 95), .ofNat 16384 a)) (show (Fin.ofNat 192 (a / 16384 - 95)).val < 108 by simp only [Fin.val_ofNat]; omega)]
        exact congrArg _ (by simp only [placeOf, Sum.elim_inr, Fin.val_ofNat]; omega)
    simp only [layout, this]
    exact if_pos fun a s => by rw [(came_same _ (Nat.zero_le _)).sq a s]; exact tests.1 a s
  simp only [MoulinUnaided.Engine.Witness.ran, hz, e, Moulin.Engine.program]
  rw [run _ _ fun _ _ s => by exact if_pos s]
  exact steps_live t tests _ _ 14 0 _ _ rfl
abbrev chosen : Picks := picks told (places cells)
theorem sum_rows {D : Scene G} (e : D.L = layout D.t) (old : D.t.old.Nonempty) {a} (h : Exact D cells a) :
    ∑ j ∈ D.t.old, held (unlisted (outputs.held.map (D.share j (a j).σ))) = chosen.drawn.whole := by
  simp only [outputs, unlisted_map, Function.comp_apply]
  rw [← truly.whole tests, ← held_sum]
  refine congrArg _ (funext fun o => ?_)
  rw [Finset.sum_apply, MoulinUnaided.Engine.Witness.Calm.sum_share D old, ← form_on D.t (kept_mem o), ← e,
    MoulinUnaided.Engine.Witness.Calm.on_congr fun v hv => (Finset.sum_apply v _ fun j => (a j).σ).trans (h v ?_ ?_)]
  · simp only [e, InRun, layout, List.length_map, pairs_len]
    rcases v with x | x <;> exact not_not.1 fun c => hv (if_neg c)
  · intro p c q s
    rw [e] at s
    exact hv (q ▸ ite_eq_right_iff.2 fun _ => Clear.unread (kept_clear o) s)

/-! ## The secrets -/
theorem sign_at {n : ℕ} (h : n < 163200) : chosen.sign n = if 122880 ≤ n ∧ n < 138240 then 1 else 0 := by
  simp only [Picks.sign, picks, Fin.val_ofNat, Nat.mod_eq_of_lt h, bit_at (.inr ⟨n, by omega, rfl⟩), up_free]
  split_ifs <;> simp
theorem thin_at (t : ℕ) : chosen.thin t = 0 := by
  have lt := Nat.mod_lt t (show 0 < 184320 by decide)
  have : bit told (twin (159360 + t % 184320) 0) (places cells) = 0 :=
    (bit_at (.inl ⟨_, by omega, by omega, rfl⟩)).trans (if_neg fun ⟨_, _, e⟩ => twin_ne_free (by omega) (by decide) e)
  simp [Picks.thin, picks, this, -Fin.ofNat_eq_cast]
theorem trit_at (i : ℕ) : chosen.trit i = 0 := by
  have lt := Nat.mod_lt i (show 0 < 5632 by decide)
  have root : cubeRoot ((-1) ^ 3) = -1 := by rw [cubeRoot, ← pow_mul]; exact Odd.neg_one_pow (by decide)
  have zero : trit told (i % 5632) (places cells) = 0 := by
    simp only [trit, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cell, truly.toOpened.cubes _ lt, root,
      truly.toOpened.meets (meets_trit (t := 153728 + i % 5632) (by omega) (by omega)), at_twin (t := 153728 + i % 5632) (s := 1) (by omega) (by decide),
      inv_neg, inv_one]
    ring
  simp only [Picks.trit, picks, Fin.val_ofNat, zero, zero_add]
  decide +kernel
theorem made_eq : chosen.made = ⟨0, 0, chosen.made.g, 0⟩ := by
  have sk : chosen.made.sk = 0 := funext₂ fun a k => by simp only [Picks.made, thin_at, mul_zero, Pi.zero_apply]
  have ok : chosen.made.ok = 0 := funext fun k => by
    have := k.isLt
    simp only [Picks.made, Pi.zero_apply]
    rw [sign_at (by omega), sign_at (by omega), if_pos (by omega), if_neg (by omega)]; rfl
  have s : chosen.made.s = 0 := Prod.ext (funext fun _ => by simp only [Picks.made, trit_at]; rfl) (funext fun _ => by simp only [Picks.made, trit_at]; rfl)
  rw [← sk, ← ok, ← s]
theorem lock_le (j i) : |chosen.made.g j i| ≤ 1 := by
  have := i.isLt; have := j.isLt
  simp only [Picks.made]
  split_ifs
  · rw [sign_at (by omega), sign_at (by omega), if_neg (by omega), if_neg (by omega)]; decide
  · decide
end Cells
open Common Cells Whole Whole.Relay.Rates in
theorem rows : Rows := by
  have h : (∀ i, |(0 : Pair).1 i| ≤ 4) ∧ ∀ i, |(0 : Pair).2 i| ≤ 4 := ⟨fun _ => by simp, fun _ => by simp⟩
  refine ⟨cells, outputs, chosen.drawn, Program.laws ▸ (PMF.mem_support_map_iff ..).2 ⟨chosen, PMF.mem_support_uniformOfFintype _, rfl⟩,
    ?_, fun p => ?_, fun G t => ⟨yields t, fun D a e old => sum_rows e old⟩⟩
  · have auto (k) : (withKey 0).value (.auto k) = 0 := by simp [Made.value, correlation, withKey, polyMul, part]
    refine (congrArg Made.bit made_eq).trans (show (withKey 0).bit = 1 from funext fun b => if_pos ?_)
    have : (withKey 0).tested b = 0 := by
      unfold Made.tested
      simp only [withKey_square, auto, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero]
      fin_cases b <;> rfl
    rw [this, Int.cast_zero, ZMod.val_zero]; exact Nat.zero_le _
  · have lock := lock_le
    show 2 * |chosen.made.value p| < _
    rw [made_eq]
    generalize chosen.made.g = g at lock
    cases p with
    | lock j n => exact (mul_le_mul_of_nonneg_left (lock _ _) zero_le_two).trans_lt (by decide)
    | product j k =>
      have : ∀ x, x * RingOk.element 0 = RingOk.element 0 := fun x => by rw [Proof.Bind.elt_zero, mul_zero]
      rw [Made.value, this, Function.leftInverse_invFun RingOk.element_bijective.1]; exact withKey_small h (.ok k)
    | sk a k => exact withKey_small h (.sk a k)
    | square a k => exact withKey_small h (.square a k)
    | ok k => exact withKey_small h (.ok k)
    | s1 i => exact withKey_small h (.s1 i)
    | s2 i => exact withKey_small h (.s2 i)
    | auto k => exact withKey_small h (.auto k)
end Graupel.Keygen.Links.Control
