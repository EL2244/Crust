import XorPadBalance
/-! The counting argument at the end of the proof of Theorem 4(b). -/
open Finset Counting
set_option linter.unusedSectionVars false
namespace TwoFlowHiding
variable {W F R : Type*} [AddCommGroup W] [CommRing F] [CharP F 2] [AddCommGroup R]

variable {k : ℕ}
abbrev Sec (k : ℕ) (W F : Type*) := (Fin k → Fin k → W) × (Fin k → Fin k → F)
def sv (a : Sec k W F) (i j : Fin k) : W := a.1 i j + a.1 j i
def Nv (a : Sec k W F) (i j : Fin k) : F := a.2 i j + a.2 j i
def xv (H : Fin k → Fin k → W → F → F) (a : Sec k W F) (i j : Fin k) : F :=
  H (min i j) (max i j) (sv a i j) (Nv a i j)
def yv (ι : W →+ F) (H : Fin k → Fin k → W → F → F) (a : Sec k W F) (i j : Fin k) : F :=
  a.2 i j + xv H a i j * ι (a.1 i j)
def zv (enc : W → R) (v : Fin k → R) (a : Sec k W F) (i : Fin k) : R :=
  v i + ∑ j with i < j, enc (a.1 i j) - ∑ j with j < i, enc (a.1 i j + sv a j i)

theorem zv_eq (enc : W → R) (v : Fin k → R) (a : Sec k W F) (i) : zv enc v a i = v i + zv enc 0 a i := by
  simp [zv, add_sub_assoc]

def dl (enc : W ≃ R) (t : Fin k → Fin k → R) (a : Sec k W F) (i j : Fin k) : W :=
  a.1 (min i j) (max i j) + enc.symm (enc (a.1 (min i j) (max i j)) + t (min i j) (max i j))
def Phi (ι : W →+ F) (H : Fin k → Fin k → W → F → F) (enc : W ≃ R) (t : Fin k → Fin k → R)
    (a : Sec k W F) : Sec k W F :=
  (fun i j => a.1 i j + dl enc t a i j, fun i j => a.2 i j + xv H a i j * ι (dl enc t a i j))

/-- Honest set S; v, v' agree off S and have the same sum. There is a bijection of all pads and masks
that fixes everything on edges with a corrupt end and carries the view (s,N,x,y,z) for v to that for v'.
Φ is edge-local, so one Φ serves all choices of the corrupt posts. -/
theorem view_bij [Finite W] [Finite F] (hW : ∀ w : W, w + w = 0) (ι : W →+ F)
    (H : Fin k → Fin k → W → F → F) (enc : W ≃ R) (S : Finset (Fin k)) (v v' : Fin k → R)
    (hoff : ∀ i ∉ S, v i = v' i) (hsum : ∑ i, v i = ∑ i, v' i) :
    ∃ Φ : Sec k W F → Sec k W F, Function.Bijective Φ ∧
      (∀ a b i j, a.1 i j = b.1 i j → a.1 j i = b.1 j i → a.2 i j = b.2 i j → a.2 j i = b.2 j i →
        (Φ a).1 i j = (Φ b).1 i j ∧ (Φ a).2 i j = (Φ b).2 i j) ∧ ∀ a,
      sv (Φ a) = sv a ∧ Nv (Φ a) = Nv a ∧ xv H (Φ a) = xv H a ∧ yv ι H (Φ a) = yv ι H a ∧
      zv enc v' (Φ a) = zv enc v a ∧
      ∀ i j, (i ∉ S ∨ j ∉ S) → (Φ a).1 i j = a.1 i j ∧ (Φ a).2 i j = a.2 i j := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨h, hh⟩
  · have : v = v' := funext fun i => hoff i (by simp)
    exact ⟨id, Function.bijective_id, fun _ _ _ _ h1 _ h2 _ => ⟨h1, h2⟩, fun a => by simp [this]⟩
  have h2 : (2 : F) = 0 := CharP.ofNat_eq_zero F 2
  set t : Fin k → Fin k → R :=
    fun i j => (if j = h then v i - v' i else 0) - (if i = h then v j - v' j else 0) with ht
  have dsym : ∀ (a : Sec k W F) i j, dl enc t a j i = dl enc t a i j := by
    intro a i j; simp only [dl, min_comm j i, max_comm j i]
  have xsym : ∀ (a : Sec k W F) i j, xv H a j i = xv H a i j := by
    intro a i j; simp only [xv, min_comm j i, max_comm j i, sv, Nv, add_comm (a.1 j i), add_comm (a.2 j i)]
  have hs : ∀ a, sv (Phi ι H enc t a) = sv a := by
    intro a; funext i j; simp only [sv, Phi, dsym a i j]
    rw [add_add_add_comm, hW, add_zero]
  have hN : ∀ a, Nv (Phi ι H enc t a) = Nv a := by
    intro a; funext i j; simp only [Nv, Phi, dsym a i j, xsym a i j]
    linear_combination (xv H a i j * ι (dl enc t a i j)) * h2
  have hx : ∀ a, xv H (Phi ι H enc t a) = xv H a := by
    intro a; funext i j; simp only [xv, hs, hN]
  have hp : ∀ a i j, i ≤ j → enc ((Phi ι H enc t a).1 i j) = enc (a.1 i j) + t i j := by
    intro a i j hij
    simp only [Phi, dl, min_eq_left hij, max_eq_right hij]
    rw [← add_assoc, hW, zero_add, Equiv.apply_symm_apply]
  have hfl : ∀ (a : Sec k W F) i j, a.1 i j + sv a j i = a.1 j i := by
    intro a i j; rw [sv, add_comm (a.1 j i), ← add_assoc, hW, zero_add]
  refine ⟨Phi ι H enc t, Finite.injective_iff_bijective.1 ?_, ?_, fun a => ⟨hs a, hN a, hx a, ?_, ?_, ?_⟩⟩
  · intro a b hab
    have e1 : ∀ i j, i ≤ j → a.1 i j = b.1 i j := by
      intro i j hij
      have := hp a i j hij
      rw [hab, hp b i j hij] at this
      exact (enc.injective (add_right_cancel this)).symm
    have e2 : dl enc t a = dl enc t b := by
      funext i j; simp only [dl, e1 _ _ (min_le_max (a := i) (b := j))]
    have e3 : xv H a = xv H b := by rw [← hx a, hab, hx]
    simp only [Phi, e2, e3, Prod.mk.injEq] at hab
    refine Prod.ext ?_ ?_ <;> funext i j
    · exact add_right_cancel (congrFun (congrFun hab.1 i) j)
    · exact add_right_cancel (congrFun (congrFun hab.2 i) j)
  · intro a b i j h1 h2 h3 h4
    have : dl enc t a i j = dl enc t b i j := by
      rcases le_total i j with c | c
      · simp only [dl, min_eq_left c, max_eq_right c, h1]
      · simp only [dl, min_eq_right c, max_eq_left c, h2]
    simp only [Phi, xv, sv, Nv, this, h1, h2, h3, h4, and_self]
  · funext i j; simp only [yv, hx]; simp only [Phi, map_add]
    linear_combination (xv H a i j * ι (dl enc t a i j)) * h2
  · funext i
    simp only [zv, hfl]
    rw [sum_congr rfl fun j hj => hp a i j (le_of_lt (mem_filter.1 hj).2),
      sum_congr rfl fun j hj => hp a j i (le_of_lt (mem_filter.1 hj).2), sum_add_distrib, sum_add_distrib]
    have e : ∑ j with i < j, t i j - ∑ j with j < i, t j i = ∑ j, t i j := by
      rw [sum_filter, sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with c | rfl | c
      · simp [c, c.not_gt]
      · simp [ht]
      · simp [c, c.not_gt, ht]
    have e' : ∑ j, t i j = v i - v' i := by
      by_cases c : i = h <;> simp [ht, c, sum_sub_distrib, hsum]
    rw [e', sub_eq_iff_eq_add] at e
    rw [e]; abel
  · intro i j hij
    have t0 : ∀ i j, (i ∉ S ∨ j ∉ S) → t i j = 0 := by
      rintro i j (c | c)
      · have : i ≠ h := fun e => c (e ▸ hh)
        simp [ht, this, hoff i c]
      · have : j ≠ h := fun e => c (e ▸ hh)
        simp [ht, this, hoff j c]
    have : dl enc t a i j = 0 := by
      have : t (min i j) (max i j) = 0 := by
        rcases le_total i j with c | c
        · rw [min_eq_left c, max_eq_right c]; exact t0 _ _ hij
        · rw [min_eq_right c, max_eq_left c]; exact t0 _ _ hij.symm
      simp [dl, this, hW]
    simp [Phi, this]

/-! ## At the parameters of Section F -/
open TwoFlowBalance

theorem int_bijective : Function.Bijective int := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q h => ?_, by simp⟩
  have e : ∀ p : Bits 64, int p = ((finFunctionFinEquiv (m := 2) p : ℕ) : ZMod (2 ^ 64)) := fun p => by
    erw [finFunctionFinEquiv_apply]; push_cast; rfl
  rw [e, e, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Fin.is_lt _), Nat.mod_eq_of_lt (Fin.is_lt _)] at h
  exact finFunctionFinEquiv.injective (Fin.ext h)

/-- What the adversary sees when the honest members in T ⊆ S have opened their bodies: every (s, N', y), the padded
values of T, and the pads and masks on every edge with a corrupt end. -/
noncomputable def view (b) (H : Fin k → Fin k → Bits 64 → 𝔽 → 𝔽) (S T : Finset (Fin k)) (v : Fin k → ZMod (2 ^ 64))
    (a : Sec k (Bits 64) 𝔽) :=
  (sv a, Nv a, yv (ι b) H a, fun i => if i ∈ T then zv int v a i else 0,
    fun i j => if i ∉ S ∨ j ∉ S then (a.1 i j, a.2 i j) else 0)

/-- the honest members' pads and masks from a, and those that corrupt members post from w -/
def posted (S : Finset (Fin k)) (a w : Sec k W F) : Sec k W F :=
  (fun i j => if i ∈ S then a.1 i j else w.1 i j, fun i j => if i ∈ S then a.2 i j else w.2 i j)

/-- the views for every choice of the corrupt posts at once, which covers any number of flows under one label -/
noncomputable def views (b H) (S T : Finset (Fin k)) (v) (a w : Sec k (Bits 64) 𝔽) := view b H S T v (posted S a w)

theorem view_eq (b H) {S T : Finset (Fin k)} {v v' w w' : Fin k → ZMod (2 ^ 64)} (hw : ∀ i ∈ T, v i = w i)
    (hw' : ∀ i ∈ T, v' i = w' i) (hoff : ∀ i ∉ S, w i = w' i) (hsum : ∑ i, w i = ∑ i, w' i) (E : _ → Prop) :
    prob (fun a => E (views b H S T v a)) = prob (fun a => E (views b H S T v' a)) := by
  obtain ⟨Φ, hb, hl, h⟩ := view_bij (add_self_W _ (ι_injective b)) (ι b) H (Equiv.ofBijective _ int_bijective) S w w' hoff hsum
  have : ∀ a, view b H S T v' (Φ a) = view b H S T v a := fun a => by
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := h a
    simp only [view, h1, h2, h4, Prod.mk.injEq, true_and]
    refine ⟨funext fun i => ?_, funext₂ fun i j => ?_⟩ <;> split_ifs with c
    · have := congrFun h5 i
      simpa [zv, h1, hw i c, hw' i c] using this
    · rfl
    · rw [(h6 i j c).1, (h6 i j c).2]
    · rfl
  have hp : ∀ a u, posted S (Φ a) u = Φ (posted S a u) := fun a u => by
    have : ∀ i j, (posted S (Φ a) u).1 i j = (Φ (posted S a u)).1 i j ∧ (posted S (Φ a) u).2 i j = (Φ (posted S a u)).2 i j := by
      intro i j
      by_cases c : i ∉ S ∨ j ∉ S
      · obtain ⟨e1, e2⟩ := (h (posted S a u)).2.2.2.2.2 i j c
        rw [e1, e2]; simp [posted, (h a).2.2.2.2.2 i j c]
      · push Not at c
        simpa [posted, c] using hl a (posted S a u) i j (by simp [posted, c]) (by simp [posted, c]) (by simp [posted, c])
          (by simp [posted, c])
    exact Prod.ext (funext₂ fun i j => (this i j).1) (funext₂ fun i j => (this i j).2)
  have e : ∀ a, views b H S T v' (Φ a) = views b H S T v a := fun a => funext fun u => by rw [views, hp, this, views]
  unfold prob; congr 2
  exact Nat.card_congr ((Equiv.ofBijective Φ hb).subtypeEquiv fun a => by simp [e])

/-- With uniform pads and masks, the views are those of a simulator which gives the honest sum to one honest member h,
gives 0 to the others, and follows the scheme. This holds for every challenge function H. -/
theorem simulate (b H) {S : Finset (Fin k)} {h : Fin k} (hh : h ∈ S) (v : Fin k → ZMod (2 ^ 64)) (E : _ → Prop) :
    prob (fun a => E (views b H S S v a)) = prob (fun a => E (views b H S S (Pi.single h (∑ i ∈ S, v i)) a)) :=
  view_eq b H (w := fun i => if i ∈ S then v i else 0) (fun _ hi => (if_pos hi).symm) (fun _ _ => rfl)
    (fun i hi => by simp [hi, Pi.single_eq_of_ne fun e : i = h => hi (e ▸ hh)]) (by simp) E

/-- Without the padded value of one honest member, the simulator needs no value at all. -/
theorem simulate_silent (b H) {S : Finset (Fin k)} {h : Fin k} (hh : h ∈ S) (v : Fin k → ZMod (2 ^ 64)) (E : _ → Prop) :
    prob (fun a => E (views b H S (S.erase h) v a)) = prob (fun a => E (views b H S (S.erase h) 0 a)) :=
  view_eq b H (w := fun i => if i ∈ S then v i else 0) (w' := Pi.single h (∑ i ∈ S, v i))
    (fun _ hi => (if_pos (mem_of_mem_erase hi)).symm) (fun i hi => by simp [(mem_erase.1 hi).1])
    (fun i hi => by simp [hi, Pi.single_eq_of_ne fun e : i = h => hi (e ▸ hh)]) (by simp) E

/-- The honest sum itself is not hidden: the view determines it. -/
theorem sum_revealed (b H) {S : Finset (Fin k)} {v v' : Fin k → ZMod (2 ^ 64)} {a a'}
    (h : view b H S S v a = view b H S S v' a') : ∑ i ∈ S, v i = ∑ i ∈ S, v' i := by
  have hW := add_self_W _ (ι_injective b)
  have e : ∀ (v : Fin k → ZMod (2 ^ 64)) (a : Sec k (Bits 64) 𝔽),
      ∑ i ∈ S, v i = ∑ i ∈ S, zv int v a i + ∑ i ∈ Sᶜ, zv int 0 a i := fun v a => by
    have : ∑ i, zv int 0 a i = 0 := by simpa [zv, z] using sum_identity hW int 0 a.1 (sv a) fun _ _ _ => rfl
    rw [← sum_add_sum_compl S] at this
    rw [sum_congr rfl fun i _ => zv_eq int v a i, sum_add_distrib, add_assoc, this, add_zero]
  simp only [view, Prod.mk.injEq] at h
  rw [e v a, e v' a']; refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun i hi => by simpa [hi] using congrFun h.2.2.2.1 i
  · refine sum_congr rfl fun i hi => ?_
    have : a.1 i = a'.1 i := funext fun j => congrArg Prod.fst (by simpa [mem_compl.1 hi] using congrFun₂ h.2.2.2.2 i j :
      (a.1 i j, a.2 i j) = (a'.1 i j, a'.2 i j))
    simp [zv, this, h.1]

/-- So a simulator with another sum fails: the test "these views can occur for v" tells the two apart. -/
theorem sum_needed (b H) {S : Finset (Fin k)} {v v' : Fin k → ZMod (2 ^ 64)} (h : ∑ i ∈ S, v i ≠ ∑ i ∈ S, v' i) :
    prob (fun a => views b H S S v a ∈ Set.range (views b H S S v)) = 1 ∧
    prob (fun a => views b H S S v' a ∈ Set.range (views b H S S v)) = 0 := by
  have : IsEmpty {a // views b H S S v' a ∈ Set.range (views b H S S v)} :=
    ⟨fun ⟨_, _, e⟩ => h (sum_revealed b H (congrFun e 0))⟩
  refine ⟨?_, by rw [prob, Nat.card_of_isEmpty]; simp⟩
  rw [prob, Nat.card_congr (Equiv.subtypeUnivEquiv fun a => ⟨a, rfl⟩)]
  exact div_self (by exact_mod_cast Nat.card_pos.ne')

/-- The pairs of a corrupt member are the ones it posts. -/
theorem posts_used (b H) {S T : Finset (Fin k)} {i} (hi : i ∉ S) (v a w j) :
    (views b H S T v a w).2.2.2.2 i j = (w.1 i j, w.2 i j) := by simp [views, view, posted, hi]

/-- With zero masks the view gives the values away. -/
theorem mask_needed (b) {v v' : Fin k → ZMod (2 ^ 64)} {p p' : Fin k → Fin k → Bits 64}
    (h : view b (fun _ _ _ _ => 1) univ univ v (p, 0) = view b (fun _ _ _ _ => 1) univ univ v' (p', 0)) : v = v' := by
  obtain rfl : p = p' := funext₂ fun i j => ι_injective b (by
    simpa [view, yv, xv] using congrFun₂ (congrArg (·.2.2.1) h) i j)
  exact funext fun i => by simpa [view, zv] using congrFun (congrArg (·.2.2.2.1) h) i
end TwoFlowHiding
#print axioms TwoFlowHiding.view_bij
#print axioms TwoFlowHiding.simulate
#print axioms TwoFlowHiding.simulate_silent
#print axioms TwoFlowHiding.sum_revealed
#print axioms TwoFlowHiding.sum_needed
#print axioms TwoFlowHiding.posts_used
#print axioms TwoFlowHiding.mask_needed
