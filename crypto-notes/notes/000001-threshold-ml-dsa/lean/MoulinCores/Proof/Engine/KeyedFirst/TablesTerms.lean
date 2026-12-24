import MoulinCores.Statement.Engine.KeyedFirst
import MoulinCores.Proof.Engine.Keyed.Points

/-! # First kind: the message on pieces, pads and hand pads, as the ideal message and a known part -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine Tabled
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Hidden Products With look cover joined tagOf tagKey twinWeight twinPoint)
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) {Q : Type} {A : Q → Type}

/-- The label is that of Open or Answer. -/
def Ends : Label R → Prop | .open .. | .answer .. => True | _ => False
/-- The points `b` of `j` are those that the named points and the hidden values give. -/
structure Fits (b : Held R) (m : Named R) (s : Hidden R) (j : p.Party) : Prop where
  blind : ∀ a, b.blind a = twinPoint C'.1 j a (m.blind a) s.blind
  screen : b.screen = twinPoint C'.1 j default m.screen s.screen
  factor : ∀ i, b.factor i = twinPoint C'.1 j default (m.factor i) (s.factor i)
variable {C'}
theorem twin_hidden (slots : ∀ t s, (R.pts t).Slot (R.slot t s)) {P P₀ : Sets p.Party p.f → Twin R} {v : Twin R} {j : p.Party} (h₀ : P₀ C' = 0)
    (h : ∀ U, j ∉ U.1 → P U = if U = C' then v else P₀ U) (a : R.Slot) :
    (((R.pts .mask).point (R.slot .mask a) (fun U => (P U).1) j, (R.pts .pass).point (R.slot .pass a) (fun U => (P U).2) j) : Twin R) = twinPoint C'.1 j a
      (fun l => ((R.pts .mask).point (R.slot .mask a) (fun U => (P₀ U).1) l, (R.pts .pass).point (R.slot .pass a) (fun U => (P₀ U).2) l)) (v + ∑ U, P₀ U) := by
  refine Prod.ext ?_ ?_
  · refine (point_hidden _ (slots _ a) C' (P₀ := fun U => (P₀ U).1) (v := v.1) (by rw [h₀]; rfl) fun U m => by rw [h U m]; split <;> rfl).trans ?_
    simp only [twinPoint, Rings.pointOf, Prod.fst_add, Prod.fst_sum]
  · refine (point_hidden _ (slots _ a) C' (P₀ := fun U => (P₀ U).2) (v := v.2) (by rw [h₀]; rfl) fun U m => by rw [h U m]; split <;> rfl).trans ?_
    simp only [twinPoint, Rings.pointOf, Prod.snd_add, Prod.snd_sum]
variable {b : Held R} {m : Named R} {s : Hidden R} {j : p.Party}
theorem products_eq (h : Fits C' b m s j) (O x) : products O m.holds b x j = ownProducts C'.1 O m s x j := by
  simp only [products, ownProducts, MoulinCores.Wire.First.products, h.blind, h.screen, h.factor]
  congr
theorem term_eq (c s₂ x ζ y hand ξ) (l : Label R) (h : Ends l → Fits C' b m s j) (O) :
    term panel c m.holds b (fun O i k => (R.pts .low).weight (R.slot .low (m.sigma i k).1) O j * R.pointOf C'.1 j .low (m.sigma i k)
      (-16 * (tagOf (tagKey C'.1 m.tagKey s.tagKeys i) 0 (scale (n := 6) (Pi.single k 1) s₂)).1)) x ζ y ξ j l O + handed hand l =
      ownTerm panel C'.1 c m s s₂ x ζ y hand ξ j l O := by
  cases l
  · exact add_zero _
  · exact add_zero _
  · have h := h trivial
    simp only [term, ownTerm, handed, products_eq h, h.screen, sub_eq_add_neg]
  · have h := h trivial
    simp only [term, ownTerm, handed, products_eq h, h.factor]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (add_zero _))
    · simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.snd_sub, Pi.add_apply]; ring
theorem handed_add (l : Label R) (a a' b b' c c') :
    handed (joined (a + a') (b + b') (c + c')) l = handed (joined a b c) l + handed (joined a' b' c') l := by
  cases l
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · simp only [handed, joined, Products.weigh, Rings.Outputs.masked, Rings.Outputs.passes, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      sum_add_distrib]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (add_zero _).symm) <;>
      simp only [handed, joined, Prod.fst_add, Prod.snd_add, Pi.add_apply, neg_add]
theorem gather_add (c : p.Crew) (l : Label R) (g g' : Finset p.Party → l.Msg) :
    l.gather c j (fun O => g O + g' O) = l.gather c j g + l.gather c j g' := by
  cases l
  · funext e; simp only [Label.gather, Pi.add_apply]; split <;> simp
  · refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Label.gather, Prod.fst_add, Pi.add_apply]; split <;> simp
    · simp only [Label.gather, Prod.snd_add]
      split
      · refine Prod.ext rfl (funext fun i => ?_)
        simp only [Prod.snd_add, Pi.add_apply]; split <;> simp
      · simp
  · rfl
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl) <;> simp only [Label.gather, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
      split <;> simp
theorem cover_sub (c : p.Crew) (ξ) (l : Label R) (u y : l.Msg) : (· - y) <$> (cover c ξ j l (u + y) : With (R := R) Q A _) = cover c ξ j l u := by
  cases l
  case answer =>
    simp only [cover, map_bind, map_pure]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ ?_))
    refine Prod.ext (add_sub_cancel_right ..) (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> abel
  all_goals simp only [cover, map_pure, add_sub_cancel_right]
theorem sum_apart {M : Type} [AddCommMonoid M] (S : Finset p.Party) {f g k : p.Party → M} (h : ∀ i ∈ S, f i = if i ∈ C then k i else g i) :
    ∑ i ∈ S, f i = ∑ i ∈ S \ C, g i + ∑ i ∈ S ∩ C, k i := by
  rw [← sum_sdiff (inter_subset_left (s₁ := S) (s₂ := C)), sdiff_inter_self_left]
  exact congrArg₂ _ (sum_congr rfl fun i m => (h i (mem_sdiff.1 m).1).trans (if_neg (mem_sdiff.1 m).2))
    (sum_congr rfl fun i m => (h i (mem_inter.1 m).1).trans (if_pos (mem_inter.1 m).2))

/-- The message on keys, from one pad for each other sender, three hand pads for each helper, and the keys `ξ`. -/
def formed (c : p.Crew) (t : Twin R → (l : Label R) → Finset p.Party → l.Msg) (j : p.Party) (l : Label R) (pads : p.Party → l.Msg)
    (h₁ : p.Party → (Lot.pool 0).Msg R) (h₂ : p.Party → (Lot.kit 0).Msg R) (h₃ : p.Party → (Lot.nonce 0).Msg R) (ξ : Twin R) : With (R := R) Q A l.Msg :=
  let H := panel c \ p.signers c
  cover c ξ j l (l.gather c j fun O => t ξ l O + handed (joined (∑ i ∈ H, h₁ i) (∑ i ∈ H, h₂ i) (∑ i ∈ H, h₃ i)) l + ∑ i ∈ O.erase j, signed j i (pads i))
/-- The ideal message, from the values of its tables. -/
def shaped (c : p.Crew) (t : Products R → Twin R → (l : Label R) → Finset p.Party → l.Msg) (j : p.Party) (l : Label R) (ρ : Sym2 p.Party → l.Msg)
    (g₁ : p.Party → p.Party → (Lot.pool 0).Msg R) (g₂ : p.Party → p.Party → (Lot.kit 0).Msg R) (g₃ : p.Party → p.Party → (Lot.nonce 0).Msg R) (ξ : Twin R) :
    With (R := R) Q A l.Msg :=
  let H := (panel c \ p.signers c) \ C
  cover c ξ j l (l.gather c j fun O => t (joined (∑ i ∈ H, g₁ i j) (∑ i ∈ H, g₂ i j) (∑ i ∈ H, g₃ i j)) ξ l O + ∑ i ∈ (O \ C).erase j, signed j i (ρ s(j, i)))
/-- **The message on keys, less its known part, is the ideal message.** -/
theorem formed_eq {c t t' l pads h₁ h₂ h₃ ρ g₁ g₂ g₃ ξ n} {k : p.Party → Label.Msg l} {kh : p.Party → (y : Lot) → y.Msg R}
    (ht : ∀ hand O, t ξ l O + handed hand l = t' hand ξ l O) (hp : ∀ i, i ≠ j → pads i = if i ∈ C then k i else ρ s(j, i))
    (hh : Ends l → ∀ i ∈ panel c \ p.signers c, (h₁ i = if i ∈ C then kh i (.pool l.kit.1) else g₁ i j) ∧
      (h₂ i = if i ∈ C then kh i (.kit l.kit) else g₂ i j) ∧ h₃ i = if i ∈ C then kh i (.nonce n) else g₃ i j) :
    (· - known panel C c n j l k kh) <$> (formed panel c t j l pads h₁ h₂ h₃ ξ : With (R := R) Q A _) = shaped panel C c t' j l ρ g₁ g₂ g₃ ξ := by
  rw [shaped, ← cover_sub c ξ l _ (known panel C c n j l k kh), formed, known, ← gather_add]
  congr 3; funext O
  have e : ∑ i ∈ O.erase j, signed j i (pads i) = ∑ i ∈ (O \ C).erase j, signed j i (ρ s(j, i)) + ∑ i ∈ O.erase j ∩ C, signed j i (k i) := by
    rw [← erase_sdiff_comm]
    exact sum_apart C _ fun i m => by rw [hp i (ne_of_mem_erase m)]; split <;> rfl
  rw [e, ← ht]
  by_cases w : Ends l
  · rw [sum_apart C _ fun i m => (hh w i m).1, sum_apart C _ fun i m => (hh w i m).2.1, sum_apart C _ fun i m => (hh w i m).2.2, handed_add]
    abel
  · have z (hand) : handed hand l = 0 := by cases l <;> first | rfl | exact absurd trivial w
    simp only [z]; abel

end MoulinCores.Run.First.Keyed
