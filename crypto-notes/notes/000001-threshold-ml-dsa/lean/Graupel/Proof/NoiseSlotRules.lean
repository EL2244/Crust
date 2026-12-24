import Graupel.Proof.NoiseSlotPartSpec
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Graupel.Proof.Rows

variable {r : Run} {β γ : Type}
theorem Run.Holds.append {n P Q} (h : r.Holds n (P ++ Q)) : r.Holds n P ∧ r.Holds (n + P.length) Q := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simpa using h ⟨i, by simp; omega⟩
  · simpa [add_assoc] using h ⟨P.length + i, by simp⟩
theorem Gives.bind {m : Build β} {f : β → Build γ} {p q} (h : Gives r m p) (k : ∀ a, p a → Gives r (f a) q) :
    Gives r (m >>= f) q := fun n a => k _ (h n a.append.1) _ a.append.2
theorem Gives.pure {a : β} {q : β → Prop} (h : q a) : Gives r (Pure.pure a) q := fun _ _ => h
theorem Gives.mono {m : Build β} {p q : β → Prop} (h : Gives r m p) (k : ∀ a, p a → q a) : Gives r m q :=
  fun n a => k _ (h n a)
theorem Gives.each : ∀ {n : ℕ} {f : Fin n → Build β} {p : Fin n → β → Prop}, (∀ i, Gives r (f i) (p i)) →
    Gives r (Slots.each f) fun x => ∀ i, p i (x i)
  | 0, _, _, _ => .pure fun i => i.elim0
  | _ + 1, _, _, h => (h 0).bind fun _ a => (Gives.each fun i => h i.succ).bind fun _ b => .pure (Fin.cases a b)
theorem Gives.loop {f : ℕ → β → Build β} {b : β} (p : ℕ → β → Prop) (h : p 0 b) :
    ∀ n, (∀ i < n, ∀ x, p i x → Gives r (f i x) (p (i + 1))) → Gives r (Slots.loop f b n) (p n)
  | 0, _ => .pure h
  | n + 1, k => (Gives.loop p h n fun i hi => k i (by omega)).bind (k n (by omega))
theorem gives_write (l : Line) : Gives r (write l) fun w => (l.step r.E).Clear r.w r.s r.vs (r.vs w) :=
  fun _ a => a ⟨0, by simp [write]⟩
theorem gives_emit (t : Step) : Gives r (emit t) fun w => t.Clear r.w r.s r.vs (r.vs w) := gives_write _
theorem gives_combine (t k0) : Gives r (combine t k0) fun w => r.vs w = (t.map fun x => x.2 r.E * r.vs x.1).sum + k0 r.E :=
  (gives_write _).mono fun _ h => by simpa only [Step.Clear, List.map_map, comp_def] using h

namespace Near
variable {e : ℕ} {f g h f' g' : Values}
theorem refl (e f) : Near e f f := by simp [Near]
theorem of_eq (k : f = g) : Near e f g := k ▸ refl e f
theorem trans (a : Near e f g) (b : Near e g h) : Near e f h := by simpa [Near] using dvd_add a b
theorem add (a : Near e f g) (b : Near e f' g') : Near e (f + f') (g + g') := by
  have := dvd_add a b; rwa [sub_add_sub_comm] at this
theorem sub (a : Near e f g) (b : Near e f' g') : Near e (f - f') (g - g') := by
  have := dvd_sub a b; rwa [sub_sub_sub_comm] at this
theorem mul (a : Near e f g) (b : Near e f' g') : Near e (f * f') (g * g') := by
  have := dvd_add (a.mul_right f') (b.mul_left g)
  rwa [show (f - g) * f' + g * (f' - g') = f * f' - g * g' by ring] at this
theorem smul (k : ZMod P4) (a : Near e f g) : Near e (k • f) (k • g) := by
  simpa only [Algebra.smul_def] using (refl e (algebraMap _ _ k)).mul a
theorem sum {ι} {s : Finset ι} {f g : ι → Values} (a : ∀ i ∈ s, Near e (f i) (g i)) : Near e (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Near, ← sum_sub_distrib]; exact dvd_sum a
theorem list {ι} {l : List ι} {f g : ι → Values} (a : ∀ i ∈ l, Near e (f i) (g i)) : Near e (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => exact refl ..
  | cons x l ih => simpa using (a x (by simp)).add (ih fun i hi => a i (by simp [hi]))
theorem comp (a : Near e f g) (p : Slot → Slot) : Near e (f ∘ p) (g ∘ p) := by
  obtain ⟨c, k⟩ := a; exact ⟨c ∘ p, funext fun s => congrFun k (p s)⟩
theorem star (a : Near e f g) : Near e (Star.star f) (Star.star g) := by
  have := map_dvd (starRingEnd Values) a
  rwa [map_pow, map_ofNat, map_sub] at this
end Near
theorem near_iff {e f g} : Near e f g ↔ ∀ s, (769 : PairRing) ^ e ∣ f s - g s := pi_dvd_iff
theorem near_four {f g} : Near 4 f g ↔ f = g := by
  rw [Near, show (769 : Values) ^ 4 = 0 from funext fun _ => (by decide +kernel : (769 : PairRing) ^ 4 = 0), zero_dvd_iff,
    sub_eq_zero]
theorem near_whole {m n : Slot → ℤ} (h : ∀ s, (m s : ZP) = n s) : Near 1 (whole m) (whole n) := near_iff.2 fun s => by
  simpa [whole] using map_dvd (Int.castRingHom PairRing) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (h s).symm)
variable {a : Ct} {l e : ℕ} {f : U} {v v' : Values}
theorem Has.congr (h : Has r a l f e v) (k : Near e v v') : Has r a l f e v' := { h with near := h.near.trans k }
theorem Has.cast {l' f'} (h : Has r a l f e v) (hl : l = l') (hf : f = f') (hv : v = v') : Has r a l' f' e v' := by
  subst hl hf hv; exact h
theorem Has.power' {e'} (h : Has r a l f e v) (k : e = e') : Has r a l f e' v := k ▸ h
theorem Has.val (h : Has r a l f 4 v) : r.val a = v := near_four.1 h.near
theorem Has.self (a : Ct) : Has r a a.level a.factor a.e (r.val a) := ⟨rfl, rfl, rfl, .refl ..⟩
theorem Has.relabel (h : Has r a l f e v) {g : U} (k : Near e (f.val • v) (g.val • v')) : Has r { a with factor := g } l g e v' :=
  ⟨h.level, rfl, h.power, by
    have := ((h.near.smul f).trans k).smul (g⁻¹ : U)
    rwa [Run.val, h.factor, ← Units.smul_def f, smul_inv_smul, ← mul_smul _ g.val, Units.inv_mul, one_smul] at this⟩

theorem unitOf_coe {n : ℕ} (h : n.Coprime 769) : (unitOf n : ZMod P4) = n := by
  rw [unitOf, dif_pos ((ZMod.isUnit_iff_coprime ..).2 (h.pow_right 4)), IsUnit.unit_spec]
theorem gone_coe (l d) : (gone l d : ZMod P4) = (dropped l d).prod := unitOf_coe (Nat.coprime_list_prod_left_iff.2 fun p hp =>
  (by decide +kernel : ∀ p ∈ chainPrimes, p.gcd 769 = 1) p (List.mem_of_mem_take (List.mem_of_mem_drop hp)))
@[simp] theorem gone_zero (l) : gone l 0 = 1 := Units.ext (by rw [gone_coe]; simp [dropped])

variable [hF : Fact First]
def hom : RingSk →+* Values := hF.out.1.1.choose
theorem slots_eq : slots = hom := funext fun y => (hF.out.1.1.choose_spec y).symm
theorem near_of_dvd (he : e ≤ 4) {x y : RingSk} (h : Rows.tp ^ e ∣ x - y) : Near e (slots x) (slots y) := by
  have := (hF.out.1.2.2.1 e he _).2 h
  rwa [slots_eq, map_sub, ← slots_eq] at this
theorem near_scalar {n} (hn : n ≤ 4) (k : ZMod P4) : Near n (slots (r.E.C.scalar n k)) (algebraMap _ _ k) := by
  have := near_of_dvd hn (r.fits.scalar n k)
  rwa [slots_eq, map_natCast, ← map_natCast (algebraMap (ZMod P4) Values), ZMod.natCast_zmod_val, ← slots_eq] at this
omit hF in
theorem near_plain (e) (v : Slot → ZMod P4) : Near e (slots (plain e v r.E)) fun s => algebraMap _ _ (v s) := r.fits.plain ..
end Graupel.Proof.Noise.Slots
