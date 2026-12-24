import Refine.SeedEngine.Proof.Honest.WideBase
import Refine.SeedEngine.Proof.Plan.WideCodes
/-! # Terms modulo 2^n and P add up -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {m n : ℕ}

/-- The points of the Galois ring form a subring, on which pr keeps sums. -/
def Img (m n : ℕ) (y : Lam n) : Prop := ∃ f, y = along (zetaL m n) m f
section
variable (hm : Degree m) (p : 1 ≤ n)
include hm p
theorem img_iff {y : Lam n} : Img m n y ↔ y ∈ (embedL hm p).range := by
  refine ⟨fun ⟨f, e⟩ => ⟨_, (embedL_along hm p f).trans e.symm⟩, fun ⟨g, e⟩ => ⟨((coordsG m n g)[·]!), ?_⟩⟩
  rw [← e, embedL_eq]; rfl
theorem img_digits (a : ℕ) : digits (zetaL m n) a ∈ (embedL hm p).range := ⟨_, embedL_digits hm p a⟩
theorem img_inverse {g : GR m n} (u : IsUnit g) : Ring.inverse (embedL hm p g) ∈ (embedL hm p).range := ⟨_, map_unit_inverse _ u⟩
theorem pr_add {a b : Lam n} (ha : Img m n a) (hb : Img m n b) : (prZ m n (a + b) : Lam n) = prZ m n a + prZ m n b := by
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  have : along (zetaL m n) m f + along (zetaL m n) m g = along (zetaL m n) m fun i => f i + g i := by
    simp only [along, ← sum_add_distrib, Nat.cast_add, add_mul]
  simp only [this, prZ_along hm p, cast_mod_pow (two_pow_L le_rfl), Nat.cast_add]
theorem pr_sum {ι : Type} (s : Finset ι) {y : ι → Lam n} (h : ∀ i ∈ s, Img m n (y i)) :
    (prZ m n (∑ i ∈ s, y i) : Lam n) = ∑ i ∈ s, (prZ m n (y i) : Lam n) := by
  induction s using Finset.induction_on with
  | empty => simpa using congrArg (Nat.cast : ℕ → Lam n) (prZ_cast hm p 0)
  | insert i s hi ih =>
    have t := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, pr_add hm p (h i (mem_insert_self ..))
      ((img_iff hm p).2 (sum_mem fun j hj => (img_iff hm p).1 (t j hj))), ih t]
end
theorem sum_listed {M : Type} [AddCommMonoid M] (U : ℕ) (g : ℕ → M) : ((listed U).map g).sum = ∑ j ∈ members U, g j := by
  rw [← listed_toFinset, List.sum_toFinset _ (listed_nodup U)]
/-- A sum of vectors that one constructor gives. -/
theorem fold_lanes {R : Type} [CommRing R] (wrap : List R → Vec) (add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b))
    {c : ℕ} (l : List ℕ) {g : ℕ → Vec} {y : ℕ → ℕ → R} (h : ∀ j ∈ l, g j = wrap ((List.range c).map (y j))) (z : ℕ → R) :
    l.foldl (fun sum j => sum.add (g j)) (wrap ((List.range c).map z)) = wrap ((List.range c).map fun i => z i + (l.map (y · i)).sum) := by
  induction l generalizing z with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, h j (by simp), add, Bridge.zip_range, ih fun k hk => h k (by simp [hk])]
    simp only [List.map_cons, List.sum_cons, add_assoc]
theorem parts_sum {R : Type} [CommRing R] (wrap : List R → Vec) (add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b))
    {P : Plan} {x : ℕ → Party} {p : ℕ} (zero : Vec.zero (step P p).ring (step P p).count.val = wrap (List.replicate (step P p).count.val 0))
    {y : ℕ → ℕ → R} {v : ℕ → R} (h : ∀ j ∈ members (step P p).senders.val, (x j).part p = wrap ((List.range (step P p).count.val).map (y j)))
    (e : ∀ i < (step P p).count.val, ∑ j ∈ members (step P p).senders.val, y j i = v i) :
    partSum P x p = wrap ((List.range (step P p).count.val).map v) := by
  rw [partSum, zero, ← List.length_range (n := (step P p).count.val), ← List.map_const', List.length_range,
    fold_lanes wrap add _ fun j hj => h j (listed_toFinset _ ▸ List.mem_toFinset.2 hj)]
  exact congrArg wrap (List.map_congr_left fun i hi => by rw [zero_add, sum_listed, e i (List.mem_range.1 hi)])
theorem two_add (n : ℕ) (a b : List (Lam n)) : (Vec.two n a).add (.two n b) = .two n (List.zipWith (· + ·) a b) := by
  simp [Vec.add]

theorem termsWide_holds : TermsWide := by
  intro P x d h p hp s pk hx hd y On lanes hin
  have hm := h.degree
  have n31 := h.n_le
  have lt : ∀ j ∈ members s.senders.val, j < P.terms.n.val := fun j hj => lt_of_member h.preparers_lt
    (mem_members.2 ⟨(mem_members.1 hj).1, h.sender_prepares hp (mem_members.1 hj).2⟩)
  have part (hr : ¬ PlainRing s.ring ∧ ¬ ShortRing s.ring) (j) (hj : j ∈ members s.senders.val) :
      (x j).part p = ((y j).scale (weightsAt P.terms s.senders.val j s.slot.val)).first (deg P) s.ring := by
    obtain ⟨-, k, -⟩ := ((h.steps p hp).1.resolve_left hr.1).resolve_right fun c => hr.2 c.1
    have none : (step P p).parts.val = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      rcases ((h.steps p hp).2.2.2.2.2.2.2.2.2.2.1.2 a ha).2.2.2.1 with e | e | e
      exacts [hr.1 (.inl e), hr.1 (.inr (.inl e)), hr.2 (.inl e)]
    unfold Party.part
    rw [(hx j hj).1, (hx j hj).2]
    have b : s.ring ≠ .Bit := fun e => hr.1 (.inl e)
    rcases k with k | k <;> simp only [k, term, if_neg b, s, y, none, List.foldl_nil]
  have okS := (h.sized hp).ring
  cases e : s.ring <;> simp only [] <;> rw [e] at part hin okS
  · rename_i k
    intro z img ⟨len, cur⟩
    have e' : (step P p).ring = .Z k := e
    have s0 : s.slot.val = 0 := ((((h.steps p hp).1.resolve_left (by simp [e', PlainRing])).resolve_right (by simp [e', ShortRing])).2.2.2.1
      pk).resolve_right (by simp [e', h.kind.1])
    rw [s0] at part cur
    obtain ⟨p1, -⟩ := RingOk.bits (.inl okS)
    rw [Codes.numbersOf_eq, List.map_map]
    refine parts_sum (.two k.val) (two_add _) (by rw [show (step P p).ring = _ from e]; rfl)
      (y := fun j i => prZ (deg P) k.val (weightZ P.terms k.val s.senders.val j 0 * ((y j).ls k.val).getD i 0)) (fun j hj => ?_) fun i hi => ?_
    · rw [part (by simp [PlainRing, ShortRing]) j hj, Vec.first, Codes.numbersOf_eq]
      have a := hin j hj
      have b := own_range (len j hj)
      revert a b
      rcases y j with _ | _ | _ | _ | ⟨w, l⟩ | _ <;> intro a b <;> first | exact a.elim | skip
      replace a : k.val ≤ w := a
      have dz : down a (weightZ P.terms w s.senders.val j 0) = weightZ P.terms k.val s.senders.val j 0 := by
        have pt (l) : down a (pointZ (degreeOf P.terms) w l) = pointZ (degreeOf P.terms) k.val l := by
          rw [pointZ, digits_map, down_zeta (degree_of h.terms).1 p1, pointZ]
        rw [weightZ, map_weight _ pt _ _ _ fun l hl => apartZ h.terms (p1.trans a) (lt j hj) (lt l (mem_of_mem_erase hl))
          (ne_of_mem_erase hl).symm, weightZ, slotZ, slotZ, if_pos rfl, if_pos rfl, map_zero]
      have : (Vec.scale (weightsAt P.terms s.senders.val j 0) (.two w l)).ls k.val =
          ((Vec.two w l).ls k.val).map (weightZ P.terms k.val s.senders.val j 0 * ·) := by
        simp only [Vec.scale, Vec.ls, List.map_map, Function.comp_def, ← down_eq a, map_mul, weightsAt, dz]
      rw [this]
      conv_lhs => rw [show (Vec.two w l).ls k.val = _ from b]
      simp only [List.map_map, Function.comp_def, readZ]
      rfl
    · rw [← pr_sum hm p1 _ fun j hj => (img_iff hm p1).2 (mul_mem ?_ ?_)]
      · have := (cur i hi).interp (fun a ha b hb => apartZ h.terms p1 (lt a ha) (lt b hb)) hd
        refine (congrArg (fun a => (prZ (deg P) k.val a : Lam k.val)) this).trans ?_
        simp only [prZ_cast hm p1, cast_mod_pow (two_pow_L le_rfl), Function.comp]
      · have d := degree_of h.terms
        have := h.slots_bounds
        refine ⟨weight (pointG _ _) (slotG P.terms _ 0) s.senders.val j, ?_⟩
        refine (map_weight _ (embedL_point d.1 p1) _ _ _ fun l hl => unit_inG d.1 ?_ ?_ ?_).trans (by rw [embedL_slot p1 d.1]; rfl)
        · have := lt j hj; omega
        · have := lt l (mem_of_mem_erase hl); omega
        · have := ne_of_mem_erase hl; omega
      · have l : ((y j).ls k.val).length = s.count.val := len j hj
        rw [List.getD_eq_getElem _ _ (hi.trans_eq l.symm)]
        exact (img_iff hm p1).1 (img j hj _ (List.getElem_mem _))
  · rename_i k
    intro v ⟨len, cur⟩
    obtain ⟨p1, -⟩ := RingOk.bits (.inr okS)
    refine parts_sum (.two k.val) (two_add _) (by rw [show (step P p).ring = _ from e]; rfl)
      (y := fun j i => weightZ P.terms k.val s.senders.val j s.slot.val * ((y j).ls k.val).getD i 0) (fun j hj => ?_)
      fun i hi => (cur i hi).interp (fun a ha b hb => apartZ h.terms p1 (lt a ha) (lt b hb)) hd
    rw [part (by simp [PlainRing, ShortRing]) j hj]
    have a := hin j hj
    have b := own_range (len j hj)
    revert a b
    rcases y j with _ | _ | _ | _ | ⟨w, l⟩ | _ <;> intro a b <;> first | exact a.elim | skip
    obtain rfl : k.val = w := a
    simp only [readZ, Vec.ls_two] at b ⊢
    conv_lhs => rw [b]
    simp only [Vec.first, Vec.scale, List.map_map, Function.comp_def, weightsAt]
    rfl
  · intro v ⟨len, cur⟩
    refine parts_sum .big (fun _ _ => rfl) (by rw [show (step P p).ring = _ from e]; rfl)
      (y := fun j i => weight pointP 0 s.senders.val j * (y j).ps.getD i 0) (fun j hj => ?_)
      fun i hi => (cur i hi).interp (fun a ha b hb => apartP (by have := lt a ha; omega) (by have := lt b hb; omega)) hd
    rw [part (by simp [PlainRing, ShortRing]) j hj]
    have a := hin j hj
    have b := own_range (len j hj)
    revert a b
    rcases y j with _ | _ | _ | _ | _ | l | _ <;> intro a b <;> first | exact a.elim | skip
    simp only [readP, Vec.ps] at b ⊢
    conv_lhs => rw [b]
    simp only [Vec.first, Vec.scale, List.map_map, Function.comp_def, weightsAt]
    rfl
  · intro v ⟨len, cur⟩
    refine parts_sum .six (fun _ _ => rfl) (by rw [show (step P p).ring = _ from e]; rfl)
      (y := fun j i => inSix (weight pointP 0 s.senders.val j) * (y j).sixes.getD i 0) (fun j hj => ?_) fun i hi => ?_
    · rw [part (by simp [PlainRing, ShortRing]) j hj]
      have a := hin j hj
      have b := own_range (len j hj)
      revert a b
      rcases y j with _ | _ | _ | _ | _ | _ | l | _ <;> intro a b <;> first | exact a.elim | skip
      simp only [readSix, Vec.sixes] at b ⊢
      conv_lhs => rw [b]
      simp only [Vec.first, Vec.scale, List.map_map, Function.comp_def, weightsAt]
      rfl
    · simp only [inSix_weight]
      exact (cur i hi).interp (fun a ha b hb ne =>
        map_sub toSix _ _ ▸ (apartP (by have := lt a ha; omega) (by have := lt b hb; omega) ne).map toSix) hd
  · intro v ⟨len, cur⟩
    refine parts_sum .large (fun _ _ => rfl) (by rw [show (step P p).ring = _ from e]; rfl)
      (y := fun j i => weight Large.pointP 0 s.senders.val j * (y j).larges.getD i 0) (fun j hj => ?_)
      fun i hi => (cur i hi).interp (fun a ha b hb => apartLarge (by have := lt a ha; omega) (by have := lt b hb; omega)) hd
    rw [part (by simp [PlainRing, ShortRing]) j hj]
    have a := hin j hj
    have b := own_range (len j hj)
    revert a b
    cases y j <;> intro a b <;> first | exact a.elim | skip
    simp only [readLarge, Vec.larges] at b ⊢
    conv_lhs => rw [b]
    simp only [Vec.first, Vec.scale, List.map_map, Function.comp_def, weightsAt]
    rfl
  · intro v ⟨len, cur⟩
    refine parts_sum .large6 (fun _ _ => rfl) (by rw [show (step P p).ring = _ from e]; rfl)
      (y := fun j i => Large.inSix (weight Large.pointP 0 s.senders.val j) * (y j).large6s.getD i 0) (fun j hj => ?_) fun i hi => ?_
    · rw [part (by simp [PlainRing, ShortRing]) j hj]
      have a := hin j hj
      have b := own_range (len j hj)
      revert a b
      cases y j <;> intro a b <;> first | exact a.elim | skip
      simp only [readLarge6, Vec.large6s] at b ⊢
      conv_lhs => rw [b]
      simp only [Vec.first, Vec.scale, List.map_map, Function.comp_def, weightsAt]
      rfl
    · simp only [inLarge_weight]
      exact (cur i hi).interp (fun a ha b hb ne =>
        map_sub toLarge _ _ ▸ (apartLarge (by have := lt a ha; omega) (by have := lt b hb; omega) ne).map toLarge) hd

end Refine.SeedEngine.Batch.Proof.Wide
