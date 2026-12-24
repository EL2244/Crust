import Refine.SeedEngine.Proof.Honest.Curve
import Refine.SeedEngine.Proof.Draw.Pointed
/-! # Drawn points share the sum of the pieces -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.HonestDraw
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

theorem lies_inE {m : ℕ} (hm : Degree m) (a : ℕ) : Lies m (inE m a) := by
  unfold inE digits
  exact .sum fun i _ => (Lies.zeta hm).pow hm i
theorem lies_phi {m : ℕ} (hm : Degree m) {a : K} (ha : Lies m a) (U j : ℕ) : Lies m (phi (pointE m) a U j) := by
  have sub : ∀ {x y}, Lies m x → Lies m y → Lies m (x - y) := fun hx hy => by
    rw [CharTwo.sub_eq_add]; exact hx.add hy
  refine Finset.prod_induction _ _ (fun _ _ => Lies.mul hm) (.one hm) fun u _ => .mul hm (sub (lies_inE hm _) (lies_inE hm _)) ?_
  obtain ⟨c, hc, e⟩ := sub ha (lies_inE hm (u + 1))
  obtain ⟨d, hd, e'⟩ := Rings.inverse_inE hm hc
  exact ⟨d, hd, by rw [← e', e]; rfl⟩
theorem lies_slot {t : keys.Terms} (hm : Degree (degreeOf t)) (s : ℕ) : Lies (degreeOf t) (slotE t s) := by
  rw [slotE_eq]; exact lies_inE hm _

/-- The values of φ_U lie on a polynomial of degree |U| with the value 1 at a. -/
theorem phi_curve {R : Type} [CommRing R] (x : ℕ → R) (a : R) (S U d : ℕ) (hd : (members U).card ≤ d) (h : ∀ u ∈ members U, IsUnit (a - x u)) :
    OnCurve x a S d (fun j => phi x a U j) 1 :=
  ⟨SeedEngine.Interp.zeros x a (members U), (SeedEngine.Interp.natDegree_zeros ..).trans hd,
    by rw [SeedEngine.Interp.eval_zeros, SeedEngine.Interp.prod_self _ _ _ h],
    fun j _ => SeedEngine.Interp.eval_zeros ..⟩
theorem phi_mem {R : Type} [CommRing R] (x : ℕ → R) (a : R) {U j : ℕ} (h : j ∈ members U) : phi x a U j = 0 :=
  Finset.prod_eq_zero h (by rw [sub_self, zero_mul])

theorem sum_filter {R : Type} [AddCommMonoid R] (l : List ℕ) (p : ℕ → Bool) (g : ℕ → R) :
    ((l.filter p).map g).sum = (l.map fun U => if p U then g U else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]
theorem sets_without (n f j : ℕ) : sets n f (2 ^ j) = (sets n f 0).filter fun U => !U.testBit j := by
  rw [sets, sets, List.filter_filter]
  refine List.filter_congr fun U _ => ?_
  rw [Nat.and_two_pow]
  cases U.testBit j <;> simp

variable {t : keys.Terms} {setup : Bytes} {seed : ℕ → Bytes} {k : ℕ → keys.Keys} {R : Type}
/-- The sum of a holder runs over the sets of the family without it. -/
theorem overSets_eq [AddCommMonoid R] (A : Agree t setup seed k) {j : ℕ} (hj : j < t.n.val) (rid : Bytes) (G : Region) (g : ℕ → Bytes → R) :
    overSets (k j) rid G g = (((sets t.n.val t.f.val 0).filter (InFamily G.family)).map fun U =>
      if U.testBit j then 0 else g U (kappa (seed U) G.stream setup U rid)).sum := by
  obtain ⟨hk, e1, e2, e3⟩ := A.fit j hj
  have hs := A.seeds j hj
  have e : nats (k j).sets.val = (sets t.n.val t.f.val 0).filter fun U => !U.testBit j := by rw [hk.sets, e1, e2, sets_without]
  calc overSets (k j) rid G g
      = ((nats (k j).sets.val).map fun U => if InFamily G.family U then g U (kappa (seed U) G.stream setup U rid) else 0).sum := by
        rw [Draw.sum_map_range, nats_length, overSets, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi : i < (nats (k j).sets.val).length := by simpa using hi
        rw [hs, getElem!_pos (List.map seed _) _ (by simpa using hi), List.getElem_map, ← getElem!_pos (nats (k j).sets.val) i hi, e3]
    _ = _ := by
        rw [e, sum_filter, sum_filter]
        refine congrArg _ (List.map_congr_left fun U _ => ?_)
        by_cases c : InFamily G.family U <;> cases U.testBit j <;> simp [c]
/-- Points lie on a curve. -/
theorem over_curve [CommRing R] (A : Agree t setup seed k) (rid : Bytes) (G : Region) (x : ℕ → R) (a : R)
    (ha : ∀ u < t.n.val, IsUnit (a - x u)) {S : ℕ} (hS : S < 2 ^ t.n.val) (piece : Bytes → R) :
    OnCurve x a S t.f.val (fun j => overSets (k j) rid G fun U κ => phi x a U j * piece κ) (overAll t setup seed rid G piece) := by
  refine (OnCurve.list_sum ((sets t.n.val t.f.val 0).filter (InFamily G.family))
    (f := fun U j => phi x a U j * piece (kappa (seed U) G.stream setup U rid))
    (e := fun U => piece (kappa (seed U) G.stream setup U rid)) fun U hU => ?_).congr (fun j hj => ?_) rfl
  · have hU := mem_sets.1 (List.mem_filter.1 hU).1
    simpa using (phi_curve x a S U _ hU.2.1.le fun u hu => ha u (lt_of_member hU.1 hu)).mul_right _
  · rw [overSets_eq A (lt_of_member hS hj)]
    refine congrArg _ (List.map_congr_left fun U _ => ?_)
    split
    · rw [phi_mem x a (mem_members.2 ⟨(mem_members.1 hj).1, ‹_›⟩), zero_mul]
    · rfl
/-- A holder that knows the family holds all its sets. -/
theorem over_owned [AddCommMonoid R] (A : Agree t setup seed k) {j : ℕ} (hj : j < t.n.val) (rid : Bytes) (G : Region) (o : Owns G.family j)
    (piece : Bytes → R) : overSets (k j) rid G (fun _ κ => piece κ) = overAll t setup seed rid G piece := by
  rw [overSets_eq A hj, overAll]
  refine congrArg _ (List.map_congr_left fun U hU => if_neg ?_)
  have hU : InFamily G.family U := by simpa using (List.mem_filter.1 hU).2
  revert o hU
  cases G.family <;> simp only [Owns, InFamily]
  · exact False.elim
  · rintro rfl h; exact h.1
  · rintro h rfl; simp [h]

theorem getD_lanes {R : Type} [Zero R] (c : ℕ) (g : ℕ → R) (i : ℕ) : ((List.range c).map g).getD i 0 = if i < c then g i else 0 := by
  split <;> simp [List.getD_eq_getElem?_getD, *]
theorem lanes_curve [CommRing R] {x : ℕ → R} {a S d c} {y : ℕ → ℕ → R} {v : ℕ → R} (h : ∀ i, OnCurve x a S d (fun j => y j i) (v i)) (i : ℕ) :
    OnCurve x a S d (fun j => ((List.range c).map (y j)).getD i 0) (((List.range c).map v).getD i 0) := by
  simp only [getD_lanes]
  split
  exacts [h i, .zero ..]
theorem bit_sum {m : ℕ} (l : List K) (h : ∀ y ∈ l, ∃ b, y = bitK b) : ∃ a < 2 ^ 1, inE m a = l.sum := by
  suffices ∃ b, l.sum = bitK b by
    obtain ⟨b, e⟩ := this
    exact ⟨b.toNat, by cases b <;> simp, by cases b <;> simp [e, inE]⟩
  induction l with
  | nil => exact ⟨false, by simp⟩
  | cons a l ih =>
    obtain ⟨b, e⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨c, rfl⟩ := h a (by simp)
    exact ⟨c ^^ b, by rw [List.sum_cons, e, bitK_xor]⟩

section Builders
variable {P : Plan} {ring : Ring} {c s S d : ℕ} {Y : ℕ → Vec}
theorem shares_k {y : ℕ → ℕ → K} {v : ℕ → K} (hY : ∀ j ∈ members S, Y j = .k ((List.range c).map (y j)))
    (hr : ring = .K ∨ ring = .Bit ∧ (∀ i, ∃ a < 2 ^ 1, inE (deg P) a = v i) ∧ ∀ j ∈ members S, ∀ i, Lies (deg P) (y j i))
    (h : ∀ i, OnCurve (pointE (deg P)) (slotE P.terms s) S d (fun j => y j i) (v i)) : Shares P ring c s S d Y (.k ((List.range c).map v)) := by
  refine ⟨⟨by simp, hr.imp_right fun a => ⟨a.1, by simpa using fun i _ => a.2.1 i⟩⟩, fun j hj => ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [hY j hj]
    exact ⟨by simp, hr.imp_right fun a => ⟨a.1, by simpa [Lies] using fun i _ => a.2.2 j hj i⟩⟩
  · exact (lanes_curve h i).congr (fun j hj => by rw [hY j hj]; rfl) rfl
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [hY j hj]; rfl) rfl
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [hY j hj]; rfl) rfl
theorem shares_f {y : ℕ → ℕ → F} {v : ℕ → F} (hY : ∀ j ∈ members S, Y j = .f ((List.range c).map (y j)))
    (h : ∀ i, OnCurve (fun j => inF (pointQ j)) (inF (slotQ s)) S d (fun j => y j i) (v i)) : Shares P .F c s S d Y (.f ((List.range c).map v)) := by
  refine ⟨⟨by simp, rfl⟩, fun j hj => ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [hY j hj]
    exact ⟨by simp, rfl⟩
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [hY j hj]; rfl) rfl
  · exact (lanes_curve h i).congr (fun j hj => by rw [hY j hj]; rfl) rfl
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [hY j hj]; rfl) rfl
theorem shares_q {y : ℕ → ℕ → Fq} {v : ℕ → Fq} (hY : ∀ j ∈ members S, Y j = .q ((List.range c).map (y j)))
    (h : ∀ i, OnCurve pointQ (slotQ s) S d (fun j => y j i) (v i)) : Shares P .Residue c s S d Y (.q ((List.range c).map v)) := by
  refine ⟨⟨by simp, rfl⟩, fun j hj => ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [hY j hj]
    exact ⟨by simp, rfl⟩
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [hY j hj]; rfl) rfl
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [hY j hj]; rfl) rfl
  · exact (lanes_curve h i).congr (fun j hj => by rw [hY j hj]; rfl) rfl
end Builders

theorem pieceF_shift (f : ℕ → ℕ) (s a i : ℕ) : pieceF (fun i => f (s + i)) a i = pieceF f (s + a) i := by simp only [pieceF, Nat.add_assoc]
theorem _root_.Refine.SeedEngine.Batch.Proof.drawShares_holds : DrawShares := by
  intro aes P setup seed k u rid x hP A w hw r a ho hu
  obtain ⟨hr, -, -, hs, hn⟩ := hP.nodesF w hw
  simp only [ho] at hn
  have es : (node P w).slot = (region P r.val).slot := hn.2.2.2.1
  have eu := hn.2.2.2.2
  have hm := hP.degree
  have ft : ∀ j < P.terms.n.val, (k j).terms = P.terms ∧ (k j).me.val = j := fun j hj => ⟨(A.fit j hj).2.1, (A.fit j hj).2.2.1⟩
  refine ⟨fun S hS => ?_, fun j hj o => ?_⟩
  · have pts : ∀ j ∈ members S, (drawn aes P (k j) u rid (x j)).points w = total aes (k j) rid (region P r.val) (node P w) a.val
        (heldBits P w) id (phis P.terms (node P w).slot.val j) :=
      fun j hj => by simp only [drawn, drawnOn, ho, hu, if_true, (ft j (lt_of_member hS hj)).2, es]
    have cE := over_curve A rid (region P r.val) _ _ (fun u hu => slotE_apart hP.terms hs hu) hS
    have cQ := over_curve A rid (region P r.val) _ _ (fun u hu => slotQ_apart hP.terms hs hu) hS
    have cF := over_curve A rid (region P r.val) (fun j => inF (pointQ j)) (inF (slotQ (node P w).slot.val))
      (fun u hu => by simpa only [map_sub, toF_eq] using (slotQ_apart hP.terms hs hu).map toF) hS
    have lt : ∀ j ∈ members S, (k j).terms.long = P.terms.long := fun j hj => by rw [(ft j (lt_of_member hS hj)).1]
    rcases hr with e | e | e | e <;> simp only [pieceSum, e] <;> simp only [e, reduceCtorEq, or_self, if_false] at eu
    · refine shares_k (fun j hj => by rw [pts j hj]; simp only [total, e, lt j hj]; rfl) (.inr ⟨rfl, fun i => bit_sum _ fun y hy => ?_, fun j hj i => ?_⟩)
        fun i => cE _
      · obtain ⟨U, -, rfl⟩ := List.mem_map.1 hy
        exact ⟨_, if_pos rfl⟩
      · refine Lies.sum fun b _ => (lies_phi hm (lies_slot hm _) _ _).mul hm ?_
        rw [pieceK, if_pos rfl]
        exact .bit hm _
    · exact shares_q (fun j hj => by rw [pts j hj]; simp only [total, e, lt j hj, cellAt, eu, id, phis, Nat.add_assoc]; rfl) fun i => cQ _
    · exact shares_k (fun j hj => by rw [pts j hj]; simp only [total, e, lt j hj]; rfl) (.inl rfl) fun i => cE _
    · exact shares_f (fun j hj => by
        rw [pts j hj]; simp only [total, e, lt j hj, cellAt, eu, id, phis, pieceF_shift, ← Draw.pointed.1]; rfl) fun i => cF _
  · have : (drawn aes P (k j) u rid (x j)).values w = total aes (k j) rid (region P r.val) (node P w) a.val 0 id 1 := by
      simp only [drawn, drawnOn, ho, hu, (ft j hj).2, o, and_self, if_true]
    rw [this]
    rcases hr with e | e | e | e <;> simp only [e, reduceCtorEq, or_self, if_false] at eu <;>
      simp only [total, pieceSum, e, Pi.one_apply, one_mul, (ft j hj).1, ← toF_eq, map_one, over_owned A hj rid _ o, cellAt, eu, id,
        show (1 : Weights).k = 1 from rfl, show (1 : Weights).q = 1 from rfl, pieceF_shift, Nat.add_assoc]

end Refine.SeedEngine.Batch.Proof.HonestDraw
