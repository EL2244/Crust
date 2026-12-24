import Refine.SeedEngineFirm.Statement.Fit
import Refine.SeedEngine.Proof.Plan.Facts
import Refine.SeedEngine.Proof.ImageWeights
import SeedEngine.Proof.SharingTools
/-! # Curves through points with unit differences, and sets of holders -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Finset Polynomial Classical
open _root_.SeedEngine (Interp.through Interp.eval_through Interp.natDegree_through Interp.eval_through_node Interp.eval_eq Interp.ext)
variable {R A : Type} [CommRing R] [CommRing A] {x : ℕ → R} {f : ℕ} {S S' P : Finset ℕ} {y y' : ℕ → R}

def Apart (x : ℕ → R) (S : Finset ℕ) : Prop := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (x i - x j)
/-- The values y on S lie on a polynomial of degree f. -/
def Curve (x : ℕ → R) (f : ℕ) (S : Finset ℕ) (y : ℕ → R) : Prop := ∃ g : R[X], g.natDegree ≤ f ∧ ∀ l ∈ S, g.eval (x l) = y l
/-- The weight of j over P at z, and the value at z of the polynomial through the values on P. -/
def share (x : ℕ → R) (P : Finset ℕ) (z : R) (j : ℕ) : R := ∏ l ∈ P.erase j, (z - x l) * Ring.inverse (x j - x l)
def lagr (x : ℕ → R) (P : Finset ℕ) (z : R) (y : ℕ → R) : R := ∑ j ∈ P, share x P z j * y j
/-- P holds f + 1 members of S, or all if there are fewer. -/
def Panel (f : ℕ) (P S : Finset ℕ) : Prop := P ⊆ S ∧ #P ≤ f + 1 ∧ (#P = f + 1 ∨ P = S)

theorem Apart.mono (h : Apart x S) (hs : P ⊆ S) : Apart x P := fun i hi j hj => h i (hs hi) j (hs hj)
theorem Apart.map (h : Apart x S) (ι : R →+* A) {a : ℕ → A} (e : ∀ l, ι (x l) = a l) : Apart a S :=
  fun i hi j hj ne => by rw [← e, ← e, ← map_sub]; exact (h i hi j hj ne).map ι
theorem Curve.mono (h : Curve x f S y) (hs : P ⊆ S) : Curve x f P y := let ⟨g, a, b⟩ := h; ⟨g, a, fun l hl => b l (hs hl)⟩
theorem Curve.congr (h : Curve x f S y) (e : ∀ l ∈ S, y l = y' l) : Curve x f S y' := let ⟨g, a, b⟩ := h; ⟨g, a, fun l hl => (b l hl).trans (e l hl)⟩
theorem curve_congr (e : ∀ l ∈ S, y l = y' l) : Curve x f S y ↔ Curve x f S y' := ⟨(·.congr e), (·.congr fun l hl => (e l hl).symm)⟩
theorem Curve.sub (h : Curve x f S y) (h' : Curve x f S y') : Curve x f S fun l => y l - y' l :=
  let ⟨g, a, b⟩ := h; let ⟨g', a', b'⟩ := h'
  ⟨g - g', (natDegree_sub_le _ _).trans (max_le a a'), fun l hl => by rw [eval_sub, b l hl, b' l hl]⟩
theorem lagr_congr (z : R) (e : ∀ l ∈ P, y l = y' l) : lagr x P z y = lagr x P z y' := sum_congr rfl fun l hl => by rw [e l hl]
theorem lagr_node (ha : Apart x P) {j : ℕ} (hj : j ∈ P) : lagr x P (x j) y = y j :=
  (Interp.eval_through x P y _).symm.trans (Interp.eval_through_node x P ha y hj)
theorem curve_lagr (hc : #P ≤ f + 1) : Curve x f S fun j => lagr x P (x j) y :=
  ⟨Interp.through x P y, (Interp.natDegree_through x P y).trans (by omega), fun _ _ => Interp.eval_through x P y _⟩
theorem lagr_eval (ha : Apart x P) {g : R[X]} (hg : g.natDegree < #P) (e : ∀ l ∈ P, g.eval (x l) = y l) (z : R) : lagr x P z y = g.eval z :=
  (lagr_congr z fun l hl => (e l hl).symm).trans (Interp.eval_eq x P ha g hg z).symm
theorem curve_iff (ha : Apart x S) (hP : Panel f P S) : Curve x f S y ↔ ∀ j ∈ S, lagr x P (x j) y = y j := by
  refine ⟨fun ⟨g, a, b⟩ j hj => ?_, fun h => (curve_lagr hP.2.1).congr h⟩
  rcases hP.2.2 with c | rfl
  · rw [lagr_eval (ha.mono hP.1) (g := g) (by omega) fun l hl => b l (hP.1 hl), b j hj]
  · exact lagr_node ha hj
theorem exists_panel (f : ℕ) (S : Finset ℕ) : ∃ P, Panel f P S := by
  by_cases c : f + 1 ≤ #S
  · obtain ⟨P, a, b⟩ := exists_subset_card_eq c
    exact ⟨P, a, b.le, .inl b⟩
  · exact ⟨S, subset_rfl, by omega, .inr rfl⟩
theorem Curve.union (h : Curve x f S y) (h' : Curve x f S' y) (ha : Apart x S) (hc : f < #(S ∩ S')) : Curve x f (S ∪ S') y := by
  obtain ⟨g, a, b⟩ := h
  obtain ⟨g', a', b'⟩ := h'
  obtain rfl := Interp.ext x (S ∩ S') (ha.mono inter_subset_left) g g' (by omega) (by omega) fun l hl => by
    rw [b l (mem_inter.1 hl).1, b' l (mem_inter.1 hl).2]
  exact ⟨g, a, fun l hl => (mem_union.1 hl).elim (b l) (b' l)⟩

/-! ## Maps of rings -/
theorem map_share (ι : R →+* A) {a : ℕ → A} (e : ∀ l, ι (x l) = a l) (ha : Apart x P) (z : R) {j : ℕ} (hj : j ∈ P) :
    ι (share x P z j) = share a P (ι z) j := by
  rw [share, share, map_prod]
  exact prod_congr rfl fun l hl => by
    rw [map_mul, map_unit_inverse ι (ha j hj l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm), map_sub, map_sub, e, e]
theorem map_lagr (ι : R →+* A) {a : ℕ → A} (e : ∀ l, ι (x l) = a l) (ha : Apart x P) (z : R) :
    ι (lagr x P z y) = lagr a P (ι z) fun l => ι (y l) := by
  rw [lagr, map_sum]
  exact sum_congr rfl fun j hj => by rw [map_mul, map_share ι e ha z hj]
/-- The element with the coefficients c on the powers of z. -/
def joinOn (ι : R →+* A) (z : A) (D : ℕ) (c : ℕ → R) : A := ∑ i ∈ range D, ι (c i) * z ^ i
theorem joinOn_sum (ι : R →+* A) (z : A) (D : ℕ) (w : ℕ → R) (v : ℕ → ℕ → R) :
    ∑ j ∈ P, ι (w j) * joinOn ι z D (v j) = joinOn ι z D fun c => ∑ j ∈ P, w j * v j c := by
  simp only [joinOn, map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem joinOn_inj {ι : R →+* A} {z : A} {D : ℕ} (free : ∀ c, joinOn ι z D c = 0 → ∀ i < D, c i = 0) {u v : ℕ → R}
    (e : joinOn ι z D u = joinOn ι z D v) : ∀ i < D, u i = v i := fun i hi => sub_eq_zero.1 <| free (fun i => u i - v i) (by
      rw [← sub_eq_zero] at e
      rw [← e, joinOn, joinOn, joinOn, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by rw [map_sub, sub_mul]) i hi
/-- Elements lie on a curve exactly if their coefficients do. -/
theorem curve_join {ι : R →+* A} {z : A} {D : ℕ} (free : ∀ c, joinOn ι z D c = 0 → ∀ i < D, c i = 0) (ha : Apart x S) (v : ℕ → ℕ → R) :
    Curve (fun l => ι (x l)) f S (fun l => joinOn ι z D (v l)) ↔ ∀ c < D, Curve x f S (v · c) := by
  obtain ⟨P, hP⟩ := exists_panel f S
  have e (j : ℕ) : lagr (fun l => ι (x l)) P (ι (x j)) (fun l => joinOn ι z D (v l)) = joinOn ι z D fun c => lagr x P (x j) (v · c) := by
    rw [lagr, sum_congr rfl fun l hl => by rw [← map_share ι (fun _ => rfl) (ha.mono hP.1) _ hl], joinOn_sum]; rfl
  simp only [curve_iff (ha.map ι fun _ => rfl) hP, curve_iff ha hP, e]
  exact ⟨fun h c hc j hj => joinOn_inj free (h j hj) c hc, fun h j hj => sum_congr rfl fun c hc => by simp only [h c (mem_range.1 hc) j hj]⟩

/-- Differences from a curve that are multiples of c. Their quotients under ρ fit where the values fit, and not on all of T. -/
theorem level_fits (ρ : R →+* A) {a : ℕ → A} (e : ∀ l, ρ (x l) = a l) {T : Finset ℕ} (ha : Apart x T) (hP : P ⊆ T) (hc : #P = f + 1) {c : R}
    (ker : ∀ z, c * z = 0 → ρ z = 0) {q : ℕ → R} (hq : ∀ l ∈ T, y l - lagr x P (x l) y = c * q l) :
    ((∃ l ∈ T, ρ (q l) ≠ 0) → ¬ Curve a f T fun l => ρ (q l)) ∧ ∀ S ⊆ T, Curve x f S y → Curve a f S fun l => ρ (q l) := by
  refine ⟨fun ⟨l, hl, ne⟩ h => ne ?_, fun S hS h => ?_⟩
  · rw [← (curve_iff (ha.map ρ e) ⟨hP, hc.le, .inl hc⟩).1 h l hl]
    refine sum_eq_zero fun j hj => ?_
    simp only [ker (q j) (by rw [← hq j (hP hj), lagr_node (ha.mono hP) hj, sub_self]), mul_zero]
  · obtain ⟨Q, hQ⟩ := exists_panel f S
    have h1 := (curve_iff (ha.mono hS) hQ).1 ((h.sub (curve_lagr (P := P) (y := y) hc.le)).congr fun l hl => hq l (hS hl))
    refine (curve_iff ((ha.mono hS).map ρ e) hQ).2 fun j hj => ?_
    rw [← e, ← map_lagr ρ e ((ha.mono hS).mono hQ.1), ← sub_eq_zero, ← map_sub]
    refine ker _ ?_
    rw [mul_sub, ← h1 j hj, lagr, lagr, mul_sum, sub_eq_zero]
    exact sum_congr rfl fun _ _ => by ring

/-! ## Sets as numbers -/
theorem members_inj {U V : ℕ} (hU : U < 2 ^ 32) (hV : V < 2 ^ 32) (e : members U = members V) : U = V :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases c : i < 32
    · have := Finset.ext_iff.1 e i
      simp only [mem_members, c, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · have k : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (hU.trans_le k), Nat.testBit_lt_two_pow (hV.trans_le k)]
theorem members_and (U V : ℕ) : members (U &&& V) = members U ∩ members V := by ext i; simp [mem_members]; tauto
theorem members_or (U V : ℕ) : members (U ||| V) = members U ∪ members V := by ext i; simp [mem_members]; tauto
theorem members_pow {j : ℕ} (h : j < 32) : members (2 ^ j) = {j} := by ext i; simp [mem_members, Nat.testBit_two_pow]; omega
theorem members_zero : members 0 = ∅ := by simp [members]
theorem inside_iff {U V : ℕ} (hU : U < 2 ^ 32) : U &&& V = U ↔ members U ⊆ members V :=
  ⟨fun e => by rw [← e, members_and]; exact inter_subset_right,
    fun h => members_inj (Nat.and_le_left.trans_lt hU) hU (by rw [members_and, inter_eq_left.2 h])⟩
theorem members_lt {U n l : ℕ} (hU : U < 2 ^ n) (hl : l ∈ members U) : l < n :=
  (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit (mem_members.1 hl).2).trans_lt hU)
theorem members_range {U n : ℕ} (hU : U < 2 ^ n) : members U ⊆ range n := fun _ hl => mem_range.2 (members_lt hU hl)
theorem lt_of_members {U n : ℕ} (hU : U < 2 ^ 32) (h : members U ⊆ range n) : U < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_contra c
    have c : U.testBit i = true := by simpa using c
    have := mem_range.1 (h (mem_members.2 ⟨(Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit c).trans_lt hU), c⟩))
    omega
theorem mem_listed' {U j : ℕ} : j ∈ listed U ↔ j ∈ members U := by rw [mem_listed, mem_members]
theorem listed_filter {U V : ℕ} (h : members U ⊆ members V) : (listed V).filter U.testBit = listed U := by
  rw [listed, listed, List.filter_filter]
  refine List.filter_congr fun i hi => Bool.eq_iff_iff.2 ?_
  have := @h i
  simp only [mem_members, List.mem_range.1 hi, true_and] at this
  simp only [Bool.and_eq_true]
  tauto
theorem sum_listed {M : Type} [AddCommMonoid M] (U : ℕ) (g : ℕ → M) : ((listed U).map g).sum = ∑ j ∈ members U, g j := by
  rw [← listed_toFinset, List.sum_toFinset _ (listed_nodup U)]
theorem first_panel (U f : ℕ) : Panel f ((listed U).take (f + 1)).toFinset (members U) := by
  have c : #((listed U).take (f + 1)).toFinset = min (f + 1) #(members U) := by
    rw [List.toFinset_card_of_nodup ((listed_nodup U).sublist (List.take_sublist ..)), List.length_take, listed_length]
  refine ⟨fun l hl => mem_listed'.1 (List.mem_of_mem_take (List.mem_toFinset.1 hl)), by omega, ?_⟩
  by_cases k : f + 1 ≤ #(members U)
  · exact .inl (by omega)
  · exact .inr (by rw [List.take_of_length_le (by rw [listed_length]; omega), listed_toFinset])
/-- A choice for each member of a list with no repeats. -/
theorem choose_along {α β : Type} [Inhabited β] {Q : α → ℕ → β → Prop} {d : List α} {L : List ℕ} (hL : L.Nodup)
    (h : List.Forall₂ (fun a l => ∃ u, Q a l u) d L) : ∃ v : ℕ → β, List.Forall₂ (fun a l => Q a l (v l)) d L := by
  induction h with
  | nil => exact ⟨default, .nil⟩
  | @cons a l d L h _ ih =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := ih hL.of_cons
    refine ⟨Function.update v l u, .cons (by simpa using hu) ?_⟩
    refine (List.forall₂_and_left (p := fun _ => True) _ _).1 ?_ |>.2
    rw [List.forall₂_iff_zip] at hv ⊢
    refine ⟨hv.1, fun {a b} m => ⟨trivial, ?_⟩⟩
    rw [Function.update_of_ne fun c : b = l => (List.nodup_cons.1 hL).1 (c ▸ (List.of_mem_zip m).2)]
    exact hv.2 m

end Refine.SeedEngineFirm.Proof.Fit
