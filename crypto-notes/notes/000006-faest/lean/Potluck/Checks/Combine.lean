import Potluck.Spec.Sanity
import Faest.Proof.GF
import Faest.Proof.TreeAnc
/-! The algebra of the two rounds. -/
namespace Faest.Checks
open Ctx Group
open GF (sumOver)
variable {G : Group} {m : Nat} {ι κ : Type}

theorem vgetD {α : Type} {n : Nat} (v : Vector α n) {j : Nat} (h : j < n) (d : α) : v.getD j d = v[j] := by
  simp [Vector.getD, h]

theorem add_twice (a b : GF m) : a + b + b = a := by rw [GF.add_assoc, GF.add_self, GF.add_zero]

theorem total_cons (a l) (f : ι → GF m) : total (a :: l) f = f a + total l f := rfl

theorem total_add (l : List ι) (f g : ι → GF m) : total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => exact (GF.add_zero _).symm
  | cons a l ih => simp only [total_cons, ih]; grind

theorem total_mul (l : List ι) (c : GF m) (f : ι → GF m) : total l (fun i => c * f i) = c * total l f := by
  induction l with
  | nil => exact (GF.mul_zero _).symm
  | cons a l ih => simp only [total_cons, ih, GF.mul_add]

theorem total_congr {l : List ι} {f g : ι → GF m} (h : ∀ i ∈ l, f i = g i) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total_cons, total_cons, h a (by simp), ih fun i hi => h i (by simp [hi])]

theorem total_map (l : List ι) (g : ι → κ) (f : κ → GF m) : total (l.map g) f = total l fun i => f (g i) :=
  List.foldr_map

theorem total_zip (l : List ι) (g : ι → κ) (f : ι × κ → GF m) :
    total (l.zip (l.map g)) f = total l fun i => f (i, g i) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f (a, g a) + ·) ih

theorem total_filter (l : List ι) (p : ι → Bool) (f : ι → GF m) :
    total (l.filter p) f = total l fun i => if p i then f i else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons, total_cons]; split <;> simp only [total_cons, ih, GF.zero_add]

/-- Pairwise masks cancel. -/
theorem total_symm (l : List ι) {g : ι → ι → GF m} (hs : ∀ i j, g i j = g j i) (h0 : ∀ i, g i i = 0) :
    total l (fun i => total l (g i)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total_cons]
    rw [total_add, ih, h0, GF.zero_add, GF.add_zero, total_congr fun i _ => hs a i, GF.add_self]

/-- Lagrange interpolation from `t` or more shares. -/
def Interp (G : Group) : Prop := ∀ {m} (x : Vector G.K m) r (l : List G.Party), l.Nodup → G.t ≤ l.length →
  ∀ c (hc : c < m), total l (fun i => G.weight l i * (G.shareOf x r i)[c]) = x[c]

theorem interpolate_eq (hI : Interp G) (x r) {v : Vector G.Party G.t} (hv : v.toList.Nodup) :
    G.interpolate v (fun p => G.shareOf x r v[p]) = x := Vector.ext fun c hc => by
  have e : v.toList = (List.finRange G.t).map fun p => v[p] := List.ext_getElem (by simp) (by simp)
  have e' (f : G.Party → G.K) : total v.toList f = sumOver fun p : G.Slot => f v[p] := by rw [e, total_map]; rfl
  rw [← hI x r _ hv (by simp) c hc, e', interpolate, Vector.getElem_ofFn]; rfl

theorem entry_map {sid : G.Sid} (f : G.Party → Vector G.K m) {i} (h : i ∈ sid.signers) :
    entry sid (sid.signers.map f) i = f i := by
  unfold entry
  generalize sid.signers = l at h
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.idxOf_cons]
    by_cases e : a = i
    · simp [e]
    · rw [show (a == i) = false by simpa using e]
      exact ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))

theorem plus_get (x y : Vector G.K m) {j} (h : j < m) : (G.plus x y)[j] = x[j] + y[j] := Vector.getElem_zipWith h

/-- A coordinate of `eval` is a linear form in three coordinates of the ticket. -/
theorem eval_form (mu : G.C.Mu) {j} (hj : j < 7 + G.n) : ∃ u v : G.K, ∀ T : G.Ticket,
    (G.eval T mu)[j] = T[j]'(by omega) + (u * T[j + G.n]'(by omega) + v * T[j + G.n + G.n]'(by omega)) := by
  by_cases h : j < 7
  · exact ⟨0, 0, fun T => by simp only [Group.eval, Vector.getElem_ofFn, h, ite_true, GF.zero_mul, GF.add_zero]⟩
  · exact ⟨G.C.mu0 mu, G.C.mu1 mu, fun T => by simp only [Group.eval, Vector.getElem_ofFn, h, ite_false]⟩

theorem round1_get (c : G.Coins) (i Q mu) (ms : List G.Word) {j} (hj : j < 7 + G.n) :
    (G.round1 c i Q mu ms)[j] = total ms (·[j]) + G.weight (G.members Q) i * (G.eval c.s mu)[j] := by
  unfold Group.round1
  induction ms with
  | nil => rw [List.foldr_nil, Vector.getElem_map]; exact (GF.zero_add _).symm
  | cons w ms ih => rw [List.foldr_cons, plus_get, ih, total_cons, GF.add_assoc]

theorem members_nodup (Q : G.Quorum) : (G.members Q).Nodup := (List.nodup_finRange _).filter _

theorem combine1_eq (hI : Interp G) {sid Q} (hQ : G.isQuorum sid Q = true) (pre : G.C.Presig)
    (coins : Vector G.Coins G.n) (rs rk mu) {M : G.Party → G.Party → G.Word} (hM : ∀ i j, M i j = M j i)
    {j : Nat} (hj : j < 7 + G.n) :
    combine1 G sid (G.blob sid pre coins rs rk) mu (G.members Q) ((G.members Q).map fun i =>
        some (G.round1 coins[i] i Q mu (((G.members Q).filter (· ≠ i)).map (M i)))) j =
      (G.eval (G.ticket pre.a coins) mu)[j] := by
  simp only [isQuorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hQ
  obtain ⟨u, v, hf⟩ := eval_form (G := G) mu hj
  have alg (z w a b c a' b' c' : G.K) :
      z + w * (a' + (u * b' + v * c')) + w * (a + a' + (u * (b + b') + v * (c + c'))) =
        z + (w * a + (u * (w * b) + v * (w * c))) := by
    rw [← add_twice (z + (w * a + _)) (w * (a' + (u * b' + v * c')))]; clear hf hQ hM; grind
  have hi := hI (G.ticket pre.a coins) rs _ (members_nodup Q) hQ.1
  rw [combine1, total_zip, hf, ← hi j, ← hi (j + G.n), ← hi (j + G.n + G.n), ← total_mul, ← total_mul,
    ← total_add, ← total_add]
  refine Eq.trans ?_ (GF.zero_add _)
  conv => rhs; rw [← total_symm (G.members Q) (g := fun i o => if decide (o ≠ i) then (M i o)[j] else 0)
    (fun i o => by simp only [hM i o, ne_comm (a := o)]) (by simp), ← total_add]
  refine total_congr fun i h => ?_
  simp only [Option.getD_some, vgetD _ hj, round1_get, total_map, total_filter, blob, entry_map _ (hQ.2 i h), hf,
    plus_get]
  exact alg ..

theorem ticket_a (a) (coins : Vector G.Coins G.n) (mu) {j} (hj : j < 7) :
    (G.eval (G.ticket a coins) mu)[j]'(by omega) = a[j] := by
  simp only [Group.eval, Vector.getElem_ofFn, hj, ite_true, GF.add_zero, ticket]
  rw [Vector.getElem_append_left (by omega), Vector.getElem_append_left (by omega), Vector.getElem_append_left hj]

theorem ticket_mac (a) (coins : Vector G.Coins G.n) (mu) (i : G.Party) :
    (G.eval (G.ticket a coins) mu)[7 + i.val] = G.mac coins[i] a mu := by
  have := i.isLt
  have e0 : (G.ticket a coins)[7 + i.val] = G.mac coins[i] a 0 := by
    unfold ticket
    rw [Vector.getElem_append_left (by omega), Vector.getElem_append_left (by omega),
      Vector.getElem_append_right _ (by omega)]
    simp
  have e1 : (G.ticket a coins)[7 + i.val + G.n] = coins[i].δ[7] := by
    unfold ticket
    rw [Vector.getElem_append_left (by omega), Vector.getElem_append_right _ (by omega)]
    simp [show 7 + i.val + G.n - (7 + G.n) = i.val by omega]
  have e2 : (G.ticket a coins)[7 + i.val + G.n + G.n] = coins[i].δ[8] := by
    unfold ticket
    rw [Vector.getElem_append_right _ (by omega)]
    simp [show 7 + i.val + G.n + G.n - (7 + G.n + G.n) = i.val by omega]
  have z0 : G.C.mu0 0 = 0 := GF.ext (by simp [mu0])
  have z1 : G.C.mu1 0 = 0 := GF.ext (by simp [mu1])
  simp only [Group.eval, Vector.getElem_ofFn, ite_eq_right (show ¬7 + i.val < 7 by omega), e0, e1, e2, mac, z0, z1,
    GF.mul_zero, GF.add_zero, GF.add_assoc, GF.mul_comm (G.C.mu0 mu), GF.mul_comm (G.C.mu1 mu)]

theorem combine2_eq (hI : Interp G) {sid : G.Sid} {R : List G.Party}
    (hR : R.Nodup ∧ G.t ≤ R.length ∧ ∀ i ∈ R, i ∈ sid.signers) (pre : G.C.Presig)
    (coins : Vector G.Coins G.n) (rs rk ch3 c) :
    combine2 G sid (G.blob sid pre coins rs rk) ch3 R (R.map fun i => .pads c (G.select coins[i].pad ch3))
      = (G.C.revealed (ch3.setWidth _)).map fun α => pre.keys.getD α 0 := by
  unfold combine2
  refine List.ext_getElem (by simp) fun j _ h => ?_
  rw [List.length_map] at h
  obtain ⟨h0, h1, -⟩ := (mem_revealed _ _).1 (List.getElem_mem h)
  have hj : (G.C.revealed (ch3.setWidth _))[j] - 1 < 2 * G.C.P.L - 2 := by omega
  have sel (v : G.Nodes) : (G.select v ch3).getD j 0 = v[(G.C.revealed (ch3.setWidth _))[j] - 1] := by
    rw [← vgetD v hj 0]; simp [select, h]
  rw [List.getElem_map, List.getElem_map, List.getElem_range, total_zip,
    (total_congr fun i hi => ?_).trans (hI (G.nodesOf pre) rk R hR.1 hR.2.1 _ hj)]
  · simp only [nodesOf, Vector.getElem_ofFn, Nat.sub_add_cancel h0]
  · simp only [padsOf, sel, blob, entry_map _ (hR.2.2 i hi), plus_get, add_twice]

theorem plansExist : PlansExist := fun G h => by
  have hm : G.members (.replicate _ true) = List.finRange G.n := by simp [members]
  refine ⟨⟨⟨[], Vector.ofFn (Fin.castLE h), List.finRange G.n⟩, .replicate _ true, List.finRange G.n⟩,
    ?_, by simp [isQuorum, hm, h], List.nodup_finRange _, by simpa using h, fun _ hi => hi⟩
  refine decide_eq_true ⟨List.pairwise_iff_getElem.2 fun i j _ _ hij => ?_, List.nodup_finRange _, by simpa using h⟩
  simp [Fin.ext_iff]; omega

end Faest.Checks
