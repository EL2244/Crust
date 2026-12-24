import Moulin.IdealSigner.Proof.Strong.Base
import Moulin.IdealSigner.Proof.Released.Commit
/-! # The drawn values and the values of the hash, exchanged -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Released (balls picked)
open scoped ENNReal

abbrev Values := Fin 16 → Out
variable (H : Bytes → Out)
def Passes (y : Out) : Prop := Filter (sampleInBall (H (take 48 y)))
def first (o : Values) : Option (Fin 16) := firstPassing (balls H o)
variable {H} {o : Values} {l : Fin 16}
theorem first_some : first H o = some l ↔ Passes H (o l) ∧ ∀ j < l, ¬ Passes H (o j) := by
  rw [first, firstPassing, List.find?_eq_some_iff_getElem, decide_eq_true_iff]
  refine and_congr Iff.rfl ⟨fun ⟨i, h, e, r⟩ j hj c => ?_, fun r => ⟨l, by simp, by simp, fun j hj => ?_⟩⟩
  · have e' : i = l.val := by simpa [Fin.ext_iff] using e
    have := r j (e' ▸ hj)
    simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this c
  · have : ¬ Filter (balls H o ⟨j, hj.trans l.2⟩) := r ⟨j, hj.trans l.2⟩ hj
    simpa using this
theorem first_none : first H o = none ↔ ∀ j, ¬ Passes H (o j) := by
  simp only [first, firstPassing, List.find?_eq_none, List.mem_finRange, true_imp_iff, decide_eq_true_iff]; rfl
attribute [irreducible] first
variable (H) in
/-- From the drawn values and those of the hash to the values that show and those that are left over. -/
def swap (s : Bool) (x : Values × Values) : Values × Values := match first H x.1 with
  | none => x
  | some l => if s then (fun j => if j ≤ l then x.1 j else x.2 j, fun j => if j ≤ l then x.2 j else x.1 j) else match first H x.2 with
    | some l' => (update x.2 l' (x.1 l), update x.1 l (x.2 l'))
    | none => (fun j => if l ≤ j then x.1 j else x.2 j, fun j => if l ≤ j then x.2 j else x.1 j)
theorem first_update {a b : Values} {l l'} (h : first H a = some l) (h' : first H b = some l') : first H (update b l' (a l)) = some l' :=
  first_some.2 ⟨by rw [update_self]; exact (first_some.1 h).1, fun j hj => by rw [update_of_ne hj.ne]; exact (first_some.1 h').2 j hj⟩
variable (s : Bool) (x : Values × Values)
theorem swap_facts : first H (swap H s x).1 = (first H x.1).map (fun l => rank s l (first H x.2)) ∧
    (∀ l, first H x.1 = some l → (swap H s x).1 (rank s l (first H x.2)) = x.1 l) ∧
    (∀ j, (swap H s x).1 j = (writes s x.1 (first H x.1) (first H x.2) j).getD (x.2 j)) ∧ swap H s (swap H s x) = x := by
  obtain ⟨a, b⟩ := x
  rcases h : first H a with _ | l
  · have e : swap H s (a, b) = (a, b) := by simp only [swap, h]
    simp only [e, h, writes]; exact ⟨rfl, nofun, fun _ => rfl, trivial⟩
  obtain ⟨p, q⟩ := first_some.1 h
  cases s
  · rcases h' : first H b with _ | l'
    · have e : swap H false (a, b) = (fun j => if l ≤ j then a j else b j, fun j => if l ≤ j then b j else a j) := by simp [swap, h, h']
      have n := first_none.1 h'
      have f : first H (fun j => if l ≤ j then a j else b j) = some l :=
        first_some.2 ⟨by simpa using p, fun j hj => by simpa only [if_neg hj.not_ge] using n j⟩
      have f' : first H (fun j => if l ≤ j then b j else a j) = none := first_none.2 fun j => by
        split_ifs with c; exacts [n j, q j (not_le.1 c)]
      refine ⟨by simp [e, f, rank], by simp [e, rank], fun j => by simp only [e, writes]; split_ifs <;> simp_all, ?_⟩
      rw [e]; simp only [swap, f, f', Bool.false_eq_true, if_false]
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> dsimp only <;> split_ifs <;> rfl
    · have e : swap H false (a, b) = (update b l' (a l), update a l (b l')) := by simp [swap, h, h']
      refine ⟨by simp [e, first_update h h', rank], by simp [e, rank], fun j => ?_, ?_⟩
      · by_cases c : j = l' <;> simp [e, writes, c]
      · rw [e]; simp [swap, first_update h h', first_update h' h]
  · have e : swap H true (a, b) = (fun j => if j ≤ l then a j else b j, fun j => if j ≤ l then b j else a j) := by simp [swap, h]
    have f : first H (fun j => if j ≤ l then a j else b j) = some l :=
      first_some.2 ⟨by simpa using p, fun j hj => by simpa only [if_pos hj.le] using q j hj⟩
    refine ⟨by simp [e, f, rank], by simp [e, rank], fun j => by simp only [e, writes]; split_ifs <;> simp_all, ?_⟩
    rw [e]; simp only [swap, f, if_true]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> dsimp only <;> split_ifs <;> rfl
theorem mean_swap (G : Values × Values → ℝ≥0∞) : mean (unif _) (fun x => G (swap H s x)) = mean (unif _) G :=
  mean_unif_equiv (Involutive.toPerm _ fun x => (swap_facts s x).2.2.2) G
variable (H) in
/-- The values written, given the values o that show, the coin and the values u left over. -/
def marks (s : Bool) (o u : Values) : Fin 16 → Option Out :=
  writes s (swap H s (o, u)).1 (first H (swap H s (o, u)).1) (first H (swap H s (o, u)).2)
/-- One side of the coin spares each point but the pick's. -/
theorem spared {j} (h : first H o = some l) (n : j ≠ l) : ∃ s, ∀ u, marks H s o u j = none := by
  have key (s u) := (swap_facts (H := H) s (swap H s (o, u))).1
  simp only [(swap_facts _ _).2.2.2, h] at key
  rcases n.lt_or_gt with c | c
  · refine ⟨false, fun u => ?_⟩
    obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 (key false u).symm
    rw [marks, hm]
    revert e; cases first H (swap H false (o, u)).2 <;> simp only [rank, writes, Bool.false_eq_true, if_false, Option.getD] <;> rintro rfl
    exacts [if_neg c.not_ge, if_neg n]
  · refine ⟨true, fun u => ?_⟩
    obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 (key true u).symm
    rw [marks, hm]
    obtain rfl : m = l := e
    exact if_neg c.not_ge
theorem marks_value (s) (o u : Values) (j) : o j = (marks H s o u j).getD ((swap H s (o, u)).2 j) := by
  have := (swap_facts (H := H) s (swap H s (o, u))).2.2.1 j
  rwa [(swap_facts _ _).2.2.2] at this

/-! ## Tables -/
theorem put_off {T : Table} {x : Fin 16 → Bytes} {y} (h : ∀ j, x j ≠ y) (o) : put T x o y = T y := by
  unfold put; generalize List.finRange 16 = L
  induction L generalizing T with
  | nil => rfl
  | cons a L ih => rw [List.foldl_cons, ih]; cases o a; exacts [rfl, update_of_ne (h a).symm ..]
theorem put_at {T : Table} {x : Fin 16 → Bytes} (inj : Injective x) (o j) : put T x o (x j) = (o j).or (T (x j)) := by
  have (L : List (Fin 16)) (k : L.Nodup) (T : Table) : L.foldl (fun T j => (o j).elim T fun v => update T (x j) (some v)) T (x j) =
      if j ∈ L then (o j).or (T (x j)) else T (x j) := by
    induction L generalizing T with
    | nil => rfl
    | cons a L ih =>
      have k' := List.nodup_cons.1 k
      rw [List.foldl_cons, ih k'.2]
      by_cases e : j = a
      · subst e; rw [if_neg k'.1, if_pos List.mem_cons_self]; cases o j; exacts [rfl, update_self ..]
      · have : ((o a).elim T fun v => update T (x a) (some v)) (x j) = T (x j) := by
          cases o a; exacts [rfl, update_of_ne (fun c => e (inj c)) ..]
        simp only [this, List.mem_cons, e, false_or]
  exact (this _ (List.nodup_finRange 16) T).trans (if_pos (List.mem_finRange j))
/-- The first 48 bytes of 16 uniform values miss a small set. -/
theorem values_rare (S : Set Bytes) (n : ℕ) (h : S.encard ≤ n) :
    mean (unif Values) (fun o => ind (∃ j, take 48 (o j) ∈ S)) ≤ 16 * (n / 2 ^ (8 * 48)) := by
  have one := mean_take_set 48 (by norm_num) S n h
  generalize (n / 2 ^ (8 * 48) : ℝ≥0∞) = b at one ⊢
  have each (j : Fin 16) : mean (unif Values) (fun o => ind (take 48 (o j) ∈ S)) ≤ b := by
    rw [unif_pi, mean_each_update _ j]; simpa only [update_self, mean_const] using one
  have all (s : Finset (Fin 16)) : mean (unif Values) (fun o => ind (∃ j ∈ s, take 48 (o j) ∈ S)) ≤ s.card * b := by
    have := (mean_ind_exists_le s (unif Values) fun j o => take 48 (o j) ∈ S).trans (Finset.sum_le_card_nsmul s _ b fun j _ => each j)
    rwa [nsmul_eq_mul] at this
  have := all Finset.univ
  simpa only [Finset.mem_univ, true_and, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using this
end Moulin.IdealSigner.Strong
