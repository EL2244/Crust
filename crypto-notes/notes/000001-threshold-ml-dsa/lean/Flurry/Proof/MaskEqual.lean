import Flurry.Proof.MaskClaims
import Flurry.Proof.MaskBase
import Flurry.Proof.LineProof
import Common.Laws
import Common.Prog
import Common.Oracle
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.Move
/-! # Proof of Masks.Equal -/
noncomputable section
open Common
namespace Flurry.Masks
open Classical Finset Function
variable {n : ℕ} {B V : Type} [AddCommGroup V] [Fintype V]

/-- The sum over the higher parties less the sum over the lower ones. -/
def signs (i : Fin n) (m : Fin n → V) : V := ∑ j with i < j, m j - ∑ j with j < i, m j
abbrev cell (b : B) (i j : Fin n) : B × Fin n × Fin n := (b, min i j, max i j)
theorem cell_comm (b : B) (i j : Fin n) : cell b i j = cell b j i := by simp [cell, min_comm, max_comm]
theorem cell_inj (b : B) (i j j' : Fin n) (h : cell b i j = cell b i j') : j = j' := by
  simp only [cell, Prod.mk.injEq, true_and] at h
  have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
  simp only [Fin.coe_min, Fin.coe_max] at h1 h2
  exact Fin.ext (by omega)
abbrev Cells (n : ℕ) (B V : Type) := Tab (Table n B V)
/-- The masks of party i in the set K, as the table holds them. -/
def mass (T : Cells n B V) (b : B) (K : Finset (Fin n)) (i : Fin n) : V :=
  signs i fun j => if j ∈ K.erase i then (T (cell b i j)).getD 0 else 0
omit [Fintype V] in
theorem signs_add (i : Fin n) (m m' : Fin n → V) : signs i (m + m') = signs i m + signs i m' := by
  simp only [signs, Pi.add_apply, sum_add_distrib]; abel
omit [Fintype V] in
theorem signs_single {i j : Fin n} (h : j ≠ i) (δ : V) : signs i (Pi.single j (if i < j then δ else -δ)) = δ := by
  simp only [signs, sum_filter, Pi.single_apply]
  rw [sum_eq_single j (fun k _ hk => by simp [hk]) (by simp), sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', h'.not_gt]
  · simp [h', h'.not_gt]
omit [Fintype V] in
/-- The masks of a whole set cancel. -/
theorem mass_sum (T : Cells n B V) (b : B) (K : Finset (Fin n)) : ∑ i ∈ K, mass T b K i = 0 := by
  have up (i) (hi : i ∈ K) : ∑ j with i < j, (if j ∈ K.erase i then (T (cell b i j)).getD 0 else 0) =
      ∑ j ∈ K, if i < j then (T (cell b i j)).getD 0 else 0 := by
    rw [sum_filter, ← sum_subset (subset_univ K) fun j _ hj => by simp [hj]]
    exact sum_congr rfl fun j hj => by by_cases h : i < j <;> simp [h, hj, ne_of_gt]
  have down (i) (hi : i ∈ K) : ∑ j with j < i, (if j ∈ K.erase i then (T (cell b i j)).getD 0 else 0) =
      ∑ j ∈ K, if j < i then (T (cell b j i)).getD 0 else 0 := by
    rw [sum_filter, ← sum_subset (subset_univ K) fun j _ hj => by simp [hj]]
    exact sum_congr rfl fun j hj => by rw [cell_comm b j i]; by_cases h : j < i <;> simp [h, hj, ne_of_lt]
  simp only [mass, signs, sum_sub_distrib]
  rw [sum_congr rfl up, sum_congr rfl down, sum_comm, sub_self]

variable (H : Finset (Fin n))
/-- A cell is drawn only once one of its parties has answered, the cells of such a party are drawn, and the debt is what
their masks leave. -/
def Inv (s : State n B V) (T : Cells n B V) : Prop := ∀ b,
  (∀ lo hi, T (b, lo, hi) ≠ none → lo ∈ s.done b ∨ hi ∈ s.done b) ∧
  ∀ S, (s.set b).getD S = S → s.done b ⊆ S ∩ H ∧ (∀ i ∈ s.done b, ∀ j ∈ (S ∩ H).erase i, T (cell b i j) ≠ none) ∧
    s.debt b = -∑ i ∈ s.done b, mass T b (S ∩ H) i
omit [Fintype V] in
theorem inv_empty : Inv H (State.empty : State n B V) fun _ => none := fun _ =>
  ⟨fun _ _ h => (h rfl).elim, fun _ _ => ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim, by simp [State.empty]⟩⟩
omit [Fintype V] in
theorem real_eq (off) (x : Call n B V) (s : State n B V) : real H off x s = if Passes H off x s then
    (fun m => (some (x.pay + signs x.i m), s.after x (x.pay + signs x.i m))) <$>
      reads (fun j => j ∈ (x.S ∩ H).erase x.i) (cell x.b x.i) (0 : V) else pure (none, s) := by
  have e : (each n fun j => if j ∈ (x.S ∩ H).erase x.i then call (x.b, min x.i j, max x.i j) else pure (0 : V) :
      Prog _ (Table n B V) _) = reads (fun j => j ∈ (x.S ∩ H).erase x.i) (cell x.b x.i) (0 : V) := by
    unfold reads; congr!
  unfold real; rw [e]; rfl

theorem law_real (x : Call n B V) (s : State n B V) (T : Cells n B V) (inv : Inv H s T) :
    lazy (fun _ => unif V) (real H none x s) T = ideal H none x s := by
  rw [real_eq, ideal]
  by_cases hp : Passes H none x s
  swap
  · rw [if_neg hp, if_neg hp]; rfl
  obtain ⟨cells, rest⟩ := inv x.b
  obtain ⟨sub, held, debt⟩ := rest x.S (hp.2.2 (by simp))
  have new := hp.2.1 (by simp)
  rw [if_pos hp, if_pos hp, lazy_map, lazy_reads _ _ _ _ fun j j' _ _ e => cell_inj _ _ _ _ e, PMF.map_comp]
  set f : (Fin n → V) → Fin n → V := fun m j =>
    if j ∈ (x.S ∩ H).erase x.i then (T (cell x.b x.i j)).getD (m j) else 0 with hf
  suffices h : (unif (Fin n → V)).map (fun m => x.pay + signs x.i (f m)) =
      if x.S ∩ H ⊆ insert x.i (s.done x.b) then pure (x.pay + s.debt x.b) else unif V by
    rw [← h]; show _ = PMF.map _ _
    rw [PMF.map_comp]; congr 1; funext m; simp only [comp, hf]
  split_ifs with last
  · have whole : x.S ∩ H = insert x.i (s.done x.b) := last.antisymm (insert_subset hp.1 sub)
    have val (m : Fin n → V) : signs x.i (f m) = mass T x.b (x.S ∩ H) x.i := by
      refine congrArg _ (funext fun j => ?_)
      by_cases hj : j ∈ (x.S ∩ H).erase x.i
      · have hd : j ∈ s.done x.b := (mem_insert.1 (last (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
        have := held j hd x.i (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hp.1⟩)
        rw [cell_comm] at this
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 this
        simp only [hf, if_pos hj, hv, Option.getD_some]
      · simp only [hf, if_neg hj]
    have zero := mass_sum T x.b (x.S ∩ H)
    rw [show (∑ i ∈ x.S ∩ H, mass T x.b (x.S ∩ H) i) = ∑ i ∈ insert x.i (s.done x.b), mass T x.b (x.S ∩ H) i by
      rw [← whole], sum_insert new] at zero
    simp only [val]
    rw [debt, eq_neg_of_add_eq_zero_left zero]
    exact PMF.map_const _ _
  · obtain ⟨j, hj, out⟩ := not_subset.1 last
    rw [mem_insert, not_or] at out
    have free : T (cell x.b x.i j) = none := by
      by_contra h
      rcases cells _ _ h with h | h
      · rcases min_choice x.i j with e | e <;> rw [e] at h <;> tauto
      · rcases max_choice x.i j with e | e <;> rw [e] at h <;> tauto
    refine unif_of_shift _ fun δ => ?_
    rw [PMF.map_comp]
    refine Eq.trans ?_ (unif_map_equiv (Equiv.addRight (Pi.single j (if x.i < j then δ else -δ))) _).symm
    show PMF.map _ _ = PMF.map _ _
    congr 1; funext m
    have : f (m + Pi.single j (if x.i < j then δ else -δ)) = f m + Pi.single j (if x.i < j then δ else -δ) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [hf, free, out.1, mem_inter.1 hj]
      · simp [hf, hk]
    simp only [comp, Equiv.coe_addRight, this, signs_add, signs_single out.1, add_assoc]

theorem keep_real (x : Call n B V) (s : State n B V) (T : Cells n B V) (inv : Inv H s T) :
    ∀ r ∈ (lazyT (fun _ => unif V) (real H none x s) T).support, Inv H r.1.2 r.2 := by
  intro r hr
  rw [real_eq] at hr
  by_cases hp : Passes H none x s
  swap
  · rw [if_neg hp, lazyT_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact inv
  rw [if_pos hp, lazyT_map, PMF.mem_support_map_iff] at hr
  obtain ⟨⟨m, T'⟩, hr, rfl⟩ := hr
  have ext : Ext T T' := Common.grows _ _ _ hr
  obtain ⟨got, other⟩ := path_reads _ _ _ _ _ hr
  dsimp only at got other
  have new := hp.2.1 (by simp)
  have same := hp.2.2 (by simp)
  intro b
  by_cases hb : b = x.b
  swap
  · have keep (lo hi) : T' (b, lo, hi) = T (b, lo, hi) := other _ fun j _ e => hb (congrArg Prod.fst e).symm
    simpa only [State.after, update_of_ne hb, mass, cell, keep] using inv b
  subst hb
  obtain ⟨cells, rest⟩ := inv x.b
  obtain ⟨sub, held, debt⟩ := rest x.S same
  simp only [State.after, update_self, Option.getD_some, same]
  refine ⟨fun lo hi h => ?_, ?_⟩
  · by_cases e : ∀ j, j ∈ (x.S ∩ H).erase x.i → cell x.b x.i j ≠ (x.b, lo, hi)
    · rw [other _ e] at h; exact (cells lo hi h).imp mem_insert_of_mem mem_insert_of_mem
    · push Not at e
      obtain ⟨j, -, e⟩ := e
      simp only [cell, Prod.mk.injEq, true_and] at e
      rcases le_total x.i j with l | l
      · exact .inl (by rw [← e.1, min_eq_left l]; exact mem_insert_self ..)
      · exact .inr (by rw [← e.2, max_eq_left l]; exact mem_insert_self ..)
  rintro S rfl
  refine ⟨insert_subset hp.1 sub, fun i hi j hj => ?_, ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · have := got j; rw [if_pos hj] at this; simp [this]
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (held i hi j hj); simp [ext _ _ hv]
  · have old (i) (hi : i ∈ s.done x.b) : mass T' x.b (x.S ∩ H) i = mass T x.b (x.S ∩ H) i := by
      refine congrArg _ (funext fun j => ?_)
      by_cases hj : j ∈ (x.S ∩ H).erase i
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (held i hi j hj); simp only [if_pos hj, hv, ext _ _ hv]
      · simp only [if_neg hj]
    have own : mass T' x.b (x.S ∩ H) x.i = signs x.i m := by
      refine congrArg _ (funext fun j => ?_)
      have := got j
      by_cases hj : j ∈ (x.S ∩ H).erase x.i
      · rw [if_pos hj] at this ⊢; simp [this]
      · rw [if_neg hj] at this ⊢; exact this.symm
    rw [sum_insert new, sum_congr rfl old, own, debt]; abel

theorem equal : Equal := fun n B V _ _ H Z α W ν p => by
  rw [← join_none]
  exact private_eq (Inv H) (law_real H) (keep_real H) p _ _ _ (inv_empty H)
end Flurry.Masks
