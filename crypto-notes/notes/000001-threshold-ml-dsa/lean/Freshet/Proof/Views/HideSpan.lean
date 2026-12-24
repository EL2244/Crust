import Freshet.Proof.Views.HideA
import Freshet.Proof.Span
/-! # Two locks: what the reads of a view leave undetermined

The named game's guesses count as hits only where the lock's reads leave the guessed scalar undetermined. At the vote
that makes a digest full, its key's scalar is not in the span of the view's rows (`fst_key_hidden`, from Lemma 3,
`Locks.keyHidden_core`), and before a view opens the second lock's key is not in the span of its rows
(`snd_key_hidden`). A salt point names the key's scalar through its top coefficient, which the scalar moves by
`Z(0)` (`keyFrom_top`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function Polynomial

variable {St : Setting}

theorem Zc_zero_ne (hV : St.Valid) : Zc (St := St) 0 ≠ 0 := by
  simp only [Zc, Locks.Z]
  exact prod_ne_zero_iff.2 fun c _ => by simpa [sub_eq_zero, eq_comm] using hV.2.2.2.1 c

/-- The polynomial that vanishes at the corrupt points. -/
def zPoly : St.F[X] := ∏ c ∈ St.C, (X - C (St.x c))
theorem zPoly_eval (a : St.F) : (zPoly (St := St)).eval a = Zc a := by simp [zPoly, Zc, Locks.Z, eval_prod]
theorem zPoly_monic : (zPoly (St := St)).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
theorem zPoly_natDegree (hV : St.Valid) : (zPoly (St := St)).natDegree = St.f := by
  rw [zPoly, natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C _]; simp [hV.2.1]

/-- **The key's scalar moves the top coefficient of a salt point's key by `Z(0)`.** -/
theorem keyFrom_top (hV : St.Valid) (P : Fin 4 → St.F → St.F → St.F) (α : Fin 2 → St.F) (L0 : St.F) :
    keyFrom P α L0 (Fin.last St.f) = keyFrom P α 0 (Fin.last St.f) + Zc 0 * L0 := by
  have hle : St.f + 1 ≤ St.N := by have := hV.1; omega
  simp only [keyFrom, keyPoly, dif_pos hle]
  set v : Fin (St.f + 1) → St.F := fun j => St.x (Fin.castLE hle j) with hv
  have hinj : Set.InjOn v (univ : Finset (Fin (St.f + 1))) := fun a _ b _ h =>
    Fin.castLE_injective hle (hV.2.2.1 h)
  have e : (fun j => firstLock P α 0 (v j) + Zc 0 * Zc (v j) * L0) =
      (fun j => firstLock P α 0 (v j) + Zc 0 * Zc (v j) * 0) + fun j => (C (Zc 0 * L0) * zPoly).eval (v j) := by
    funext j; simp [zPoly_eval]; ring
  have hdeg : (C (Zc 0 * L0) * (zPoly (St := St))).degree < (#(univ : Finset (Fin (St.f + 1))) : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have := natDegree_C_mul_le (Zc 0 * L0) (zPoly (St := St))
    rw [zPoly_natDegree hV] at this
    simp only [card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le this
  rw [e, map_add, coeff_add, ← Lagrange.eq_interpolate hinj hdeg, coeff_C_mul]
  have hc : (zPoly (St := St)).coeff St.f = 1 := by
    have := zPoly_monic (St := St); rw [Monic, leadingCoeff, zPoly_natDegree hV] at this; exact this
  simp [hc]
  rfl

/-- A unit vector of the free part. -/
def unitF (k : Fin 4) (l : Fin (St.N - 2 * St.f)) : Free St := fun k' l' _ => if k' = k ∧ l' = l then 1 else 0

theorem sndFun_unit (a : St.F) (k : Fin 4) (l : Fin (St.N - 2 * St.f)) :
    sndFun a (unitF k l) = if k = 3 then a ^ (l : ℕ) else 0 := by
  simp only [sndFun, LinearMap.coe_mk, AddHom.coe_mk, unitF]
  split_ifs with hk
  · subst hk; simp
  · simp [Ne.symm hk]

theorem fstFun_unit (α : Fin 2 → St.F) (a : St.F) (k : Fin 4) (l : Fin (St.N - 2 * St.f)) :
    fstFun α a (unitF k l) =
      (if k = 0 then 1 else if k = 1 then α 0 else if k = 2 then α 1 else 0) * a ^ (l : ℕ) := by
  simp only [fstFun, LinearMap.coe_mk, AddHom.coe_mk, unitF]
  fin_cases k <;> simp

/-- **Before a view opens, the second lock's key is not in the span of its rows.** -/
theorem snd_key_hidden (hV : St.Valid) (S : Set (Module.Dual St.F (Free St))) (hS : ∀ r ∈ S, ∃ α a, r = fstFun α a)
    (J : Finset (Fin St.N)) (hJ : J.card < St.N - 2 * St.f) :
    sndFun 0 ∉ Submodule.span St.F (S ∪ {r | ∃ j ∈ J, r = sndFun (St.x j)}) := by
  intro hmem
  have key : ∀ r ∈ Submodule.span St.F (S ∪ {r | ∃ j ∈ J, r = sndFun (St.x j)}),
      ∃ c : Fin St.N → St.F, ∀ l : Fin (St.N - 2 * St.f), r (unitF 3 l) = ∑ j ∈ J, c j * St.x j ^ (l : ℕ) := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r h =>
      rcases h with h | ⟨j0, hj0, rfl⟩
      · obtain ⟨α, a, rfl⟩ := hS r h
        exact ⟨0, fun l => by simp [fstFun_unit]⟩
      · refine ⟨fun j => if j = j0 then 1 else 0, fun l => ?_⟩
        rw [sndFun_unit, if_pos rfl, Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (fun h => absurd hj0 h)]
        simp
    | zero => exact ⟨0, fun l => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx; obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, fun l => by simp [h1 l, h2 l, add_mul, Finset.sum_add_distrib]⟩
    | smul a x _ hx =>
      obtain ⟨c, h⟩ := hx
      exact ⟨a • c, fun l => by simp [h l, Finset.mul_sum, mul_assoc]⟩
  obtain ⟨c, hc⟩ := key _ hmem
  refine Locks.vander_point J St.x (fun j _ => hV.2.2.2.1 j) _ hJ c fun l hl => ?_
  have := hc ⟨l, hl⟩
  rw [sndFun_unit, if_pos rfl] at this
  exact this.symm

theorem fstFun_unit_cast (α : Fin 2 → St.F) (a : St.F) (k : Fin 3) (l : Fin (St.N - 2 * St.f)) :
    fstFun α a (unitF k.castSucc l) = QuorumLock.mult α k * a ^ (l : ℕ) := by
  rw [fstFun_unit]
  fin_cases k <;> simp [QuorumLock.mult]
  exact Or.inl rfl

/-- **At the vote that makes a digest full, its key's scalar is not in the span of the view's rows.** -/
theorem fst_key_hidden (hV : St.Valid) {ι G : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G]
    (pt : ι → Fin St.N) (hpt : Function.Injective pt) (vote : ι → Option G) (αs : G → Fin 2 → St.F) (t : G)
    (ht : (univ.filter fun j => vote j = some t).card < St.N - 2 * St.f)
    (ho : (univ.filter fun j => vote j ≠ none ∧ vote j ≠ some t).card ≤ St.N - 2 * St.f)
    (hα : ∀ j g, vote j = some g → g ≠ t → αs g ≠ αs t) (J : Set (Fin St.N)) :
    fstFun (αs t) 0 ∉ Submodule.span St.F
      ({r | ∃ j g, vote j = some g ∧ r = fstFun (αs g) (St.x (pt j))} ∪ {r | ∃ j ∈ J, r = sndFun (St.x j)}) := by
  intro hmem
  let u : ι → Fin 3 → Fin (St.N - 2 * St.f) → St.F := fun j k l => match vote j with
    | some g => QuorumLock.mult (αs g) k * St.x (pt j) ^ (l : ℕ)
    | none => 0
  have key : ∀ r ∈ Submodule.span St.F
      ({r | ∃ j g, vote j = some g ∧ r = fstFun (αs g) (St.x (pt j))} ∪ {r | ∃ j ∈ J, r = sndFun (St.x j)}),
      ∃ c : ι → St.F, ∀ (k : Fin 3) (l : Fin (St.N - 2 * St.f)), r (unitF k.castSucc l) = ∑ j, c j * u j k l := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r h =>
      rcases h with ⟨j0, g, hj0, rfl⟩ | ⟨j0, -, rfl⟩
      · refine ⟨fun j => if j = j0 then 1 else 0, fun k l => ?_⟩
        rw [fstFun_unit_cast, Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ j0) h)]
        simp [u, hj0]
      · refine ⟨0, fun k l => ?_⟩
        rw [sndFun_unit, if_neg]
        · simp
        · intro h; have := congrArg Fin.val h; simp at this; omega
    | zero => exact ⟨0, fun k l => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx; obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, fun k l => by simp [h1 k l, h2 k l, add_mul, Finset.sum_add_distrib]⟩
    | smul a x _ hx =>
      obtain ⟨c, h⟩ := hx
      exact ⟨a • c, fun k l => by simp [h k l, Finset.mul_sum, mul_assoc]⟩
  obtain ⟨c, hc⟩ := key _ hmem
  refine Locks.keyHidden_core (F := St.F) ι G 2 (St.N - 2 * St.f) (fun j => St.x (pt j)) αs vote t
    (fun a b h => hpt (hV.2.2.1 h)) (fun j => hV.2.2.2.1 _) ht ho hα ?_
  let w : ι → Fin 3 → Fin (St.N - 2 * St.f) → St.F := fun j => match vote j with
    | some g => QuorumLock.tensor (QuorumLock.mult (αs g)) (St.x (pt j))
    | none => 0
  have hw : ∀ j, w j ∈ Submodule.span St.F {v | ∃ i g, vote i = some g ∧
      v = QuorumLock.tensor (D := St.N - 2 * St.f) (QuorumLock.mult (αs g)) (St.x (pt i))} := by
    intro j
    rcases hv : vote j with _ | g
    · simp [w, hv]
    · exact Submodule.subset_span ⟨j, g, hv, by simp [w, hv]⟩
  have e : QuorumLock.tensor (D := St.N - 2 * St.f) (QuorumLock.mult (αs t)) 0 = ∑ j, c j • w j := by
    funext k l
    have := hc k l
    rw [fstFun_unit_cast] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, QuorumLock.tensor]
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u, w]
    cases vote j <;> simp [QuorumLock.tensor]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hw j)
end Freshet.Views
