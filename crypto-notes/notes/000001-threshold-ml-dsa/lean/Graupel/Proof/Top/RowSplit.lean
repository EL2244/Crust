import Graupel.Proof.Gauss.Text.Facts
import Graupel.Proof.RowsCycle
import Graupel.Proof.Top.RowSeed
import Graupel.Proof.TwoRowsLimbs
open Graupel.Proof
/-! # Graupel: the dealer's rows under sk, from the rows of the plain problem -/
noncomputable section
namespace Graupel.Seed
open Classical Finset Function Common
open Graupel.Proof.Rows (elt_add elt_times elt_zero key_iff)
open Graupel.Proof.Two.Rows (phases_held)
open Graupel.Lock (each_bind each_pmf_map)
variable {α : Type}

/-- Independent draws that are fixed outside the range of j are the draws on that range. -/
theorem each_extend {m n : ℕ} {j : Fin m → Fin n} (hj : Injective j) (p : PMF α) (o : α) {P : Fin n → PMF α}
    (h1 : ∀ b, P (j b) = p) (h0 : ∀ i, (¬ ∃ b, j b = i) → P i = PMF.pure o) :
    each n P = (each m fun _ => p).map fun e => extend j e fun _ => o := by
  ext z
  rw [PMF.map_apply, tsum_eq_single (z ∘ j) ?_, each_apply, each_apply,
    ← prod_mul_prod_compl (univ.map ⟨j, hj⟩), prod_map]
  swap
  · exact fun e he => if_neg fun h => he (by rw [h, extend_comp hj])
  simp only [Embedding.coeFn_mk, h1, comp_apply]
  have out (i) (hi : i ∈ (univ.map ⟨j, hj⟩)ᶜ) : ¬ ∃ b, j b = i := by simpa using hi
  split_ifs with h
  · rw [prod_eq_one (s := _ᶜ), mul_one]
    intro i hi
    rw [h0 i (out i hi), h, extend_apply' _ _ _ (out i hi), PMF.pure_apply_self]
  · obtain ⟨i, hi⟩ := ne_iff.1 h
    have n : ¬ ∃ b, j b = i := fun ⟨b, e⟩ => hi (by rw [← e, hj.extend_apply]; rfl)
    rw [extend_apply' _ _ _ n] at hi
    rw [prod_eq_zero (s := _ᶜ) (i := i) (by simpa using n) (by rw [h0 i n, PMF.pure_apply_of_ne _ _ hi]), mul_zero]

/-! ## Payloads -/
def seedAt (b : Fin 3) : Fin rowsUnderSk.length := ⟨33 + b, by have : rowsUnderSk.length = 42 := by decide +kernel
                                                               omega⟩
theorem seed_iff : ∀ (b : Fin 3) (i : Fin rowsUnderSk.length), rowsUnderSk[i].kind = .seed b ↔ seedAt b = i := by decide +kernel
theorem seedAt_injective : Injective seedAt := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
/-- Three values at the seed rows, and 0 at the other rows. -/
def placed (e : Fin 3 → Parts) : Fin rowsUnderSk.length → Parts := extend seedAt e fun _ => 0
theorem limb_split (r : Row) (S v s γ p) : r.limb (S, v) s γ p = r.limb (S, 0) 0 0 p + r.limb (0, v) s γ p := by
  have a (i) : keyRowSum i 0 = 0 := by
    funext a k; simp [keyRowSum, Rows.poly_zero, polyConj]
  have b : padded (0 : Gamma) = 0 := by funext k; simp [padded]
  have c (m) : RingSk.image m 0 = 0 := by simp [RingSk.image, partsValue]
  unfold Row.limb
  cases r.kind <;> simp [elt_zero, elt_times, a, b, c]
theorem pay_split (S v s γ) : payloadSk (S, v) s γ = payloadSk (S, 0) 0 0 + payloadSk (0, v) s γ := by
  funext i
  simp only [payloadSk, Pi.add_apply, Row.payload, ← map_add, ← List.sum_map_add, ← mul_add, ← limb_split]
theorem elt_joined (v e b) : RingSk.element (joined v e b) = RingSk.element (v b) + Rows.tp * RingSk.element (e b) := by
  rw [joined, elt_add, elt_times]; rfl
theorem payload_off {r : Row} (h : ¬ ∃ b, r.kind = .seed b) (S w w' s γ) : r.payload (S, w) s γ = r.payload (S, w') s γ := by
  unfold Row.payload Row.limb
  cases k : r.kind
  case seed b => exact (h ⟨b, k⟩).elim
  all_goals dsimp only
theorem pay_joined (S v e s γ) : payloadSk (S, joined v e) s γ = payloadSk (S, v) s γ + fun i => RingSk.reduce _ (RingSk.element (placed e i)) := by
  funext i
  have mem : rowsUnderSk[i] ∈ allRows := List.mem_of_mem_filter (List.getElem_mem i.2)
  show rowsUnderSk[i].payload _ s γ = rowsUnderSk[i].payload _ s γ + RingSk.reduce _ (RingSk.element (placed e i))
  by_cases h : ∃ b, seedAt b = i
  · obtain ⟨b, hb⟩ := h
    rw [show placed e i = e b by rw [← hb, placed, seedAt_injective.extend_apply]]
    exact (((phases_held _ mem).2 (S, joined v e) s γ).1 b ((seed_iff b i).2 hb)).2 (S, v) (RingSk.element (e b))
      (by dsimp only; exact elt_joined v e b)
  · rw [placed, extend_apply' _ _ _ h, elt_zero, map_zero, add_zero]
    exact payload_off (by simpa only [seed_iff] using h) ..
theorem key_joined (S v e) : seedOf (S, joined v e) = seedOf (0, v) :=
  (key_iff ..).2 fun b => ⟨RingSk.element (e b), by rw [elt_joined, add_sub_cancel_left]⟩

/-! ## Errors -/
/-- What the plain problem adds to the dealer's error of a row. -/
def extra (r : Row) : PMF Parts := match r.kind with | .seed _ => partsOf (gauss 3.2) | _ => PMF.pure 0
theorem width_eq (r : Row) : partsOf (gauss r.width) = (extra r).bind fun a => r.error.map (· + a) := by
  have none (p : PMF Parts) : p = (PMF.pure 0).bind fun a => p.map (· + a) := by
    simp only [PMF.pure_bind, add_zero]; exact (PMF.map_id p).symm
  have only (p : PMF Parts) : p = p.bind fun a => (PMF.pure 0).map (· + a) := by
    simp only [PMF.pure_map, zero_add, PMF.bind_pure]
  unfold Row.width Row.error extra
  cases r.kind <;> first | exact none _ | exact only _
theorem extra_off {r : Row} (h : ¬ ∃ b, r.kind = .seed b) : extra r = PMF.pure 0 := by
  unfold extra
  cases k : r.kind
  case seed b => exact (h ⟨b, k⟩).elim
  all_goals rfl
theorem extra_on {r : Row} {b} (h : r.kind = .seed b) : extra r = partsOf (gauss 3.2) := by rw [extra, h]
theorem noise_split : circularRows.noise = narrow.bind fun e => rowsSk.noise.map (· + fun i => RingSk.reduce _ (RingSk.element (placed e i))) := by
  have all : (each _ fun i : Fin rowsUnderSk.length => extra rowsUnderSk[i]) = narrow.map placed :=
    each_extend seedAt_injective _ 0 (fun b => extra_on ((seed_iff b _).2 rfl)) fun i h =>
      extra_off (by simpa only [seed_iff] using h)
  dsimp only [circularRows]
  simp only [width_eq]
  rw [each_bind, all, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun e => ?_)
  rw [comp_apply, each_pmf_map, PMF.map_comp]
  refine Eq.trans ?_ (PMF.map_comp ..).symm
  exact congrArg (PMF.map · _) (funext fun n => funext fun i => (congrArg _ (elt_add ..)).trans (map_add ..))
theorem samples_split {R X X' E : Type} [CommRing R] [Fintype R] {σ σ'} {into : X → R} {into' : X' → R} {ν ν' : PMF R} {μ : PMF E}
    {g : E → R} (hν : ν' = μ.bind fun e => ν.map (· + g e)) {x : E → X} {x'} (hx : ∀ e, into (x e) = into' x') {m : E → R} {m' c}
    (hm : ∀ e, m e = m' + c + g e) (b : Bool) : (μ.bind fun e => Rows.samples ⟨R, X, σ, into, ν⟩ b (x e) (m e)) =
      (Rows.samples ⟨R, X', σ', into', ν'⟩ b x' m').map fun y => (y.1, y.2 + c) := by
  cases b
  · exact (PMF.bind_const ..).trans (Hops.unif_map_equiv ((Equiv.refl _).prodCongr (Equiv.addRight _))).symm
  · subst hν
    simp only [Rows.samples, Rows.body, hx, hm, if_true, PMF.map_bind, PMF.map_comp]
    refine (PMF.bind_comm ..).trans (congrArg _ (funext fun a => congrArg _ (funext fun e => congrArg (PMF.map · _)
      (funext fun n => Prod.ext rfl ?_))))
    show -(a * into' x') + n + (m' + c + g e) = -(a * into' x') + (n + g e) + m' + c
    abel
/-- Over the errors of width 3.2, the dealer's rows for the seed values v + tp e are the plain rows plus the payloads that
read no sk. -/
theorem rows_split (b : Bool) (S v s γ) :
    (narrow.bind fun e => Rows.samples rowsSk b (S, joined v e) (payloadSk (S, joined v e) s γ)) =
      (Rows.samples circularRows b S (payloadSk (S, 0) 0 0)).map fun y => (y.1, y.2 + payloadSk (0, v) s γ) :=
  samples_split (into := rowsSk.into) (into' := circularRows.into) (x := fun e => (S, joined v e)) noise_split (fun _ => rfl)
    (fun e => by rw [pay_joined, pay_split]) b
end Graupel.Seed
