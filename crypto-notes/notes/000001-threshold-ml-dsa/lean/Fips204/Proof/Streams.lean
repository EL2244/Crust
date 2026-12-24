import Common.Hops.Proof.ExpandA.Transform
import Common.Tools.Prog
import Fips204.Proof.Sample
import Fips204.Proof.Transform
import Fips204.Statement.Streams
/-! # Streams against Algorithms 30, 32, 41 and 42 -/
namespace Fips204.Streams
open Common ExpandA
theorem brv_eq : ∀ i : Fin 256, brv i = Fips204.bitRev8 i := by decide +kernel
theorem ntt_eq (w : Fips204.Rq) (i : Fin 256) : (Fips204.ntt w)[i] = ExpandA.ntt (fun j => w[j]) i := by
  rw [transform_holds.2.1 w i]; simp [ExpandA.ntt_form, zeta, brv_eq]
theorem intt_eq (a : Fips204.Rq) (k : Fin 256) : (Fips204.intt a)[k] = ExpandA.intt (fun j => a[j]) k := by
  have h : (fun j : Fin 256 => a[j]) = ExpandA.ntt (fun j => (Fips204.intt a)[j]) := by
    funext i; rw [← ntt_eq, transform_holds.2.2.2.1 a]
  rw [h, leftInverse]
/-- The first 1,344 bytes of `G` at any input. -/
def cut (X : Fips204.Xof) (y : Bytes) : ExpandA.Stream := fun i => X.G y i
theorem coeff (X : Fips204.Xof) (y : Bytes) (j : Fin 448) :
    Fips204.coeffFromThreeBytes (X.G y (3 * j)) (X.G y (3 * j + 1)) (X.G y (3 * j + 2)) =
      if triple (cut X y) j < q then some (triple (cut X y) j : Fq) else none := by
  have e : triple (cut X y) j = 2 ^ 16 * (if (X.G y (3 * j + 2)).val > 127 then (X.G y (3 * j + 2)).val - 128 else (X.G y (3 * j + 2)).val)
      + 2 ^ 8 * (X.G y (3 * j + 1)).val + (X.G y (3 * j)).val := by
    have := (X.G y (3 * j + 2)).isLt
    show (X.G y (3 * j + 0)).val + 2 ^ 8 * (X.G y (3 * j + 1)).val + 2 ^ 16 * ((X.G y (3 * j + 2)).val % 128) = _
    rw [Nat.add_zero]; split_ifs <;> omega
  rw [e, Fips204.coeffFromThreeBytes]
theorem lists (X : Fips204.Xof) (y : Bytes) :
    ((List.range 448).filterMap fun t => Fips204.coeffFromThreeBytes (X.G y (3 * t)) (X.G y (3 * t + 1)) (X.G y (3 * t + 2))) =
      (taken (cut X y)).map fun j => (triple (cut X y) j : Fq) := by
  rw [← List.map_coe_finRange_eq_range, List.filterMap_map, taken]
  induction List.finRange 448 with
  | nil => rfl
  | cons j l ih =>
    simp only [List.filterMap_cons, Function.comp, coeff, List.filter_cons] at ih ⊢
    by_cases h : triple (cut X y) j < q <;> simp [h, ih]
/-- On streams that do not run out `rej` is Algorithm 30 with 448 turns. On the others the algorithm gives an error. -/
theorem tie (X : Fips204.Xof) (y : Bytes) (a c d : ℕ) :
    (256 ≤ (taken (cut X y)).length → ∃ v ∈ Fips204.rejNTTPoly X ⟨a, c, 448, d⟩ y, ∀ k : Fin 256,
      v[k] = rej (cut X y) k ∧ (Fips204.intt v)[k] = ExpandA.intt (rej (cut X y)) k) ∧
    ((taken (cut X y)).length < 256 → Fips204.rejNTTPoly X ⟨a, c, 448, d⟩ y = none) := by
  unfold Fips204.rejNTTPoly Fips204.first256
  simp only [lists, List.length_map]
  refine ⟨fun h => ⟨_, by rw [if_pos h]; rfl, ?_⟩, fun h => if_neg (by omega)⟩
  have one : ∀ k : Fin 256, (Vector.ofFn fun j : Fin 256 => ((taken (cut X y)).map fun j => (triple (cut X y) j : Fq)).getD j default)[k] = rej (cut X y) k := by
    intro k
    have hk : k.val < (taken (cut X y)).length := by omega
    simp [rej_form, List.getD, List.getElem?_eq_getElem hk]
  exact fun k => ⟨one k, (intt_eq _ k).trans (congrFun (congrArg ExpandA.intt (funext one)) k)⟩
theorem input_inj : Function.Injective input := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ h
  have h1 := List.append_inj' h (by simp [integerToBytes])
  have h2 := List.append_inj' h1.1 (by simp [integerToBytes])
  have one {n : ℕ} (hn : n ≤ 256) {x y : Fin n} (e : integerToBytes x 1 = integerToBytes y 1) : x = y := by
    rw [integerToBytes, integerToBytes] at e
    have := congrArg Fin.val (List.cons.inj e).1
    simp only [Fin.val_ofNat, pow_zero, Nat.div_one] at this
    exact Fin.ext (by omega)
  exact Prod.ext (List.ofFn_injective h2.1) (Prod.ext (one (by omega) h1.2) (one (by omega) h2.2))
theorem holds : Agrees := by
  refine ⟨input_inj, fun X rho b => ⟨fun h hb => ?_, fun ⟨r, s, h⟩ hb => ?_⟩⟩
  · choose v hv e using fun r s => (tie X (input (rho, r, s)) b.ball b.bounded b.tries).1 (h r s)
    refine ⟨.ofFn fun r => .ofFn (v r), (every_eq_some _ _).2 fun r => (every_eq_some _ _).2 fun s => ?_, ?_⟩
    · refine (rejNTTPoly_keeps _ ⟨b.ball, b.bounded, 448, b.tries⟩ b ⟨le_rfl, le_rfl, hb, le_rfl⟩ _ (hv r s)).trans ?_
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    · simp only [ExpandA.expandA, map_pure, each_pure]
      refine congrArg pure (funext fun r => funext fun s => funext fun k => ((e r s k).2).symm.trans ?_)
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  · obtain ⟨a, c, _, d⟩ := b; obtain rfl : _ = 448 := hb
    by_contra n
    obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.1 n
    have := (every_eq_some _ _).1 ((every_eq_some _ _).1 hM r) s
    exact absurd (((tie X (input (rho, r, s)) a c d).2 h).symm.trans this) nofun
theorem bounded_holds : Bounded := fun X rho b hb M hM => by
  have hM' : Fips204.expandA ml65 X ⟨b.ball, b.bounded, 448, b.tries⟩ (List.ofFn rho) = some M :=
    expandA_keeps (p := ml65) (X := X) (List.ofFn rho) b ⟨b.ball, b.bounded, 448, b.tries⟩ ⟨le_rfl, le_rfl, hb, le_rfl⟩ M hM
  have full : ∀ r s, 256 ≤ (taken (stream X (rho, r, s))).length := fun r s => by
    by_contra n
    have := (holds.2 X rho ⟨b.ball, b.bounded, 448, b.tries⟩).2 ⟨r, s, by omega⟩ rfl
    rw [this] at hM'; exact absurd hM' nofun
  refine ⟨full, ?_⟩
  obtain ⟨M', h1, h2⟩ := (holds.2 X rho ⟨b.ball, b.bounded, 448, b.tries⟩).1 full le_rfl
  obtain rfl : M' = M := Option.some.inj (h1.symm.trans hM')
  refine Eq.trans ?_ h2
  simp only [ExpandA.expandA, via_each]
  rfl
end Fips204.Streams
