import Refine.Glaze.Statement.ShapeMet
import Refine.Glaze.Witness.Shape
/-! # A rest of ones on the scale 2^11 passes test at each plain row -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (par intProduct)
open KeyCheck (part)
open Listed

/-- A rest whose Gamma is a small constant has the kappa of the zero rest. -/
theorem flat_passes {r d} (hr : IsRow r ∨ IsListed r) (D : Derives r d) (y : List R) (s : ℤ) (hs : 0 < s)
    (g0 : ∀ t : ℕ, t ≠ 0 → (gamma (rowOf d) y s)[t]! = 0) (g1 : 0 ≤ (gamma (rowOf d) y s)[0]! ∧ (gamma (rowOf d) y s)[0]! ≤ 2 ^ 32) :
    ∃ v, check (rowOf d) y s = .ok v := by
  obtain ⟨v, ok⟩ := met r d hr D s hs
  obtain ⟨h, -, -, -, -, -, -, -, hh⟩ := fine_row hr D
  have z0 := zero_gamma h hs
  generalize rowOf d = ρ at *
  generalize eg : (fun t : ℕ => (gamma ρ y s)[t]!) = g
  have g0 (t) (ht : t ≠ 0) : g t = 0 := eg ▸ g0 t ht
  have g1 : 0 ≤ g 0 ∧ g 0 ≤ 2 ^ 32 := eg ▸ g1
  have tg : target ρ g = target ρ fun _ => 0 := funext fun z => by
    obtain ⟨c0, c1⟩ := cover_le h
    have a : atRoot g z / 2 ^ 48 = g 0 := by
      rw [atRoot, sum_eq_zero fun t ht => by rw [g0 t (by have := (mem_Ico.1 ht).1; omega), zero_mul]]; omega
    have b := abs_le.1 (rounded_near (g 0 * cover ρ) 64 (by norm_num))
    have c : g 0 * cover ρ ≤ 2 ^ 32 * 2 ^ 65 := mul_le_mul g1.2 (by omega) (by omega) (by norm_num)
    rw [target, target, a, show atRoot (fun _ => 0) z = 0 by simp [atRoot], Int.zero_ediv, zero_mul, max_eq_right (by omega),
      max_eq_right (by decide)]
  have ek : kappa ρ g = kappa ρ fun _ => 0 := by unfold kappa cut; rw [tg]
  simp only [check, z0] at ok
  split_ifs at ok with a b c
  simp only [check, eg, ek]
  obtain ⟨-, -, t0, t1, -, -⟩ := h.sizes
  have m : ρ.tau * g 0 ≤ 60 * 2 ^ 32 := mul_le_mul t1 g1.2 g1.1 (by norm_num)
  rw [if_neg (not_not.2 (by
    rw [K4, sum_eq_zero fun t ht => by rw [g0 t (by have := (mem_Ico.1 ht).1; omega)]; rfl, room]; norm_num; omega)), if_neg b, if_neg (not_not.2 c)]
  exact ⟨_, rfl⟩

theorem testsMet : TestsMet := by
  intro row hr
  obtain ⟨d, -, D, S⟩ := spec_imp_exists (rows_hold hr).derives
  obtain ⟨rin, n1, n2, -⟩ := atRows row d (.inl hr) D
  let z : Ints := .repeat 256#usize 0#i64
  let n := (rowOf d).l + (rowOf d).k
  have lk := rin.sizes
  have hn : n ≤ Usize.max := le_trans (lk.2.1.trans (by norm_num)) (show 2 ^ 16 ≤ Usize.max by scalar_tac)
  let o : Ints := z.set 0#usize 1#i64
  have eo (t : Fin 256) : (ip o)[t] = if t = 0 then (1 : ℤ) else 0 := by
    rw [Nonce.get_fin, ip_get! _ _ t.isLt, Mldsa.set_get z 0#usize _ t (by simp)]
    by_cases e : t = 0
    · rw [if_pos e, if_pos (by rw [e]; rfl)]; rfl
    · rw [if_neg e, if_neg (show ¬ t.val = (0#usize).val from fun x => e (Fin.ext x))]; exact Comb.zeros_get _ t.isLt
  let x : Vec Ints := .from (.replicate n o) (by simpa using hn)
  have one (j) (hj : j < n) : (x.val.map ip)[j]! = ip o := by
    simp only [x, alloc.vec.Vec.from_val, List.map_replicate]
    rw [getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
  have ly : (x.val.map ip).length = n := by simp [x]
  generalize ex : x.val.map ip = y at one ly
  have prod (i : Fin 256) : (intProduct (Nonce.adjoint (ip o)) (ip o))[i] = if i = 0 then 1 else 0 := by
    rw [intProduct, Fin.getElem_fin, Vector.getElem_ofFn, sum_eq_single 0 (fun e _ he => by rw [eo e, if_neg he, mul_zero]) (by simp)]
    rw [eo 0, if_pos rfl, mul_one, if_pos (Fin.zero_le _)]
    simp only [sub_zero, Fin.eta]
    rw [Nonce.adjoint, Fin.getElem_fin, Vector.getElem_ofFn]
    simp only [Fin.eta]
    by_cases hi : i = 0
    · rw [if_pos hi, if_pos hi]; exact (eo 0).trans (if_pos rfl)
    · rw [if_neg hi, if_neg hi, eo, if_neg (neg_ne_zero.2 hi), neg_zero]
  have p (a b : ℕ) (hb : b ≤ n) (i : Fin 256) : part y a b i = ((b - a : ℕ) : ℤ) * if i = 0 then 1 else 0 := by
    rw [part, sum_congr rfl fun j hj => by rw [one j ((mem_Ico.1 hj).2.trans_le hb), prod i]]
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have at' (t : ℕ) (ht : t < 256) := Nonce.ofFn_get (fun i => (part y 0 (rowOf d).l i * ((rowOf d).v₁.2 * 2 ^ 64)).tdiv ((rowOf d).v₁.1 * 2048 ^ 2) +
    (part y (rowOf d).l ((rowOf d).l + 1) i * ((rowOf d).v₀.2 * 2 ^ 64)).tdiv ((rowOf d).v₀.1 * 2048 ^ 2) +
    (part y ((rowOf d).l + 1) n i * ((rowOf d).v₂.2 * 2 ^ 64)).tdiv ((rowOf d).v₂.1 * 2048 ^ 2)) t ht
  have cut {m : ℕ} {v : ℤ × ℤ} (m8 : m ≤ 15) (hv : v ∈ [(rowOf d).v₁, (rowOf d).v₀, (rowOf d).v₂]) :
      0 ≤ (m * 1 * (v.2 * 2 ^ 64)).tdiv (v.1 * 2048 ^ 2) ∧ (m * 1 * (v.2 * 2 ^ 64)).tdiv (v.1 * 2048 ^ 2) ≤ 2 ^ 30 := by
    obtain ⟨b0, -, ab, -⟩ := rin.variances v hv
    have m8 : (m : ℤ) ≤ 15 := by exact_mod_cast m8
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]
    exact ⟨Int.ediv_nonneg (by positivity) (by nlinarith), Int.ediv_le_of_le_mul (by nlinarith) (by nlinarith)⟩
  obtain ⟨⟨κ, g⟩, ok⟩ := flat_passes (.inl hr) D y 2048 (by norm_num) (fun t ht => by
      by_cases c : t < 256
      · rw [gamma, at' t c, p _ _ (by omega), p _ _ (by omega), p _ _ le_rfl, if_neg fun e => ht (congrArg Fin.val e)]; simp
      · exact getElem!_neg _ _ c) (by
      rw [gamma, at' 0 (by norm_num), p _ _ (by omega), p _ _ (by omega), p _ _ le_rfl, if_pos (show (⟨0, by decide⟩ : Fin 256) = 0 from rfl)]
      have a := cut (m := (rowOf d).l - 0) (v := (rowOf d).v₁) (by omega) (by simp)
      have b := cut (m := (rowOf d).l + 1 - (rowOf d).l) (v := (rowOf d).v₀) (by omega) (by simp)
      have c := cut (m := n - ((rowOf d).l + 1)) (v := (rowOf d).v₂) (by omega) (by simp)
      omega)
  have k1 := (passes _ _ _ κ g (realScale d) rin ly (by norm_num) ok n1 n2).1
  obtain ⟨h, lh, rfl⟩ : ∃ h : List ℤ, h.length = 128 ∧ κ = KeyCheck.selfAdjoint h := by
    simp only [check] at ok
    split_ifs at ok
    exact ⟨_, by simp, (Prod.mk.inj (Except.ok.inj ok)).1.symm⟩
  obtain ⟨k0, kt⟩ := (KeyCheck.k1_half h).1 k1
  have hb (i : Fin 128) : |h[i.val]!| < 2 ^ 62 := by
    by_cases c : i.val = 0
    · rw [c]; exact k0.trans_lt (by norm_num)
    · exact (kt i i.isLt c).trans_lt (by norm_num)
  let k : Std.Array I64 128#usize := .from (List.ofFn fun i : Fin 128 => IScalar.ofIntCore (ty := .I64) h[i.val]!
    ⟨le_trans (by decide) (abs_lt.1 (hb i)).1.le, (abs_lt.1 (hb i)).2.trans (by decide)⟩) List.length_ofFn
  have ek : ints k.val = h := by
    erw [Array.from_val]
    refine List.ext_getElem (by rw [ints, List.length_map, List.length_ofFn, lh]) fun i h1 h2 => ?_
    simp only [ints, List.getElem_map, List.getElem_ofFn, IScalar.ofInt_val_eq]
    exact getElem!_pos h i h2
  obtain ⟨a, -, ea⟩ := spec_imp_exists (KeyCheck.self_adjoint_spec k fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (ek ▸ hv)
    rw [← getElem!_pos]; exact hb ⟨i, lh ▸ hi⟩)
  have lx : x.length = n := by simp [x]
  refine ⟨d, ⟨x, 2048#i64⟩, a, g, D, ?_, ⟨o, ?_, fun q => ?_⟩, k, ea.symm⟩
  · rw [designed, if_pos ⟨by rw [← D.format.1]; exact lx, D.format.1.symm, by dsimp only; decide⟩, verdict,
      if_pos ⟨lx, by dsimp only; decide, by dsimp only; decide⟩, ea, ek]
    exact ex ▸ ok
  · simp only [x, alloc.vec.Vec.from_val]
    exact List.mem_replicate.2 ⟨by omega, rfl⟩
  · have := eo 0
    rw [q] at this
    simp at this

end Refine.Glaze.Play
