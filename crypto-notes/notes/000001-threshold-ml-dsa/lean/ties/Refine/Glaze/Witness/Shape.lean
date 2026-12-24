import Refine.Glaze.Witness.Errors
import Refine.Glaze.Proof.Shape
import Refine.Glaze.Witness.Zero
import Refine.Glaze.Witness.Apart
import Refine.Glaze.Witness.World
import Refine.Glaze.Proof.Start.Code
import Refine.Glaze.Proof.Start.Sharp
/-! # A rest that passes at each row -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (par)
open _root_.Glaze _root_.Glaze.Proof _root_.Glaze.Game.Fixed.Newton
open _root_.Glaze.Game (Starts)
open Nonce (Wide wideOf)

theorem starts_met : ∃ (_ : glaze.Ext) (reciprocal root : Start), Answers reciprocal root ∧ Starts reciprocal root :=
  ⟨Witness.zeros, _, _, @Glaze.Start.computes Witness.zeros, serve Glaze.Start.sharp⟩

theorem passed_met (row : params.Row) (hr : IsRow row ∨ IsListed row) : ∃ d rest κ M, rest.scale.val = 1 ∧ Passed row d rest κ M := by
  obtain ⟨d, -, D, S⟩ := spec_imp_exists (hr.elim rows_hold fun h => (Wide.listed_good h).1).derives
  have B : (100 : ℝ) ≤ row.b.val := by
    rcases hr with hr | ⟨a, e, m⟩
    · exact_mod_cast (KeyCheck.rows_more hr).2.2.2.2.2.2.2.2
    · have t := Wide.tabled
      rw [Wide.Tabled, e, spec_ok] at t
      have : ∀ c ∈ a.val.map Wide.shown, 100 ≤ c.2[8]! := by rw [t]; decide +kernel
      exact_mod_cast (this _ (List.mem_map_of_mem m) : (100 : ℤ) ≤ row.b.val)
  have S0 : 0 < realScale d := lt_of_lt_of_le (by positivity) S.scale.1
  have top : realScale d ≤ 2 ^ 23 := by
    have m : (1 : ℝ) ≤ d.m0.val := by exact_mod_cast S.scaled.2.1
    have := Real.log_two_gt_d9
    rw [realScale, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨c, c1, c2⟩ : ∃ c : ℕ, realScale d / 1024 ≤ c ∧ c < realScale d / 1024 + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have c3 : c < 10000 := by have : (c : ℝ) < 10000 := by linarith
                            exact_mod_cast this
  let z : Ints := .repeat 256#usize 0#i64
  let κ : Ints := z.set 0#usize (IScalar.ofIntCore (ty := .I64) c (by simp only [IScalarTy.numBits]; omega))
  have eκ (t : Fin 256) : (ip κ)[t] = if t = 0 then (c : ℤ) else 0 := by
    rw [Nonce.get_fin, ip_get! _ _ t.isLt, Mldsa.set_get z 0#usize _ t (by simp)]
    by_cases e : t = 0
    · rw [if_pos e, if_pos (by rw [e]; rfl), IScalar.ofInt_val_eq]
    · rw [if_neg e, if_neg (show ¬ t.val = (0#usize).val from fun x => e (Fin.ext x))]; exact Comb.zeros_get _ t.isLt
  have val (j) : value (Nonce.real (ip κ) (realScale d)) j = (c / realScale d : ℝ) := by
    rw [value, sum_eq_single 0 (fun k _ hk => by rw [Nonce.real, eκ, if_neg hk]; simp) (fun h => (h (mem_univ _)).elim), Nonce.real, eκ]
    simp
  let n := (par (setOf d.format)).l + (par (setOf d.format)).k
  have hn : n ≤ Usize.max := le_trans (by simp only [n]; cases d.format <;> decide) (show 2 ^ 16 ≤ Usize.max by scalar_tac)
  let x : Vec Ints := .from (.replicate n z) (by simpa using hn)
  let v (j : ℕ) := if j < (par (setOf d.format)).l then d.var1 else if j = (par (setOf d.format)).l then d.var0 else d.var2
  have pos (j) : (0 : ℝ) < ((v j).1.val - 16 ^ 2 * (v j).2.val) / (v j).2.val := by
    have v1 := S.draw.2 (d.var1.1.val, d.var1.2.val) (by simp [pairs])
    have v2 := S.draw.2 (d.var2.1.val, d.var2.2.val) (by simp [pairs])
    have w := S.wide
    have : 0 < (v j).2.val ∧ 16 ^ 2 * (v j).2.val < (v j).1.val := by simp only [v]; split_ifs <;> tauto
    exact div_pos (by exact_mod_cast sub_pos.2 this.2) (by exact_mod_cast this.1)
  let M : Checked n := ⟨fun _ => 0, Nonce.real (ip κ) (realScale d), fun j => √(((v j).1.val - 16 ^ 2 * (v j).2.val) / (v j).2.val), 16, 0.5,
    d.b.val / realScale d⟩
  have ks : M.kappaSq = fun _ => (c / realScale d) ^ 2 := funext fun j => by
    show (value (Nonce.real _ _) j).re ^ 2 = _
    rw [val, Complex.ofReal_re]
  have ld : M.load = fun _ => 0 := funext fun j => by simp [Checked.load, M, value]
  have len : 0.0099 ≤ M.len := by have := (abs_le.1 S.length).1; show _ ≤ d.b.val / realScale d; linarith
  have lo : 2⁻¹ ^ 10 ≤ c / realScale d := by rw [le_div_iff₀ S0]; linarith
  have hi : c / realScale d ≤ 0.001 := by rw [div_le_iff₀ S0]; linarith [S.scale.1]
  refine ⟨d, ⟨x, 1#i64⟩, κ, M, rfl, ⟨D, S⟩, ⟨by simp [x, n], by dsimp only; decide, by dsimp only; decide⟩, ⟨?_, fun t ht => by rw [eκ, if_neg ht]; norm_num⟩,
    ⟨rfl, rfl, fun j => ⟨funext fun i => ?_, Real.sq_sqrt (pos j).le⟩⟩, ⟨fun j => Real.sqrt_pos.2 (pos j), by norm_num [M], by norm_num [M],
      by linarith⟩, by norm_num [M], 49, 0, 0, le_rfl, le_rfl, fun m hm => ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · rw [show (ip κ)[0] = (c : ℤ) from eκ 0, abs_le]; omega
  · have : x.val[j.val]! = z := by
      simp only [x, alloc.vec.Vec.from_val]
      rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact j.isLt), List.getElem_replicate]
    rw [Nonce.real, this, Nonce.get_fin, ip_get! _ _ i.isLt, Comb.zeros_get _ i.isLt]; simp [M]
  · simp only [M, Nonce.real, eκ, if_neg hm, if_neg (neg_ne_zero.2 hm)]; simp
  · show _ ≤ (value (Nonce.real _ _) j).re
    rw [val]; exact lo
  · rw [ks, ld]; simp only [zero_div]; positivity
  · rw [ks, avg_const]; nlinarith [le_trans (by positivity) lo]
  · rw [ld, avg_const]; nlinarith
def formTag : params.Format → ℕ | .MlDsa65 => 0 | .MlDsa87 => 1
/-- Each plain numbered row has a centred row of its class with a smaller number. -/
theorem partner (r) (hr : IsListed r) (z : r.dev0.val = 0) : ∃ c, IsListed c ∧ c.dev0.val ≠ 0 ∧ c.number.val < r.number.val ∧
    r.format = c.format ∧ r.widths = c.widths ∧ r.t = c.t ∧ r.n = c.n := by
  obtain ⟨a, ea, hr⟩ := hr
  have t := Wide.tabled
  rw [Wide.Tabled, ea, spec_ok] at t
  have m := t ▸ List.mem_map_of_mem (f := Wide.shown) hr
  have all : let L := (Wide.centred.flatMap fun (c, rows) => rows.map fun (i, t, n, s, d₁, d₂, d₀, b, l, h, k, bar) =>
      (c, [i, t, n, s, 11, d₁, d₂, d₀, b, l, h, k, bar])) ++
    Wide.plain.flatMap fun (c, rows) => rows.map fun (i, t, n, s, bits, d₁, d₂, b, l, h, k) =>
      (c, [i, t, n, s, bits, d₁, d₂, 0, b, l, h, k, 0])
    ∀ y ∈ L, y.2[7]! = (0 : ℤ) → ∃ x ∈ L, x.2[7]! ≠ (0 : ℤ) ∧ (x.2[0]! : ℤ) < y.2[0]! ∧ formTag y.1.1 = formTag x.1.1 ∧ y.1.2 = x.1.2 ∧
      (y.2[1]! : ℤ) = x.2[1]! ∧ (y.2[2]! : ℤ) = x.2[2]! := by decide
  obtain ⟨x, hx, x7, x0, f, w, x1, x2⟩ := all _ m (by simp [Wide.shown, z])
  rw [← t] at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  simp only [Wide.shown, List.getElem!_cons_zero, List.getElem!_cons_succ] at x7 x0 f w x1 x2
  refine ⟨c, ⟨a, ea, hc⟩, x7, by omega, by revert f; cases r.format <;> cases c.format <;> simp [formTag], ?_,
    UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
  exact Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ h => IScalar.eq_of_val_eq h) w)
/-- A list that List::new makes names the row. -/
theorem list_for (r) (hr : IsListed r) : ∃ l : list.List, (∃ c, Listed.CheckList c (nats l.rows.val) (nats l.sets.val)) ∧
    r.number ∈ l.rows.val ∧ l.sets.val = [] := by
  have big : 2 ^ 16 ≤ Usize.max := by scalar_tac
  by_cases z : r.dev0.val = 0
  · obtain ⟨c, hc, c0, lt, f, w, t, n⟩ := partner r hr z
    let l : list.List := ⟨.from [c.number, r.number] (by simp; omega), .new _⟩
    refine ⟨l, ⟨c, by simp [l, nats], by simpa [l, nats] using lt, fun i hi => ?_, ⟨c, hc, by simp [l, nats], c0⟩,
      by simp [l, nats], by simp [l, nats]⟩, by simp [l], rfl⟩
    simp only [l, nats, alloc.vec.Vec.from_val, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨r, hr, rfl, f, w, t, n⟩
  · let l : list.List := ⟨.from [r.number] (by simp; omega), .new _⟩
    refine ⟨l, ⟨r, by simp [l, nats], by simp [l, nats], fun i hi => ?_, ⟨r, hr, by simp [l, nats], z⟩, by simp [l, nats],
      by simp [l, nats]⟩, by simp [l], rfl⟩
    obtain rfl : i = r.number.val := by simpa [l, nats] using hi
    exact ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩
theorem entry_met (r : params.Row) (hr : IsListed r) (g : Std.Array U8 64#usize) : ∃ (l : list.List) (e : list.Entry), ∃ d y,
    (let x := others (strs e.pairs.val) (nats e.set.val) e.id.val; .replicate 32 0 ∉ x ∧ x.Nodup) ∧
    (∃ c, Listed.CheckList c (nats l.rows.val) (nats l.sets.val)) ∧ r.number = e.row ∧ Listed.Names l r e ∧ params.derive r = .ok d ∧ Listed.stamp (bytes g.val) e = bytes e.digest.val ∧
    Listed.ShareFits r e ∧
    Listed.verdict d ⟨e.rest, e.scale⟩ = .ok (KeyCheck.selfAdjoint (ints e.kappa.val), y) := by
  have big : 2 ^ 16 ≤ Usize.max := by scalar_tac
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  obtain ⟨s, -, es, s1⟩ := spec_imp_exists (Wide.finds.2 r hr)
  have s0 : 0 < s.val := by
    rw [es]; exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp; omega)
  obtain ⟨⟨κ, y⟩, ok⟩ := Listed.met r d (.inr hr) D s.val s0
  obtain ⟨rin, n1, n2, -⟩ := Listed.atRows r d (.inr hr) D
  have k1 := (Listed.passes _ _ _ κ y (realScale d) rin List.length_replicate s0 ok n1 n2).1
  obtain ⟨h, lh, rfl⟩ : ∃ h : List ℤ, h.length = 128 ∧ κ = KeyCheck.selfAdjoint h := by
    simp only [Listed.check] at ok
    split_ifs at ok
    exact ⟨_, by simp, (Prod.mk.inj (Except.ok.inj ok)).1.symm⟩
  have hb (i : Fin 128) : |h[i.val]!| < 2 ^ 31 := by
    have e : (KeyCheck.selfAdjoint h)[i.val]'(by omega) = h[i.val]! := by
      rw [KeyCheck.selfAdjoint, Vector.getElem_ofFn]; exact if_pos i.isLt
    rw [← e]
    by_cases c : i.val = 0
    · simp only [c]; exact k1.1.trans_lt (by norm_num)
    · exact (k1.2 ⟨i, by omega⟩ fun z => c (congrArg Fin.val z)).trans_lt (by norm_num)
  let k : Std.Array I32 128#usize := .from (List.ofFn fun i : Fin 128 => IScalar.ofIntCore (ty := .I32) h[i.val]!
    ⟨(abs_lt.1 (hb i)).1.le, (abs_lt.1 (hb i)).2⟩) List.length_ofFn
  have ek : ints k.val = h := by
    erw [Array.from_val]
    refine List.ext_getElem (by rw [ints, List.length_map, List.length_ofFn, lh]) fun i h1 h2 => ?_
    simp only [ints, List.getElem_map, List.getElem_ofFn, IScalar.ofInt_val_eq]
    exact getElem!_pos h i h2
  have sg := S.signers
  let n := (par (setOf r.format)).l + (par (setOf r.format)).k
  have hn : n ≤ 15 := by simp only [n]; cases r.format <;> decide
  let z : Vec Ints := .from (.replicate n (.repeat 256#usize 0#i64)) (by simp; omega)
  let set : Vec Usize := .from ((List.range r.signers.val).map fun i => .ofNatCore (i % 32) (by scalar_tac)) (by simp; omega)
  have eset : nats set.val = List.range r.signers.val := by
    simp only [set, nats, alloc.vec.Vec.from_val, List.map_map]
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have : i < r.signers.val := by simpa using h
    simp; omega
  let e (x) : list.Entry := ⟨1#u8, 0#usize, r.number, set, z, z, s, k, Witness.spread 0 r.n.val sg.2.2.2, x⟩
  let dg := Listed.stamp (bytes g.val) (e g)
  obtain ⟨l, made, named, free⟩ := list_for r hr
  have ap := Witness.spread_apart (i := 0) (t := r.signers.val) (by decide) sg.2.2.2
  rw [← Witness.spread_strs _ _ sg.2.2.2, ← eset] at ap
  refine ⟨l, e (arr _ (fix 64 dg)), d, y, ap, made, rfl, ⟨⟨named, by simp [e, set], .inl free⟩, ?_, by simp [e, Witness.spread],
    by simp [e, z, n], by simp [e, z, n], es, fun j hj => ?_, eset ▸ List.pairwise_lt_range, rfl⟩, ed,
    ((bytes_arr _ _).trans (ofFn_fix 64 dg (by simp [dg, Listed.stamp, digest, Mldsa.read]))).symm, ⟨fun x hx => ?_, fun _ => rfl⟩, ?_⟩
  · exact Start.mem_nats.1 (eset ▸ List.mem_range.2 (by show 0 < _; omega))
  · have := List.mem_range.1 (eset ▸ Start.mem_nats.2 hj)
    omega
  · simp only [e, z, alloc.vec.Vec.from_val] at hx
    rw [(List.mem_replicate.1 hx).2]
    exact small_iff.2 fun i hi => by rw [ip_get _ _ hi, Comb.zeros_get _ hi]; norm_num
  · have zz : z.val.map ip = .replicate ((Listed.rowOf d).l + (Listed.rowOf d).k) 0 := by
      simp only [z, alloc.vec.Vec.from_val, List.map_replicate, n, ← D.format.1]
      refine congrArg₂ _ rfl (Vector.ext fun i hi => ?_)
      rw [← getElem!_pos _ i hi, ip_get! _ _ hi, Comb.zeros_get _ hi, Vector.getElem_zero]
    rw [Listed.verdict, if_pos ⟨by simpa using congrArg List.length zz, s0, s1⟩]
    simp only [e, zz, ek, ok]
theorem shapeMet : ShapeMet := ⟨fun r h => let ⟨d, x, κ, M, _, p⟩ := passed_met r h; ⟨d, x, κ, M, p⟩,
  fun r h g => let ⟨l, e, d, y, _, rest⟩ := entry_met r h g; ⟨l, e, d, y, rest⟩⟩
theorem centredMet : CentredMet := by
  intro hw row hr
  obtain ⟨_, reciprocal, root, ans, st⟩ := starts_met
  obtain ⟨d, rest, κ, M, s, P⟩ := passed_met row hr
  obtain ⟨T, -, keeps, kin, near⟩ := spec_imp_exists (shapes_of reciprocal root row d rest κ M hw ans st P)
  obtain ⟨φ, -, eφ⟩ := Glaze.Game.Fixed.Centre.exists_self
    (F := fun j => ((value M.kappa j).re ^ 2 * (1 + √(1 - M.load j / (value M.kappa j).re ^ 2)))⁻¹) fun j => by
      simp only [Checked.load, Glaze.Game.Fixed.Centre.value_rev, Complex.conj_re, Complex.norm_conj]
  obtain ⟨-, -, -, -, -, -, -, z, r, y, rho, z', -, -, -, -, -, -, -, hf, he⟩ := Errors.met
  refine ⟨reciprocal, root, d, rest, κ, T, M, φ, .replicate _ (.replicate 256 0), z, r, y, rho, z', ?_, P, keeps, kin, near, eφ,
    List.length_replicate, fun v => ?_, ⟨List.length_replicate, fun j hj v hv => ?_⟩, hf, he⟩
  · rw [s]; exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp; omega)
  · dsimp only
    rw [sum_eq_zero fun i _ => by
      rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact i.divNat.isLt), List.getElem_replicate]; simp]
    exact (zero_pow two_ne_zero).trans_le (by positivity)
  · rw [getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate] at hv
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    rw [Vector.getElem_replicate, abs_zero]
    exact add_nonneg (by positivity) (Int.fdiv_nonneg (List.sum_nonneg fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      positivity) (by norm_num))

end Refine.Glaze.Play
