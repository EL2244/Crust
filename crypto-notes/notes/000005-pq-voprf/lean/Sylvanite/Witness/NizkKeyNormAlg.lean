import Sylvanite.Witness.NizkForge
import Sylvanite.Witness.ClientAlgebra
/-!
A table that meets every constraint of the key proof although the key has no witness: the squared
norm of `P_v` is just above `q`, so it is small modulo `q`. Its projection fits in the width that
the encoding allows. Only the test on the norm of `z` refuses it.
-/
open Finset Matrix
namespace Sylvanite.Witness.Cheat
open Nizk Nizk.KeyLayout Math.PkCert Params _root_.Sylvanite.Neg
variable {P : Params}

/-- The same layout with `q` added to the norm bound of group 1. -/
def wrapped (L : KeyLayout P) : KeyLayout P :=
  { L with C := { L.C with g₁ := { L.C.g₁ with F2 := L.C.g₁.F2 + P.q } } }

/-- The constraints are taken modulo `q`, so they do not change. -/
theorem cons_wrapped (L : KeyLayout P) (K) : (wrapped L).cons K = L.cons K := by
  have : (wrapped L).grpCons (wrapped L).C.g₁ (.inr ∘ .inl) (wrapped L).go₁ (wrapped L).bo₁ =
      L.grpCons L.C.g₁ (.inr ∘ .inl) L.go₁ L.bo₁ := by
    have e : (((wrapped L).C.g₁.F2 : ℤ) : ZMod P.q) = (L.C.g₁.F2 : ℤ) := by simp [wrapped]
    unfold grpCons
    rw [e]; rfl
  unfold KeyLayout.cons
  rw [this]; rfl

/-- `holds_table` from the facts that it uses. -/
theorem holds_of_test {L : KeyLayout P} {St} {key : St → P.FullKey} {st} (w y) (ok : L.Ok)
    (hE : w.Encrypts (key st)) (H : L.C.Test w) : (L.quad key).Holds st (L.table w y) := by
  have l := L.bits_le
  have l' := L.le_bo₀
  have e₁ : L.bo₁ = L.bo₀ + bl P L.C.g₀ := rfl
  have e₂ : L.bo₂ = L.bo₀ + (bl P L.C.g₀ + bl P L.C.g₁) := add_assoc ..
  have f₁ : L.go₁ = L.go₀ + gl P L.C.g₀ := rfl
  have f₂ : L.go₂ = L.go₀ + (gl P L.C.g₀ + gl P L.C.g₁) := add_assoc ..
  have f₃ : L.yo = L.go₂ + gl P L.C.g₂ := rfl
  have hp := fun a => (funext (eltOf_table w y ok) ▸ prod_eltOf ok (L.table w y) a :
    ∀ c < P.N / 2, _ = L.hat c (elt (WitQ.ofWit w) a) * L.hat _ (elt (WitQ.ofWit w) a))
  simp only [holds_iff, KeyLayout.cons, List.forall_mem_append, consSub_iff, consU_iff ok, consV_iff ok,
    consBit_iff, witQ_table w y ok]
  refine ⟨⟨⟨⟨⟨⟨fun b j hj => ?_, fun i j c _ => ?_⟩, fun i j c _ => ?_⟩,
    grp_complete ok (fun a => ?_) (fun j hj => ?_) (fun p hj => ?_) H.1⟩,
    grp_complete ok (fun a => hp _) (fun j hj => ?_) (fun p hj => ?_) H.2.1⟩,
    grp_complete ok (fun a => hp _) (fun j hj => ?_) (fun p hj => ?_) H.2.2⟩, fun p h1 h2 => ?_⟩
  · rw [WitQ.ofWit, Math.PkCert.coeff_map, Params.incl, coeff_incl P.hN (s_pos P) _ j hj, map_zero]
  · rw [hE.1]; simp [WitQ.ofWit, mul_apply]
  · rw [hE.2]
    simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, Params.PkWit.diag, of_apply,
      mul_apply, transpose_apply, map_add, map_sum, map_mul, smul_eq_mul, eq_comm (a := i),
      WitQ.ofWit]
    split_ifs <;> simp
  · cases a <;> exact hp _
  · rw [unroll_mid w y (by omega), glue_left _ _ hj]
  · rw [unroll_bits w y (by omega), glue_left _ _ hj]
  · rw [f₁, add_assoc, unroll_mid w y (by omega), glue_right, glue_left _ _ hj]; rfl
  · rw [e₁, add_assoc, unroll_bits w y (by omega), glue_right, glue_left _ _ hj]; rfl
  · rw [f₂, add_assoc, add_assoc, unroll_mid w y (by omega), glue_right, glue_right, glue_left _ _ hj]
  · rw [e₂, add_assoc, add_assoc, unroll_bits w y (by omega), glue_right, glue_right, glue_left _ _ hj]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [unroll_bits w y h2]
    unfold glue
    split_ifs <;> first | exact grpBits_sq .. | simp

variable (col : Fin P.m) (v : P.Rz)

/-- All zero but one entry of `P_v`. -/
noncomputable def longWit : P.PkWit :=
  ⟨0, 0, Matrix.of fun i c => if (i, c) = (col, (0, col)) then v else 0, 0⟩

noncomputable def longKey : P.PubMat := ⟨0, 0, (longWit col v).Pv.map P.red⟩

theorem longWit_encrypts (A) : (longWit col v).Encrypts ⟨longKey col v, A⟩ := by
  constructor
  · simp [longKey, longWit]
  · ext i c; simp [longKey, longWit, PkWit.diag]

/-- The numbers that the table needs. -/
structure Wraps (L : KeyLayout P) (v : P.Rz) : Prop where
  g₀ : (0 ≤ L.C.g₀.F2 ∧ L.C.g₀.F2 < 2 ^ L.C.g₀.fb) ∧
    ∀ i < P.N / 2, 0 ≤ L.C.g₀.bd i ∧ L.C.g₀.bd i < 2 ^ L.C.g₀.nb
  g₁ : L.C.g₁.spectral = false ∧ 0 ≤ L.C.g₁.F2 + P.q - nsq v ∧
    L.C.g₁.F2 + P.q - nsq v < 2 ^ L.C.g₁.fb
  g₂ : L.C.g₂.spectral = false ∧ 0 ≤ L.C.g₂.F2 ∧ L.C.g₂.F2 < 2 ^ L.C.g₂.fb
  width : ∑ j, |coeff v j| < 2 ^ (L.zb - 1) ∧ 2 ^ L.zb < P.q ∧ 1 ≤ L.zb

variable {v} {L : KeyLayout P}

theorem Wraps.test (h : Wraps L v) : (wrapped L).C.Test (longWit col v) := by
  have z : ∀ {ι : Type} [Fintype ι] (E : ι → P.Rz), (∀ a, E a = 0) → cf (Math.PkCert.gram E) = fun _ => 0 :=
    fun E hE => by funext j; simp [Math.PkCert.gram, hE, cf]
  refine ⟨?_, ?_, ?_⟩
  · unfold Grp.Test
    rw [z _ (by rintro (a | a) <;> rfl)]
    simpa [tabSum, wrapped] using ⟨h.g₀.1, fun _ => h.g₀.2⟩
  · have : nsqV (grp₁ (longWit col v).Pv) = nsq v := by
      rw [nsqV, sum_eq_single (col, (0, col))]
      · simp [grp₁, longWit]
      · intro b _ hb
        simp only [grp₁, longWit, of_apply, Prod.mk.eta, if_neg hb]; simp [nsq]
      · simp
    unfold Grp.Test
    rw [cf_gram_zero, this]
    exact ⟨h.g₁.2, fun e => by simp [wrapped, h.g₁.1] at e⟩
  · unfold Grp.Test
    rw [z _ (fun _ => by simp [longWit])]
    exact ⟨by simpa [wrapped] using h.g₂.2, fun e => by simp [wrapped, h.g₂.1] at e⟩

variable (L v) in
/-- The committed table, with the mask zero. -/
noncomputable def longTable : L.Tab := (wrapped L).table (longWit col v) 0

theorem Wraps.holds (h : Wraps L v) (ok : L.Ok) {St} {key : St → P.FullKey} {st A}
    (hk : key st = ⟨longKey col v, A⟩) : (L.quad key).Holds st (longTable col v L) := by
  have := holds_of_test (L := wrapped L) (key := key) (st := st) _ 0 ⟨ok.pow, ok.even, ok.dvd⟩
    (hk ▸ longWit_encrypts col v A) (h.test col)
  rw [holds_iff, cons_wrapped] at this
  exact (L.holds_iff key st _).2 this

theorem Wraps.fits (h : Wraps L v) (ok : L.Ok) {St B} (st : St) (x : Raw B) :
    Fits L.zb fun i : Fin L.J =>
      (Front.ofProj L.guard L.noProj).proj st x (longTable col v L) (Fin.castAdd 0 i) := by
  intro i
  have ok' : (wrapped L).Ok := ⟨ok.pow, ok.even, ok.dvd⟩
  let c : Elem P → P.Rz := fun e => if e = .inr (.inl (col, (0, col))) then v else 0
  have hs : ∀ e j, (L.guard).s st (longTable col v L) (finProdFinEquiv (eIx P e, j)) =
      (coeff (c e) j : ℤ) := fun e j => by
    refine (guard_s (L := wrapped L) _ e j).trans ?_
    rw [longTable, eltOf_table _ _ ok']
    rcases e with (e | e) | e | e <;>
      simp [c, elt, WitQ.ofWit, grp₀, grp₁, longWit, Math.PkCert.coeff_map, Prod.ext_iff]
  have hm : longTable col v L ((L.guard (St := St)).mask i).1 ((L.guard (St := St)).mask i).2 = 0 :=
    (table_mask (L := wrapped L) (St := St) (longWit col v) 0 i).trans Int.cast_zero
  obtain ⟨a, ha, e⟩ : ∃ a : ℤ, |a| ≤ ∑ j, |coeff v j| ∧
      (Front.ofProj L.guard L.noProj).proj st x (longTable col v L) (Fin.castAdd 0 i) = a := by
    refine ⟨∑ j, Sampler.bin1Entry (x.stream 0) (ne P * P.N) i
      (finProdFinEquiv (eIx P (.inr (.inl (col, (0, col)))), j) : Fin _) * coeff v j, ?_, ?_⟩
    · refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      exact (show ∀ a b : Bool, |(a.toNat : ℤ) - b.toNat| ≤ 1 by decide) _ _
    · rw [Front.ofProj_proj]
      simp only [Fin.addCases_left, hm, add_zero]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← (eIx P).sum_comp,
        sum_eq_single (.inr (.inl (col, (0, col))))]
      · simp [hs, c, Raw.bin]
      · intro b _ hb; simp [hs, c, hb]
      · simp
  obtain ⟨h1, h2, h3⟩ := h.width
  have h4 : (2 : ℤ) ^ L.zb = 2 * 2 ^ (L.zb - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h3]
  have h5 : (2 : ℤ) ^ L.zb < P.q := by exact_mod_cast h2
  rw [abs_le] at ha
  have : ((a : ZMod P.q)).valMinAbs = a :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  dsimp only
  rw [e, this]; omega

/-- The key has no short witness, whatever `A`: the constant term of `t V` is too large. -/
theorem longKey_noWitness {F0 F1 F2 : ℕ} {σ₁ σv : ℝ} {a b d x : ℤ} {r : P.Rz}
    (ha : nsq P.t * F1 ≤ a ^ 2) (hb : F2 ≤ b ^ 2) (hd : nsq P.t * nsq r ≤ d ^ 2)
    (h0 : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d)
    (hc : a + b + d < x * coeff P.t 0 ∧ x * coeff P.t 0 + a + b + d < P.q) (A : P.MatA) :
    ¬ ∃ w : P.PkWit, w.Encrypts ⟨longKey col (x + r), A⟩ ∧ Privacy.K1s F0 F1 F2 σ₁ σv w := by
  rintro ⟨w, ⟨-, hV⟩, -, h1, h2, -⟩
  have e := congrFun (congrFun hV col) (0, col)
  simp only [longKey, longWit, Matrix.of_apply, if_true, Matrix.transpose_zero, Matrix.zero_mul,
    zero_add, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, PkWit.diag, smul_eq_mul] at e
  have e' : P.red (x * P.tz + P.tz * r - (P.tz * w.Pv col (0, col) + P.incl (w.kt 0))) = 0 := by
    simp only [map_sub, map_add, map_mul, map_intCast, show P.red P.tz = P.tq from rfl] at e ⊢
    linear_combination P.tq * e + P.red (P.incl (w.kt 0)) * tq_mul_tinv P
  have n1 : nsq (w.Pv col (0, col)) ≤ F1 := by
    have := (Finset.single_le_sum (f := fun c => (nsq (w.Pv col c) : ℝ))
      (fun _ _ => by exact_mod_cast nsq_nonneg _) (Finset.mem_univ (0, col))).trans
      ((Finset.single_le_sum (f := fun i => ∑ c, (nsq (w.Pv i c) : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by exact_mod_cast nsq_nonneg _)
      (Finset.mem_univ col)).trans h1)
    exact_mod_cast this
  have n2 : nsq (w.kt 0) ≤ F2 := by
    have := (Finset.single_le_sum (f := fun b => (nsq (w.kt b) : ℝ))
      (fun _ _ => by exact_mod_cast nsq_nonneg _) (Finset.mem_univ 0)).trans h2
    exact_mod_cast this
  have x1 : |coeff (P.tz * w.Pv col (0, col)) 0| ≤ a := abs_le_of_sq_le_sq' ((coeff_mul_sq_le ..).trans
    (le_trans (by rw [nsq_tz]; gcongr; exact nsq_nonneg _) ha)) h0.1 |> abs_le.2
  have x2 : |coeff (P.incl (w.kt 0)) 0| ≤ b := abs_le_of_sq_le_sq' ((sq_coeff_le_nsq ..).trans
    (by rw [nsq_incl]; omega)) h0.2.1 |> abs_le.2
  have x3 : |coeff (P.tz * r) 0| ≤ d := abs_le_of_sq_le_sq' ((coeff_mul_sq_le ..).trans
    (by rwa [nsq_tz])) h0.2.2 |> abs_le.2
  have t0 : coeff P.tz 0 = coeff P.t 0 := by
    have := coeff_slot P.hN (incl P.hN P.t) ⟨0, s_pos P⟩ 0
    rw [slot_incl, if_pos rfl] at this
    exact this.symm
  have z := congrArg (coeff · 0) e'
  simp only [_root_.Sylvanite.Neg.coeff_map, map_sub, map_add, Pi.sub_apply, Pi.add_apply, map_zero, Pi.zero_apply,
    coeff_intCast_mul, t0, eq_intCast, Int.cast_id] at z
  rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  rw [abs_le] at x1 x2 x3
  have := Int.le_of_dvd (by omega) z
  omega

theorem ofList_cons (x : ℤ) (l : List ℤ) : (ofList P.N (x :: l) : P.Rz) = x + ofList P.N (0 :: l) := by
  refine coeff.injective (funext fun i => ?_)
  have one : coeff (x : P.Rz) i = if i = 0 then x else 0 := by
    rw [← mul_one (x : P.Rz), coeff_intCast_mul, ← map_one (AdjoinRoot.of _), coeff_of]; simp
  simp only [map_add, Pi.add_apply, one, ofList, coeff_ofCoeff]
  obtain ⟨_ | i, hi⟩ := i
  · simp
  · simp [Fin.ext_iff]

end Sylvanite.Witness.Cheat
