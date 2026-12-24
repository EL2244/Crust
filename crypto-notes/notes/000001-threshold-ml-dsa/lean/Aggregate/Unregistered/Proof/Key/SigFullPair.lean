import Aggregate.Unregistered.Proof.Key.Sig
import Aggregate.Unregistered.Proof.Key.SigFullAssert
import Aggregate.Unregistered.Proof.Key.SigFullCnt
import Aggregate.Unregistered.Proof.Key.SigFullRunA
import Aggregate.Unregistered.Proof.Key.SigFullRunB
import Aggregate.Unregistered.Proof.Key.SigFullRunC
import Aggregate.Unregistered.Proof.Key.SigFullRunD
import Aggregate.Unregistered.Proof.Key.SigFullRunE
import Aggregate.Unregistered.Proof.Key.SigFullRunF

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

theorem dm_full (i : ℕ) (h1 : 1024 ≤ i) (h2 : i < 7154) : dm i = 18446744073709551615 := by
  unfold dm
  rw [if_neg (by omega), if_pos h2]; rfl

def start (k : ℕ) : ℕ := if k = 0 then 0 else 24 * (k + 1)

theorem units_shape : (pair0 ++ pair2 ++ u3).zipIdx.all
    (fun x => Nat.beq x.1.t0 (start x.2) && Nat.beq x.1.rc.length 24 && Nat.ble x.2 8) = true := by decide +kernel

theorem units_len : (pair0 ++ pair2 ++ u3).length = 9 := by decide +kernel

theorem at_unit (k : ℕ) (hk : k ≤ 8) (j : ℕ) : (1121 + 600 * k ≤ ix j ∧ ix j < 1121 + 600 * k + 600) ↔
    (j < 6400 ∧ start k ≤ j % 256 ∧ j % 256 < start k + 24) := by
  have hq : j < 6400 → j / 256 < 25 := by omega
  have := ix_cases j
  unfold start
  generalize j / 256 = q at this hq
  have hr : (j < 256 → j % 256 = j) := by omega
  generalize j % 256 = r at this hr
  rcases this with g | g | g | g | g | g | g | g | g | g | g | g | g | g | g | g <;> split_ifs <;> omega

theorem at_one (j : ℕ) : (6546 ≤ ix j ∧ ix j < 6546 + 600) ↔ (j < 6400 ∧ 24 ≤ j % 256 ∧ j % 256 < 24 + 24) := by
  rcases ix_cases j with g | g | g | g | g | g | g | g | g | g | g | g | g | g | g | g <;> omega

theorem units_tri : ∀ (us : List Call) (k : ℕ),
    (∀ x ∈ us.zipIdx k, inputKnown ix dm (1121 + 600 * x.2) x.1 = true ∧ x.1.t0 = start x.2 ∧ x.1.rc.length = 24 ∧
      x.2 ≤ 8) → Tri (KK ix dm (1121 + 600 * k)) (KK ix dm (1121 + 600 * (k + us.length))) fun z => ∀ u ∈ us, u.Ok 8 z
  | [], k, _ => (Tri.refl _).congr (by simp)
  | u :: us, k, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h (u, k) (by simp)
    have t1 := unit_tri ix dm (1121 + 600 * k) u h3 h1 (fun j => by rw [h2]; exact at_unit k h4 j)
      (fun i a b => dm_full i (by omega) (by simp only at h4; omega))
      (by rw [h2]; unfold start; simp only at h4 ⊢; split_ifs <;> omega)
    have t2 := units_tri us (k + 1) fun x hx => h x (by simp [hx])
    rw [show 1121 + 600 * (k + 1) = 1121 + 600 * k + 600 by omega] at t2
    rw [show k + (u :: us).length = k + 1 + us.length by simp only [List.length_cons]; omega]
    exact (t1.comp t2).congr (by simp)

structure Defs (z : ℕ → W) : Prop where
  glue : ∀ x ∈ glueRows, x.Ok z
  units : ∀ u ∈ pair0 ++ pair2 ++ u3, u.Ok 8 z
  tsel : ∀ x ∈ tselRows, x.Ok z
  one : (u1 []).Ok 8 z
  xmu : ∀ x ∈ xmuRows, x.Ok z
  cnt : ∀ x ∈ cntRows, x.Ok z
  th : ∀ x ∈ step2 sLF, x.Ok z
  bf : ∀ x ∈ step3 sLF, x.Ok z
  floyd : ∀ x ∈ floydRows, x.Ok z
  dec : ∀ x ∈ decodeList, x.Ok z
  count : ∀ x ∈ countRows, x.Ok z

theorem defs_tri : Tri (KK ix dm 1024) (KK ix dm 8029) Defs := by
  have t1 : Tri (KK ix dm 1024) (KK ix dm 1121) _ := group_tri ix dm 1024 ix_inj glue_run
  have t2 := units_tri (pair0 ++ pair2 ++ u3) 0 fun x hx => by
    have h := List.all_eq_true.1 units_shape x hx
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨List.all_eq_true.1 units_in x hx, h.1.1, h.1.2, h.2⟩
  rw [units_len, show 1121 + 600 * 0 = 1121 from rfl, show 1121 + 600 * (0 + 9) = 6521 from rfl] at t2
  have t3 : Tri (KK ix dm 6521) (KK ix dm 6546) _ := group_tri ix dm 6521 ix_inj tsel_run
  have t4 : Tri (KK ix dm 6546) (KK ix dm 7146) _ :=
    unit_tri ix dm 6546 (u1 []) rfl u1_in at_one (fun i a b => dm_full i (by omega) (by omega)) (by decide)
  have t5 : Tri (KK ix dm 7146) (KK ix dm 7154) _ := group_tri ix dm 7146 ix_inj xmu_run
  have t6 : Tri (KK ix dm 7154) (KK ix dm 7218) _ := group_tri ix dm 7154 ix_inj cnt_run
  have t7 : Tri (KK ix dm 7218) (KK ix dm 7239) _ := group_tri ix dm 7218 ix_inj th_run
  have t8 : Tri (KK ix dm 7239) (KK ix dm 7358) _ := group_tri ix dm 7239 ix_inj bf_run
  have t9 : Tri (KK ix dm 7358) (KK ix dm 7528) _ := group_tri ix dm 7358 ix_inj floyd_run
  have t10 : Tri (KK ix dm 7528) (KK ix dm 7992) _ := group_tri ix dm 7528 ix_inj dec_run
  have t11 : Tri (KK ix dm 7992) (KK ix dm 8029) _ := group_tri ix dm 7992 ix_inj count_run
  exact (t1.comp (t2.comp (t3.comp (t4.comp (t5.comp (t6.comp (t7.comp (t8.comp (t9.comp (t10.comp t11)))))))))).congr
    fun z => ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

theorem lin_ok (e : WordExpr) (z : ℕ → W) : (lin e).Ok z ↔ e.eval z &&& low 49 = 0 := by
  rw [lin, pushW_ok, eval_kc, BitVec.and_self, show (0 : W) &&& low 49 = 0 from BitVec.zero_and, eq_comm]

theorem floyd_iff (z : ℕ → W) : (∀ x ∈ floydRows, x.Ok z) ↔ (∀ x ∈ step4 sLF.proj, x.Ok z) ∧
    (linCol sLF.proj).eval z &&& low 49 = 0 ∧ (linSp sLF.proj).eval z &&& low 49 = 0 ∧
    (linSign sLF.proj).eval z &&& low 49 = 0 := by
  simp only [floydRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
    lin_ok]

theorem check_iff (z : ℕ → W) : pairCirc.check z ↔ (∀ u ∈ pair0 ++ pair2 ++ u3, u.Ok 8 z) ∧ (u1 []).Ok 8 z ∧
    (∀ x ∈ row0 [], x.Ok z) ∧ (∀ x ∈ glueAnds, x.Ok z) ∧ (∀ x ∈ selAnds, x.Ok z) ∧ (∀ x ∈ step1 sLF, x.Ok z) ∧
    (∀ x ∈ step2 sLF, x.Ok z) ∧ (∀ x ∈ step3 sLF, x.Ok z) ∧ (∀ x ∈ floydRows, x.Ok z) ∧
    (∀ x ∈ decodeList, x.Ok z) ∧ ∀ x ∈ countList, x.Ok z := by
  obtain ⟨m1, e1⟩ := linear_spec _ (pre_masked []) (linCol sL.proj) 49 (by norm_num)
  obtain ⟨m2, e2⟩ := linear_spec _ m1 (linSp sL.proj) 49 (by norm_num)
  obtain ⟨-, e3⟩ := linear_spec _ m2 (linSign sL.proj) 49 (by norm_num)
  have hb : (∀ x ∈ b3Ands, x.Ok z) ↔ (∀ x ∈ decodeList, x.Ok z) ∧ ∀ x ∈ countList, x.Ok z := by
    rw [← decodeAnds_eq, ← countAnds_eq]
    exact List.forall_mem_append
  rw [CCirc.check, Sig.pair_rows, Sig.pair_units, Sig.pair_tl, pairUp_ok, ands, List.forall_mem_append (l₁ := andsA []), hb,
    andsA, e3, e2, e1, floyd_iff, sL_eq, sibAnds8, show tl = 8 from rfl]
  simp only [List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, ⟨⟨⟨⟨⟨⟨e, f⟩, g⟩, ⟨⟨h, i⟩, j⟩, k⟩, l⟩, m⟩, n⟩, o⟩ =>
      ⟨⟨⟨a, c⟩, d⟩, b, e, f, g, h, i, j, ⟨k, l, m, n⟩, o⟩,
    fun ⟨⟨⟨a, c⟩, d⟩, b, e, f, g, h, i, j, ⟨k, l, m, n⟩, o⟩ =>
      ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, ⟨⟨⟨⟨⟨⟨e, f⟩, g⟩, ⟨⟨h, i⟩, j⟩, k⟩, l⟩, m⟩, n⟩, o⟩⟩

theorem check_of_defs (z : ℕ → W) (d : Defs z) (hx : ∀ k n, k < 6 → n < 256 → xB z k n = true → kP z k n = 0)
    (hh : weight (hB z) ≤ ω) (w : Fin 6 → Fin 256 → ℤ) (c : Fin 256 → ℤ) (hw : Agrees z w)
    (hc : sibCap Shake.shake256 264
      (Shake.shake256 (bytesToBits (trB z ++ w1Encode fun k n => useHint (hB z k n) (w k n))) 48) = some c) :
    pairCirc.check z := by
  obtain ⟨h0, h1⟩ := List.forall_mem_append.1 d.glue
  have hg := glue_of z (fun g hg => h1 _ (List.mem_map.2 ⟨g, List.mem_range.2 hg, rfl⟩)) hx
  have hs := sel_zero z h0
  have hsel : ∀ x ∈ selAnds, x.Ok z := by
    rw [selAnds_eq, List.forall_mem_append, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨d.tsel, d.xmu⟩, cap_of z hs⟩
  obtain ⟨hu, hu3⟩ := List.forall_mem_append.1 d.units
  rw [← w1B_eq z (glueAnds_ok z hg) w hw, Sig.pair_ct z (List.forall_mem_append.1 hu).2, sibCap,
    stream_eq z hs hsel d.one hu3, sL_eq] at hc
  rw [← hintCount_eq] at hh
  exact (check_iff z).2 ⟨d.units, d.one, h0, hg, hsel, step1_of z d.cnt (nacc_of_some sLF z hc), d.th, d.bf, d.floyd,
    d.dec, count_of z d.count hh⟩

end Aggregate.Circuit.Unregistered.SigFull
