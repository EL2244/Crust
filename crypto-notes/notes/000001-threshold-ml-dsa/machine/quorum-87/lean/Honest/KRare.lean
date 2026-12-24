import Honest.KMain
import Honest.Rare
/-! Honest key generation, with the rare events and the key read from the streams. -/
namespace E2E.Hon
open Lean.Grind MM MM.Pg Fields Classical
open Sig (iv sumTo)
open Sig.Circ (numN bit)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Par.rounds Par.log
noncomputable section

theorem bit_eq {a y r : FP} (e : y = a * a) (h0 : a ≠ 0) (hr : r = LK.lowRoot y) : decide (a = r) = bitOf a := by
  have nz : LK.NzSquare y := ⟨fun z => h0 (by rw [e] at z; grind), a, e.symm⟩
  have f := (LK.root_facts nz).2.1
  unfold bitOf
  rw [← e, ← hr] at *
  refine decide_eq_decide.2 ⟨fun x => ?_, fun x => ?_⟩
  · rw [x]; exact Field.mul_inv_cancel f
  · have := Field.mul_inv_cancel f; grind
theorem bit_zero (b : Bool) : (bit b : FP) = 0 ↔ b = false := by
  cases b
  · simp [bit, iv]
  · simp only [bit, iv, if_pos]; exact ⟨fun x => absurd x.symm LK.one_ne, fun x => by cases x⟩
theorem iv_one (p : Prop) [Decidable p] : (iv p : FP) = 1 ↔ p := by
  unfold iv
  by_cases c : p
  · simp [c]
  · rw [if_neg c]; exact ⟨fun x => absurd x LK.one_ne, fun x => absurd x c⟩
theorem sum_nat (f : Nat → Nat) : ∀ n, ((List.range n).map f).sum = sumTo n f
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_nat f n]; simp [sumTo]
theorem nat_congr {f g : Nat → Nat} : ∀ {n}, (∀ i, i < n → f i = g i) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | n + 1, e => by
    show sumTo n f + f n = sumTo n g + g n
    rw [nat_congr fun i hi => e i (by omega), e n (by omega)]
def val3 (a b c : Bool) : Nat := a.toNat + 2 * b.toNat + 4 * c.toNat
theorem trip_val (b : Nat → Bool) (j : Nat) :
    ((List.range 3).map fun t => 2 ^ t * (b (3 * j + t)).toNat).sum = val3 (b (3 * j)) (b (3 * j + 1)) (b (3 * j + 2)) := by
  show 2 ^ 0 * (b (3 * j + 0)).toNat + (2 ^ 1 * (b (3 * j + 1)).toNat + (2 ^ 2 * (b (3 * j + 2)).toNat + 0)) = _
  unfold val3; rw [Nat.add_zero]; omega
theorem zero_iff (a b c : Bool) : (bit c * (bit a + bit b) : FP) = 0 ↔ val3 a b c < 5 := by
  have o := LK.one_ne; have t := LK.two_ne
  cases a <;> cases b <;> cases c <;> simp only [Sig.Circ.bit_true, Sig.Circ.bit_false] <;>
    first | exact ⟨fun _ => by decide, fun _ => by grind⟩ | exact ⟨fun x => absurd x (by grind), fun x => absurd x (by decide)⟩
theorem five_val : ∀ a b c : Bool, val3 a b c < 5 → (LK.five a b c).val = val3 a b c := by decide
theorem q2_eq (R : Par) (j : Nat) : R.layout.q2 j = XP.emb (nat j) := by
  unfold Layout.q2 Par.layout; dsimp only
theorem gam_agree {x y : Nat → Int} (e : ∀ n, n < 3840 → x n = y n) : rowL.Gam x = rowL.Gam y ∧ rowL.Gam1 x = rowL.Gam1 y := by
  have p : ∀ i, i < 15 → polys x i = polys y i := fun i hi => Sig.NP.ext_coeff fun j hj => by
    unfold polys; rw [Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]; exact e _ (by omega)
  exact ⟨Sig.sumTo_congr (n := 15) fun i hi => by rw [p i hi], Sig.sumTo_congr (n := 7) fun i hi => by rw [p i (by omega)]⟩
theorem test_agree {x y : Nat → Int} (e : ∀ n, n < 3840 → x n = y n) (h : Nat) : testSum x h = testSum y h := by
  have v : testVal x = testVal y := by
    funext n
    have q : pairSq x = pairSq y := by funext m; unfold pairSq; rw [(gam_agree e).1]
    unfold testVal; rw [q, (gam_agree e).1, (gam_agree e).2]
  unfold testSum; rw [v]

attribute [local irreducible] List.range play Par.zp PE.secP
section
variable {zp : Nat → FP} {s : Pl → FP} {R : Par} {w : Ix → FP} (hs : ∀ n, n < 22628 → s (.src n) = dealtK R w n)
  (o1 : ∀ n, n < 22628 → zp n = s (.src n) * s (.src n)) (nz : ∀ n, n < 22628 → dealtK R w n ≠ 0)
include hs o1 nz
theorem bits_eq {n : Nat} (hn : n < 22628) : LK.bitOf zp s n = bitOf (dealtK R w n) := by
  unfold LK.bitOf
  rw [hs n hn]
  exact bit_eq (by rw [o1 n hn, hs n hn]) (nz n hn) rfl
theorem squares {n : Nat} (hn : n < 22628) : LK.NzSquare (zp n) :=
  ⟨fun z => nz n hn (by rw [o1 n hn, hs n hn] at z; grind), _, (o1 n hn).symm⟩
theorem trip_eq {j : Nat} (hj : j < 6500) :
    val3 (LK.bitOf zp s (3 * j)) (LK.bitOf zp s (3 * j + 1)) (LK.bitOf zp s (3 * j + 2)) = tripK R w j := by
  unfold tripK
  rw [trip_val fun n => bitOf (dealtK R w n), bits_eq hs o1 nz (n := 3 * j) (by omega), bits_eq hs o1 nz (n := 3 * j + 1) (by omega),
    bits_eq hs o1 nz (n := 3 * j + 2) (by omega)]
theorem kept_eq (b2 : ∀ j, j < 6500 → zp (22628 + j) = bit (LK.bitOf zp s (3 * j + 2)) * (bit (LK.bitOf zp s (3 * j)) + bit (LK.bitOf zp s (3 * j + 1)))) :
    ((List.range 6500).filter fun j => decide (zp (22628 + j) = 0)) = keptK R w := by
  unfold keptK
  refine List.filter_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [b2 j hj, ← trip_eq hs o1 nz hj]
  exact decide_eq_decide.2 (zero_iff _ _ _)
theorem cands_eq (b8 : ∀ c, c < 92 → zp (38099 + c) = iv (numN (LK.candB (LK.bitOf zp s) c) 34 < 16291530649)) :
    ((List.range 92).filter fun c => decide (zp (38099 + c) = 1)) = (List.range 92).filter fun c => candK R w c < 16291530649 := by
  refine List.filter_congr fun c hc => ?_
  have hc := List.mem_range.1 hc
  have e : numN (LK.candB (LK.bitOf zp s) c) 34 = candK R w c := by
    unfold candK numN
    rw [sum_nat]
    refine nat_congr fun t ht => ?_
    show 2 ^ t * (LK.bitOf zp s (19500 + 34 * c + t)).toNat = _
    rw [bits_eq hs o1 nz (by omega)]
  rw [b8 c hc, e]
  exact decide_eq_decide.2 (iv_one _)
theorem key_eq (b2 : ∀ j, j < 6500 → zp (22628 + j) = bit (LK.bitOf zp s (3 * j + 2)) * (bit (LK.bitOf zp s (3 * j)) + bit (LK.bitOf zp s (3 * j + 1))))
    (many : 3840 ≤ (keptK R w).length) {n : Nat} (hn : n < 3840) : LK.keyI (LK.trOf zp (LK.bitOf zp s)) n = keyK R w n := by
  have j : LK.jOf zp n = (keptK R w).getD n 0 := by
    rw [← kept_eq hs o1 nz b2]
    unfold LK.jOf pairNo
    exact congrArg (fun l => List.getD l n 0) (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)
  have lt := LK.jOf_lt zp n
  have sp : tripK R w ((keptK R w).getD n 0) < 5 := by
    have l : n < (keptK R w).length := by omega
    unfold keptK at l ⊢
    exact of_decide_eq_true (LK.getD_filter_spec (List.range 6500) (fun j => decide (tripK R w j < 5)) l)
  have e := trip_eq hs o1 nz lt
  unfold LK.keyI LK.trOf keyK
  rw [if_pos hn, five_val _ _ _ (by rw [e, j]; exact sp), e, j]
end

theorem coin_val {R : Par} (h : R.Ok) [PE.Plain R] {c0 : List Common} {s : Id → Val → FP} {u : Id → Val → Fq}
    {a : Val → FP} {b : Val → Fq} (D : Ck.Data R c0 s u a b) : R.coinAt c0 (R.k + 4) = R.layout.elt 2 a := by
  have z := PE.k_range (R := R)
  refine Ck.val_at XP 0 ((Layout.fit_elt (L := R.layout) D.cut_fit 2).congr (sh' := fun i => R.layout.elt 2 (s i))
    fun i _ => (Ck.cut_agree (c0 := c0) i).2 2) (fun i hi k hk' => ?_)
    (PE.distinct_sub h (lt_P_q (Nat.le_refl 256)).1 (PE.D_nodup h) (PE.D_sub h)) (by have := PE.D_len h; omega)
  have e := D.entD 2 (by omega) i hi
  rw [show R.k + 2 * 2 = R.k + 4 by omega] at e
  rw [e, Nat.zero_add]; unfold PE.entOf
  rw [D.take_len (by omega), if_neg (by omega), if_neg (fun x => x hi), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  exact PE.Snd.coords_getD _ _ hk'

variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hk : R.kind = .keygen)
theorem dealtK_eq (n : Nat) : dealtK R ω.1 n = valP R ω (.inl n) :=
  lsum_congr fun i _ => congrArg (ptP i ^ (n % R.wd) * ·) (dpoly_reads (stP ω) (reads_p ω i) false (n / R.wd) 0)
include h hk
theorem sec_dealt {n : Nat} (hn : n < 31850) : PE.secP R ω (stAt R A ω key sd 22) (.inl n) = dealtK R ω.1 n := by
  rw [dealtK_eq]
  exact secP_eq A ω key sd h hk (by omega) (show n < R.c1 by unfold Par.c1 Par.nsm Par.M2; omega)
theorem coin_K : R.coinAt (play R A ω key sd 22).cs 19 = eltAt XP (dealtK R ω.1) (31814 + 24) := by
  haveI := PE.Plain.of_kg hk
  have cv := coin_val h.1 (dataC A ω key sd h hk)
  rw [PE.k_kg hk, ← cs_take R A ω key sd (show 21 ≤ 22 by omega), PE.coinAt_take (by omega)] at cv
  refine cv.trans (XP.ofCoords_congr fun k hk' => ?_)
  have k8 : k < 12 := Setting.dimP ▸ hk'
  rw [← sec_dealt A ω key sd h hk (by omega)]
  refine congrArg (fun n => PE.secP R ω (stAt R A ω key sd 22) (.inl n)) ?_
  show 22628 + 9186 + 12 * min 2 (2 * 972 + 2 * 338 + 3) + k % 12 = 31814 + 24 + k
  omega
omit h in
theorem rows_K : (∀ j, j < 22628 → R.zp (play R A ω key sd 21).cs j = (comAt R A ω key sd 1).sum.p.getD j 0) ∧
    (∀ j, j < 6500 → R.zp (play R A ω key sd 21).cs (22628 + j) = (comAt R A ω key sd 2).sum.p.getD j 0) ∧
    ∀ j, j < 92 → R.zp (play R A ω key sd 21).cs (38099 + j) = (comAt R A ω key sd 8).sum.p.getD j 0 := by
  obtain ⟨⟨a0, l0⟩, ⟨a1, l1⟩, a7, l7⟩ := lens_at
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := row_K A ω key sd hk (r := 0) (j := j) (by omega) (by omega); rwa [a0, Nat.zero_add] at this
  · have := row_K A ω key sd hk (r := 1) (j := j) (by omega) (by omega); rwa [a1] at this
  · have := row_K A ω key sd hk (r := 7) (j := j) (by omega) (by omega); rwa [a7] at this
omit h hk in
theorem rare_core {zp z1 z2 z8 : Nat → FP} {s : Pl → FP} {w : Ix → FP} (T : AllTrue s ((keygen realC).log zp) zp 0)
    (hs : ∀ n, n < 22628 → s (.src n) = dealtK R w n) (hf : ¬ FewK R w) (r0 : ∀ j, j < 22628 → zp j = z1 j)
    (r2 : ∀ j, j < 6500 → zp (22628 + j) = z2 j) (r7 : ∀ j, j < 92 → zp (38099 + j) = z8 j) :
    ((∀ n, n < 22628 → z1 n ≠ 0) ∧ 3840 ≤ ((List.range 6500).filter fun j => z2 j = 0).length ∧
      73 ≤ ((List.range 92).filter fun j => z8 j = 1).length) ∧ ∀ n, n < 3840 → LK.keyI (LK.trOf zp (LK.bitOf zp s)) n = keyK R w n := by
  have nz : ∀ n, n < 22628 → dealtK R w n ≠ 0 := fun n hn e => hf (.inl ⟨n, hn, e⟩)
  have many : 3840 ≤ (keptK R w).length := Nat.le_of_not_lt fun e => hf (.inr (.inl e))
  have enough := Nat.le_of_not_lt fun e => hf (.inr (.inr (.inl e)))
  obtain ⟨o1, o2⟩ := LK.opens T
  obtain ⟨b2, b8⟩ := o2 fun n hn => squares hs o1 nz hn
  refine ⟨⟨fun n hn e => (squares hs o1 nz hn).1 ((r0 n hn).trans e), ?_, ?_⟩, fun n hn => key_eq hs o1 nz b2 many hn⟩
  · rw [← kept_eq hs o1 nz b2, List.filter_congr (q := fun j => decide (z2 j = 0)) fun j hj => by rw [r2 j (List.mem_range.1 hj)]] at many
    exact many
  · rw [← cands_eq hs o1 nz b8, List.filter_congr (q := fun j => decide (z8 j = 1)) fun j hj => by rw [r7 j (List.mem_range.1 hj)]] at enough
    exact enough
theorem src_K (n : Nat) (hn : n < 22628) : PE.sOf R (stAt R A ω key sd 22) ω (.src n) = dealtK R ω.1 n := by
  unfold PE.sOf keygenPlace
  exact sec_dealt A ω key sd h hk (by omega)
theorem core_K (hf : ¬ FewK R ω.1) : ((∀ n, n < 22628 → (comAt R A ω key sd 1).sum.p.getD n 0 ≠ 0) ∧
    3840 ≤ ((List.range 6500).filter fun j => (comAt R A ω key sd 2).sum.p.getD j 0 = 0).length ∧
    73 ≤ ((List.range 92).filter fun j => (comAt R A ω key sd 8).sum.p.getD j 0 = 1).length) ∧ ∀ n, n < 3840 →
    LK.keyI (LK.trOf (R.zp (play R A ω key sd 21).cs) (LK.bitOf (R.zp (play R A ω key sd 21).cs)
      (PE.sOf R (stAt R A ω key sd 22) ω))) n = keyK R ω.1 n := by
  obtain ⟨r0, r2, r7⟩ := rows_K A ω key sd hk
  exact rare_core (z1 := fun n => (comAt R A ω key sd 1).sum.p.getD n 0)
    (z2 := fun n => (comAt R A ω key sd 2).sum.p.getD n 0) (z8 := fun n => (comAt R A ω key sd 8).sum.p.getD n 0)
    (PE.good_true hk (good_K A ω key sd h hk)) (src_K A ω key sd h hk) hf r0 r2 r7
theorem rare_not (hf : ¬ FewK R ω.1) : ¬ RareK R A ω key sd := by
  obtain ⟨c1, c2, c8⟩ := (core_K A ω key sd h hk hf).1
  rw [← cs_get R A ω key sd (show 1 < 22 by omega)] at c1
  rw [← cs_get R A ω key sd (show 2 < 22 by omega)] at c2
  rw [← cs_get R A ω key sd (show 8 < 22 by omega)] at c8
  have cv := coin_K A ω key sd h hk
  have f4 : ∀ j, 1 ≤ j → j ≤ 338 → eltAt XP (dealtK R ω.1) (31814 + 24) ≠ XP.emb (nat j) :=
    fun j j1 j2 e => hf (.inr (.inr (.inr ⟨j, j1, j2, e⟩)))
  rw [← cv] at f4
  unfold RareK
  generalize (play R A ω key sd 22).cs = cs at c1 c2 c8 f4 ⊢
  intro hr
  rcases hr with ⟨n, hn, e⟩ | e | e | ⟨j, j1, j2, e⟩
  · exact c1 n hn e
  · exact Nat.not_le_of_lt e c2
  · exact Nat.not_le_of_lt e c8
  · exact f4 j j1 j2 (e.trans (q2_eq R j))
theorem facts_K (hf : ¬ FewK R ω.1) : ¬ RareK R A ω key sd ∧ ∀ n, n < 3840 →
    LK.keyI (LK.trOf (R.zp (play R A ω key sd 21).cs) (LK.bitOf (R.zp (play R A ω key sd 21).cs)
      fun x => PE.secP R ω (stAt R A ω key sd 22) (keygenPlace x))) n = keyK R ω.1 n := by
  have e := (core_K A ω key sd h hk hf).2
  unfold PE.sOf at e
  exact ⟨rare_not A ω key sd h hk hf, e⟩
theorem out_true (hf : ¬ FewK R ω.1) : OutK R A ω key sd (keyK R ω.1) := by
  haveI := PE.Plain.of_kg hk
  obtain ⟨hr, ek⟩ := facts_K A ω key sd h hk hf
  have S := struct_K A ω key sd h hk hr
  have g := good_K A ω key sd h hk
  obtain ⟨F, e⟩ := PE.out_fit h.1 (by rw [hk]; decide) S ω g
  rw [hon_eq h] at F e
  obtain ⟨v1, v2, v3, v4⟩ := vals_out (PE.good_vals hk S g)
  rw [(gam_agree ek).1] at v2
  rw [test_agree ek] at v3 v4
  refine ⟨?_, fun n hn => ek n hn ▸ short_keyI _ n hn, ?_⟩
  · unfold val; rw [shr_K A ω key sd h hk, e]; exact F
  · unfold val; rw [shr_K A ω key sd h hk, e, PE.outOn_kg hk, PE.outK_p, PE.plc_kg]
    exact ⟨fun n hn => ek n hn ▸ v1 n hn, v2, v3, v4⟩
omit h hk in
theorem trueK : TrueK := fun _ A ω key sd h hk hf =>
  ⟨passes_K A ω key sd h hk (facts_K A ω key sd h hk hf).1, out_true A ω key sd h hk hf⟩
end
end E2E.Hon
