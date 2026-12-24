import Model.Stmt
namespace E2E.PL
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
open Sig.Assemble (Rq coef toq ofInts matVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

theorem lazy_supp {X Z : Type} [DecidableEq X] {uY : List Z} {τ : Table X Z} {x : X} {r : Z × Table X Z}
    (h : (lazy uY τ x).Supp r) : look r.2 x = some r.1 ∧ ∀ z y, look τ z = some y → look r.2 z = some y := by
  unfold lazy at h
  split at h
  · rename_i y hy; rw [supp_pure h]; exact ⟨hy, fun _ _ h => h⟩
  · rename_i hn
    obtain ⟨y, _, e⟩ := supp_map h
    rw [e]
    refine ⟨by simp [look], fun z y' hz => ?_⟩
    simp only [look]
    split
    · next e' => rw [e', hz] at hn; cases hn
    · exact hz

theorem length_bytesOf {n : Nat} (y : Fin n → Fin 256) : (bytesOf y).length = n := by simp [bytesOf]

theorem chal_challenge (E : Env) (ct : Bytes) : ∃ n : Int, 0 ≤ n ∧ n ≤ 60 ∧ Sig.IsChallenge n (E.sib ct) := by
  have h := Sig.sampleInBall_challenge
    (fun t => ((bytesOf (E.sb fun i => Fin.ofNat 256 (ct.getD i 0))).getD (t / 8) 0).testBit (t % 8))
    ((bytesOf (E.sb fun i => Fin.ofNat 256 (ct.getD i 0))).drop 8)
  exact ⟨_, by omega, by have := h.2.1; omega, h.1⟩

theorem toq_mul (a b : Sig.NP Int) : toq (a * b) = toq a * toq b := (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _
theorem toq_add (a b : Sig.NP Int) : toq (a + b) = toq a + toq b := (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_add _ _
theorem toq_sub (a b : Sig.NP Int) : toq (a - b) = toq a - toq b := (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_sub _ _
theorem ofInts_coeff (a : Sig.NP Int) : ofInts a.coeff = toq a :=
  Sig.NP.ext_coeff fun j hj => by unfold ofInts; rw [Sig.NP.coeff_ofCoeffs _ hj]; rfl
theorem toq_ofCoeffs (f : Nat → Int) : toq (Sig.NP.ofCoeffs f) = ofInts f :=
  Sig.NP.ext_coeff fun j hj => by
    unfold ofInts; rw [Sig.NP.coeff_ofCoeffs _ hj]
    show ((((Sig.NP.ofCoeffs f).coeff j : Int)) : Sig.Fq) = _
    rw [Sig.NP.coeff_ofCoeffs _ hj]
theorem toq_polys (x : Nat → Int) (i : Nat) : toq (polys x i) = polysQ x i := toq_ofCoeffs _

theorem split_row (T : Rq) : T = ofInts (fun j => (MLDSA.power2Round (coef T j)).1) * 8192 +
    toq (Sig.NP.ofCoeffs fun j => (MLDSA.power2Round (coef T j)).2) := by
  have e8 : (8192 : Rq) = toq (Sig.NP.C 8192) := (Sig.NP.map_C Sig.NP.isHom_intCast 8192).symm
  rw [e8, ← toq_ofCoeffs, ← toq_mul, ← toq_add, ← ofInts_coeff]
  refine (Sig.Assemble.ofInts_coef T).symm.trans (Sig.Assemble.ofInts_congr fun j hj => ?_)
  have e : (Sig.NP.ofCoeffs (fun j => (MLDSA.power2Round (coef T j)).1) * Sig.NP.C 8192 +
      Sig.NP.ofCoeffs fun j => (MLDSA.power2Round (coef T j)).2).coeff j
      = 8192 * (MLDSA.power2Round (coef T j)).1 + (MLDSA.power2Round (coef T j)).2 := by
    rw [Sig.NP.mul_comm]
    show (Sig.NP.C 8192 * _).f j + (Sig.NP.ofCoeffs _).coeff j = _
    rw [Sig.NP.C_mul_f, Sig.NP.coeff_ofCoeffs _ hj]
    show 8192 * (Sig.NP.ofCoeffs _).coeff j + _ = _
    rw [Sig.NP.coeff_ofCoeffs _ hj]
  have s := (MLDSA.power2Round_spec (coef T j)).1
  rw [e]; omega

theorem polys_bound {x : Nat → Int} (hx : Short x) {i : Nat} (hi : i < 15) (j : Nat) (hj : j < 256) :
    -2 ≤ (polys x i).coeff j ∧ (polys x i).coeff j ≤ 2 := by
  unfold polys; rw [Sig.NP.coeff_ofCoeffs _ hj]; exact hx _ (by omega)

theorem hints_zero (A : Mat) (k : Key) (x : Nat → Int) (hx : Short x) (ht : tOf A x = k.t) {c : Sig.NP Int} {n : Int}
    (hn : n ≤ 60) (hc : Sig.IsChallenge n c) {i j : Nat} (hi : i < 8) :
    MLDSA.useHint 261888 false (coef (Sig.Assemble.approx A (fun i => ofInts fun j => k.t1 i j) (toq c)
      (fun l n => (c * polys x l).coeff n) i) j) = 0 := by
  have e1 : (ofInts fun j => ((k.t1 i j : Nat) : Int)) = ofInts fun j => (MLDSA.power2Round (coef (abar A (polysQ x) i) j)).1 :=
    Sig.Assemble.ofInts_congr fun j hj => by
      have : k.t.getD (256 * i + j) 0 = (abar A (polysQ x) i).coeff j := by
        rw [← ht, tOf, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some]
        rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
      have p := (MLDSA.power2Round_spec (coef (abar A (polysQ x) i) j)).2.2.2.1
      unfold Key.t1; rw [this]
      show (((MLDSA.power2Round (coef (abar A (polysQ x) i) j)).1.toNat : Nat) : Int) % _ = _
      rw [Int.toNat_of_nonneg p]
  have e2 := split_row (abar A (polysQ x) i)
  generalize hT0 : (Sig.NP.ofCoeffs fun j => (MLDSA.power2Round (coef (abar A (polysQ x) i) j)).2) = T0 at e2
  have e3 := Sig.Assemble.approx_identity A (fun l => ofInts (c * polys x l).coeff) (fun _ => 0) (fun _ => 0) (polysQ x) (toq c) 0
    (polysQ x (7 + i)) _ (toq T0) i (fun l _ => by rw [ofInts_coeff, toq_mul, toq_polys]; grind) e2
  have z0 : matVec A (fun _ => (0 : Rq)) i = 0 := by
    unfold matVec; rw [Sig.sumTo_congr (g := fun _ => 0) fun _ _ => by grind]; exact Sig.sumTo_zero_fun _
  have e4 : Sig.Assemble.approx A (fun i => ofInts fun j => k.t1 i j) (toq c) (fun l n => (c * polys x l).coeff n) i
      = toq (c * (T0 - polys x (7 + i))) := by
    unfold Sig.Assemble.approx
    rw [toq_mul, toq_sub, toq_polys]
    simp only [e1]
    rw [e3, z0]; grind
  have hb := Sig.challenge_mul_abs_le (b := 4098) (s := T0 - polys x (7 + i)) hc (fun m hm => by
    have a := polys_bound hx (i := 7 + i) (by omega) m hm
    have b := MLDSA.power2Round_spec (coef (abar A (polysQ x) i) m)
    have e : (T0 - polys x (7 + i)).coeff m = T0.coeff m - (polys x (7 + i)).coeff m := rfl
    rw [e, ← hT0, Sig.NP.coeff_ofCoeffs _ hm]; omega) j
  rw [e4, Sig.Assemble.coef_toq]
  generalize (c * (T0 - polys x (7 + i))).coeff j = u at hb
  have d := MLDSA.decompose_cases Sig.Assemble.valid (u % 8380417)
  rcases MLDSA.useHint_cases 261888 false (u % 8380417) with h | h | h
  · rw [h.2]; omega
  · cases h.1
  · cases h.1

theorem weight_none : Sig.Encode.weight (fun _ _ => false) ≤ 75 := by
  have : (List.range 256).filter (fun _ => false) = [] := List.filter_eq_nil_iff.2 (by simp)
  simp [Sig.Encode.weight_eq, Sig.Encode.weightTo, Sig.Encode.ones, this]

theorem sigW1_zero (E : Env) (k : Key) (x : Nat → Int) (hx : Short x) (ht : tOf (E.xa k.ρ) x = k.t) (y : Y) :
    let σ := Sig.Encode.sigEncode ((bytesOf y).take 64) (fun l n => (E.chal y * polys x l).coeff n) fun _ _ => false
    Sig.Encode.sigC σ = (bytesOf y).take 64 ∧
      ∃ w, sigW1 E k σ = some w ∧ Sig.Encode.w1Encode w = Sig.Encode.w1Encode fun _ _ => 0 := by
  intro σ
  have hl : ((bytesOf y).take 64).length = 64 := by rw [List.length_take, length_bytesOf]; omega
  obtain ⟨n, n0, hn, hc⟩ := chal_challenge E ((bytesOf y).take 64)
  have hz : ∀ l j, l < 7 → -120 ≤ (E.chal y * polys x l).coeff j ∧ (E.chal y * polys x l).coeff j ≤ 120 := fun l j hl => by
    have := Sig.challenge_mul_abs_le (b := 2) hc (polys_bound hx (i := l) (by omega)) j
    unfold Env.chal; omega
  obtain ⟨e1, e2, h', e3, e4⟩ := Sig.Encode.sig_roundtrip _ (fun l n => (E.chal y * polys x l).coeff n) _ hl
    (fun _ m => bytesOf_isBytes y _ (List.mem_of_mem_take m)) weight_none
  have ez : ∀ l j, l < 7 → j < 256 → Sig.Encode.sigZ σ l j = (E.chal y * polys x l).coeff j :=
    fun l j hl hj => (e2 l j hl hj).2 (by have := hz l j hl; omega)
  have sz : Sig.Assemble.ShortZ (Sig.Encode.sigZ σ) := fun l hl j hj => by
    have := hz l j hl
    rw [ez l j hl hj, Sig.Assemble.norm_centred _ (by omega)]; omega
  refine ⟨e1, _, by unfold sigW1; rw [if_pos ⟨Sig.Encode.length_sigEncode _ _ _ weight_none, sz⟩, e3]; rfl, ?_⟩
  refine Sig.Encode.w1Encode_congr fun i j hi hj => ?_
  unfold Sig.Assemble.useHints
  rw [Sig.Assemble.approx_congr _ _ _ ez, e4 i j hi hj, show Sig.Encode.sigC σ = _ from e1]
  exact hints_zero _ k x hx ht hn hc hi

theorem length_le_sum {msgs : List Bytes} {m : Bytes} (h : m ∈ msgs) : m.length ≤ (msgs.map List.length).sum := by
  induction msgs with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp only [List.map_cons, List.sum_cons]; omega

theorem fresh (msgs : List Bytes) : List.replicate ((msgs.map List.length).sum + 1) 0 ∉ msgs := fun h => by
  have := length_le_sum h; rw [List.length_replicate] at this; omega

theorem signZero_supp {E : Env} {k : Key} {x : Nat → Int} {msgs : List Bytes} {τ : Table Bytes Y} {r}
    (h : ((signZero E k x msgs).run (lazy (univ Y)) τ).Supp r) : ∃ tr μ y,
    r.1 = (List.replicate ((msgs.map List.length).sum + 1) 0,
      Sig.Encode.sigEncode ((bytesOf y).take 64) (fun l n => (E.chal y * polys x l).coeff n) fun _ _ => false) ∧
    look r.2 k.pk = some tr ∧ look r.2 (bytesOf tr ++ r.1.1) = some μ ∧
    look r.2 (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0) = some y := by
  simp only [signZero, muProg, askH, Prog.bind, Prog.map, run] at h
  obtain ⟨r1, h1, h⟩ := supp_bind h
  obtain ⟨r2, h2, h⟩ := supp_bind h
  obtain ⟨r3, h3, h⟩ := supp_bind h
  rw [supp_pure h]
  have a := lazy_supp h1; have b := lazy_supp h2; have c := lazy_supp h3
  exact ⟨r1.1, r2.1, r3.1, rfl, c.2 _ _ (b.2 _ _ a.1), c.2 _ _ b.1, c.1⟩
theorem verify_one {E : Env} {k : Key} {M σ : Bytes} {tr μ y : Y} {w} {τ : Table Bytes Y} (c1 : Sig.Encode.sigC σ = (bytesOf y).take 64)
    (c2 : sigW1 E k σ = some w) (c3 : Sig.Encode.w1Encode w = Sig.Encode.w1Encode fun _ _ => 0) (l1 : look τ k.pk = some tr)
    (l2 : look τ (bytesOf tr ++ M) = some μ) (l3 : look τ (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0) = some y) :
    ((verifyProg E k M σ).run (lazy (univ Y)) τ).Pr (·.1) = 1 := by
  unfold verifyProg Dist.Pr
  rw [c2]
  simp only [muProg, askH, Prog.bind, Prog.map, run, E_bind, c3]
  rw [E_lazy_some l1, E_lazy_some l2, E_lazy_some l3]
  simp [c1]

end E2E.PL

namespace E2E
open MM Skel Skel.Dist Skel.Prog PL
theorem hopZ : StmtZ := by
  intro E k x msgs τ hx ht r h
  obtain ⟨tr, μ, y, e, l1, l2, l3⟩ := signZero_supp h
  obtain ⟨c1, w, c2, c3⟩ := sigW1_zero E k x hx ht y
  refine ⟨by rw [e]; exact fresh msgs, ?_⟩
  rw [e] at l2 ⊢
  exact verify_one c1 c2 c3 l1 l2 l3

end E2E
