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

theorem chal_challenge (E : Env) (ct : Bytes) : ∃ n : Int, 0 ≤ n ∧ n ≤ 39 ∧ Sig.IsChallenge n (E.sib ct) := by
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

theorem polys_bound {x : Nat → Int} (hx : Short x) {i : Nat} (hi : i < 8) (j : Nat) (hj : j < 256) :
    -2 ≤ (polys x i).coeff j ∧ (polys x i).coeff j ≤ 2 := by
  unfold polys; rw [Sig.NP.coeff_ofCoeffs _ hj]; exact hx _ (by omega)

/-- Row i of t_0. -/
def lowT (k : Key) (i : Nat) : Sig.NP Int := Sig.NP.ofCoeffs fun m => (MLDSA.power2Round (k.t.getD (256 * i + m) 0).val).2
theorem approx_eq (A : Mat) (k : Key) (x : Nat → Int) (ht : tOf A x = k.t) (c : Sig.NP Int) {i : Nat} (hi : i < 4) :
    Sig.Assemble.approx A (fun i => ofInts fun j => k.t1 i j) (toq c) (fun l n => (c * polys x l).coeff n) i
      = toq (c * (lowT k i - polys x (4 + i))) := by
  have g : ∀ j, j < 256 → k.t.getD (256 * i + j) 0 = (abar A (polysQ x) i).coeff j := fun j hj => by
    rw [← ht, tOf, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
  have e1 : (ofInts fun j => ((k.t1 i j : Nat) : Int)) = ofInts fun j => (MLDSA.power2Round (coef (abar A (polysQ x) i) j)).1 :=
    Sig.Assemble.ofInts_congr fun j hj => by
      have p := (MLDSA.power2Round_spec (coef (abar A (polysQ x) i) j)).2.2.2.1
      unfold Key.t1; rw [g j hj]
      show (((MLDSA.power2Round (coef (abar A (polysQ x) i) j)).1.toNat : Nat) : Int) % _ = _
      rw [Int.toNat_of_nonneg p]
  have e0 : (Sig.NP.ofCoeffs fun j => (MLDSA.power2Round (coef (abar A (polysQ x) i) j)).2) = lowT k i :=
    Sig.NP.ext_coeff fun j hj => by
      unfold lowT; rw [Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj, g j hj]; rfl
  have e2 := split_row (abar A (polysQ x) i)
  rw [e0] at e2
  generalize lowT k i = T0 at e2 ⊢
  have e3 := Sig.Assemble.approx_identity A (fun l => ofInts (c * polys x l).coeff) (fun _ => 0) (fun _ => 0) (polysQ x) (toq c) 0
    (polysQ x (4 + i)) _ (toq T0) i (fun l _ => by rw [ofInts_coeff, toq_mul, toq_polys]; grind) e2
  have z0 : matVec A (fun _ => (0 : Rq)) i = 0 := by
    unfold matVec; rw [Sig.sumTo_congr (g := fun _ => 0) fun _ _ => by grind]; exact Sig.sumTo_zero_fun _
  unfold Sig.Assemble.approx
  rw [toq_mul, toq_sub, toq_polys]
  simp only [e1]
  rw [e3, z0]; grind
theorem hint_use (u : Int) (h : -159822 ≤ u ∧ u ≤ 159822) :
    MLDSA.useHint 95232 (Sig.Assemble.hintBit (u % 8380417) 0) (u % 8380417) = 0 := by
  have r : (0 ≤ u % 8380417 ∧ u % 8380417 ≤ 159822) ∨ (8220595 ≤ u % 8380417 ∧ u % 8380417 < 8380417) := by omega
  generalize u % 8380417 = v at r
  have d := MLDSA.decompose_cases Sig.Assemble.valid v
  rw [show v % 8380417 = v by omega] at d
  unfold Sig.Assemble.hintBit
  rcases MLDSA.useHint_cases 95232 (MLDSA.highBits 95232 v != 0) v with h | h | h
  · rw [h.2]; simpa using h.1
  · have n : MLDSA.highBits 95232 v ≠ 0 := by simpa using h.1
    have := h.2.1
    have e : MLDSA.highBits 95232 v = 43 := by omega
    rw [h.2.2, e]; decide
  · have n : MLDSA.highBits 95232 v ≠ 0 := by simpa using h.1
    have := h.2.1
    have e : MLDSA.highBits 95232 v = 1 := by omega
    rw [h.2.2, e]; decide
theorem hint_far (u : Int) (h : -159822 ≤ u ∧ u ≤ 159822) (s : Sig.Assemble.hintBit (u % 8380417) 0 = true) : 95232 < u.natAbs := by
  have d := MLDSA.decompose_cases Sig.Assemble.valid (u % 8380417)
  have n : MLDSA.highBits 95232 (u % 8380417) ≠ 0 := by simpa [Sig.Assemble.hintBit] using s
  omega
theorem gap_bound (k : Key) {x : Nat → Int} (hx : Short x) {c : Sig.NP Int} {n : Int} (hn : n ≤ 39) (hc : Sig.IsChallenge n c)
    {i : Nat} (hi : i < 4) (j : Nat) :
    -159822 ≤ (c * (lowT k i - polys x (4 + i))).coeff j ∧ (c * (lowT k i - polys x (4 + i))).coeff j ≤ 159822 := by
  have hb := Sig.challenge_mul_abs_le (b := 4098) (s := lowT k i - polys x (4 + i)) hc (fun m hm => by
    have a := polys_bound hx (i := 4 + i) (by omega) m hm
    have b := MLDSA.power2Round_spec ((k.t.getD (256 * i + m) 0).val : Int)
    have e : (lowT k i - polys x (4 + i)).coeff m = (lowT k i).coeff m - (polys x (4 + i)).coeff m := rfl
    rw [e]; unfold lowT; rw [Sig.NP.coeff_ofCoeffs _ hm]; omega) j
  omega
theorem weight_mono {h h' : Nat → Nat → Bool} (m : ∀ i j, i < 4 → h i j = true → h' i j = true) :
    Sig.Encode.weight h ≤ Sig.Encode.weight h' := by
  have : ∀ n, n ≤ 4 → Sig.Encode.weightTo h n ≤ Sig.Encode.weightTo h' n := fun n hn => by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have a := ih (by omega)
      have b : (Sig.Encode.ones (h n)).length ≤ (Sig.Encode.ones (h' n)).length := by
        unfold Sig.Encode.ones
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        exact List.countP_mono_left fun j _ => m n j (by omega)
      simp only [Sig.Encode.weightTo]; omega
  rw [Sig.Encode.weight_eq, Sig.Encode.weight_eq]; exact this 4 (Nat.le_refl _)
/-- The hints of the signature with the nonce 0. -/
noncomputable def zeroHint (A : Mat) (k : Key) (x : Nat → Int) (c : Sig.NP Int) : Nat → Nat → Bool :=
  Sig.Assemble.hOf A (fun i => ofInts fun j => k.t1 i j) (toq c) (fun l n => (c * polys x l).coeff n) fun _ _ => 0
theorem zeroHint_weight (A : Mat) (k : Key) (x : Nat → Int) (hx : Short x) (ht : tOf A x = k.t) (hh : k.Hinted) {c : Sig.NP Int} {n : Int}
    (hn : n ≤ 39) (hc : Sig.IsChallenge n c) : Sig.Encode.weight (zeroHint A k x c) ≤ 80 := by
  refine Nat.le_trans (weight_mono fun i j hi s => ?_) (hh c n hn hc)
  unfold zeroHint Sig.Assemble.hOf at s
  rw [approx_eq A k x ht c hi, Sig.Assemble.coef_toq] at s
  have f := hint_far _ (gap_bound k hx hn hc hi j) s
  have z := Sig.challenge_mul_abs_le (b := 2) hc (polys_bound hx (i := 4 + i) (by omega)) j
  have e : (c * (lowT k i - polys x (4 + i))).coeff j = (c * lowT k i).coeff j - (c * polys x (4 + i)).coeff j := by
    generalize lowT k i = a; generalize polys x (4 + i) = b
    rw [show c * (a - b) = c * a - c * b by grind]; rfl
  refine _root_.decide_eq_true ?_
  show 95154 ≤ ((c * lowT k i).coeff j).natAbs
  omega

theorem sigW1_zero (E : Env) (k : Key) (x : Nat → Int) (hx : Short x) (ht : tOf (E.xa k.ρ) x = k.t) (hh : k.Hinted) (y : Y) :
    let σ := Sig.Encode.sigEncode ((bytesOf y).take 32) (fun l n => (E.chal y * polys x l).coeff n) (zeroHint (E.xa k.ρ) k x (E.chal y))
    Sig.Encode.sigC σ = (bytesOf y).take 32 ∧
      ∃ w, sigW1 E k σ = some w ∧ Sig.Encode.w1Encode w = Sig.Encode.w1Encode fun _ _ => 0 := by
  intro σ
  have hl : ((bytesOf y).take 32).length = 32 := by rw [List.length_take, length_bytesOf]; omega
  obtain ⟨n, n0, hn, hc⟩ := chal_challenge E ((bytesOf y).take 32)
  have hw := zeroHint_weight (E.xa k.ρ) k x hx ht hh (c := E.chal y) hn hc
  have hz : ∀ l j, l < 4 → -78 ≤ (E.chal y * polys x l).coeff j ∧ (E.chal y * polys x l).coeff j ≤ 78 := fun l j hl => by
    have := Sig.challenge_mul_abs_le (b := 2) hc (polys_bound hx (i := l) (by omega)) j
    unfold Env.chal; omega
  obtain ⟨e1, e2, h', e3, e4⟩ := Sig.Encode.sig_roundtrip _ (fun l n => (E.chal y * polys x l).coeff n) _ hl
    (fun _ m => bytesOf_isBytes y _ (List.mem_of_mem_take m)) hw
  have ez : ∀ l j, l < 4 → j < 256 → Sig.Encode.sigZ σ l j = (E.chal y * polys x l).coeff j :=
    fun l j hl hj => (e2 l j hl hj).2 (by have := hz l j hl; omega)
  have sz : Sig.Assemble.ShortZ (Sig.Encode.sigZ σ) := fun l hl j hj => by
    have := hz l j hl
    rw [ez l j hl hj, Sig.Assemble.norm_centred _ (by omega)]; omega
  refine ⟨e1, _, by unfold sigW1; rw [if_pos ⟨Sig.Encode.length_sigEncode _ _ _ hw, sz⟩, e3]; rfl, ?_⟩
  refine Sig.Encode.w1Encode_congr fun i j hi hj => ?_
  unfold Sig.Assemble.useHints
  rw [Sig.Assemble.approx_congr _ _ _ ez, e4 i j hi hj, show Sig.Encode.sigC σ = _ from e1]
  show MLDSA.useHint 95232 (zeroHint (E.xa k.ρ) k x (E.chal y) i j) (coef (Sig.Assemble.approx _ _ (toq (E.chal y)) _ i) j) = 0
  unfold zeroHint Sig.Assemble.hOf
  rw [approx_eq _ k x ht _ hi, Sig.Assemble.coef_toq]
  exact hint_use _ (gap_bound k hx (c := E.chal y) hn hc hi j)

theorem length_le_sum {msgs : List Bytes} {m : Bytes} (h : m ∈ msgs) : m.length ≤ (msgs.map List.length).sum := by
  induction msgs with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp only [List.map_cons, List.sum_cons]; omega

theorem fresh (msgs : List Bytes) : List.replicate ((msgs.map List.length).sum + 1) 0 ∉ msgs := fun h => by
  have := length_le_sum h; rw [List.length_replicate] at this; omega

theorem sign_supp {k : Key} {M : Bytes} {F : Y → Bytes} {τ : Table Bytes Y} {r}
    (h : (((muProg k M).bind fun μ => (askH (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0)).map fun y => (M, F y)).run
      (lazy (univ Y)) τ).Supp r) : ∃ tr μ y, r.1 = (M, F y) ∧ look r.2 k.pk = some tr ∧ look r.2 (bytesOf tr ++ M) = some μ ∧
    look r.2 (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0) = some y := by
  simp only [muProg, askH, Prog.bind, Prog.map, run] at h
  obtain ⟨r1, h1, h⟩ := supp_bind h
  obtain ⟨r2, h2, h⟩ := supp_bind h
  obtain ⟨r3, h3, h⟩ := supp_bind h
  rw [supp_pure h]
  have a := lazy_supp h1; have b := lazy_supp h2; have c := lazy_supp h3
  exact ⟨r1.1, r2.1, r3.1, rfl, c.2 _ _ (b.2 _ _ a.1), c.2 _ _ b.1, c.1⟩
theorem verify_one {E : Env} {k : Key} {M σ : Bytes} {tr μ y : Y} {w} {τ : Table Bytes Y} (c1 : Sig.Encode.sigC σ = (bytesOf y).take 32)
    (c2 : sigW1 E k σ = some w) (c3 : Sig.Encode.w1Encode w = Sig.Encode.w1Encode fun _ _ => 0) (l1 : look τ k.pk = some tr)
    (l2 : look τ (bytesOf tr ++ M) = some μ) (l3 : look τ (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0) = some y) :
    ((verifyProg E k M σ).run (lazy (univ Y)) τ).Pr (·.1) = 1 := by
  unfold verifyProg Dist.Pr
  rw [c2]
  simp only [muProg, askH, Prog.bind, Prog.map, run, E_bind, c3]
  rw [E_lazy_some l1, E_lazy_some l2, E_lazy_some l3]
  simp [c1]
noncomputable def zeroSig (E : Env) (k : Key) (x : Nat → Int) (y : Y) : Bytes :=
  Sig.Encode.sigEncode ((bytesOf y).take 32) (fun l n => (E.chal y * polys x l).coeff n) (zeroHint (E.xa k.ρ) k x (E.chal y))
theorem signZero_eq (E : Env) (k : Key) (x : Nat → Int) (msgs : List Bytes) : signZero E k x msgs =
    (muProg k (List.replicate ((msgs.map List.length).sum + 1) 0)).bind fun μ =>
      (askH (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0)).map fun y => (List.replicate ((msgs.map List.length).sum + 1) 0, zeroSig E k x y) := by
  unfold signZero zeroSig zeroHint
  with_reducible rfl

end E2E.PL

namespace E2E
open MM Skel Skel.Dist Skel.Prog PL
theorem hopZ : StmtZ := by
  intro E k x msgs τ hx ht hh r h
  rw [signZero_eq] at h
  obtain ⟨tr, μ, y, e, l1, l2, l3⟩ := sign_supp h
  have Z : Sig.Encode.sigC (zeroSig E k x y) = (bytesOf y).take 32 ∧ ∃ w, sigW1 E k (zeroSig E k x y) = some w ∧
      Sig.Encode.w1Encode w = Sig.Encode.w1Encode fun _ _ => 0 := by unfold zeroSig; exact sigW1_zero E k x hx ht hh y
  obtain ⟨c1, w, c2, c3⟩ := Z
  rw [e]
  exact ⟨fresh msgs, verify_one c1 c2 c3 l1 l2 l3⟩

end E2E
