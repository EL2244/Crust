import Faest.Proof.HashLin
/-! QuickSilver identities. -/
namespace Faest
open UPoly
namespace Ctx
variable (C : Ctx)

/-- `A_j`: the hash of coefficient `j` of the constraint polynomials -/
def coefHash (pk : PK C.P) (V w : Vector C.K C.P.ell) (ch2 : C.Ch2) (j : Nat) : C.K :=
  C.zkHash ch2 ((C.polys pk V w).map (·.getD j 0)) 0

theorem low7_eq (p : List C.K) (Δ : C.K) : C.low7 p Δ =
    0 + p.getD 0 0 * Δ ^ 0 + p.getD 1 0 * Δ ^ 1 + p.getD 2 0 * Δ ^ 2 + p.getD 3 0 * Δ ^ 3
      + p.getD 4 0 * Δ ^ 4 + p.getD 5 0 * Δ ^ 5 + p.getD 6 0 * Δ ^ 6 := rfl

theorem horner_zip (s Δ : C.K) (ps : List (List C.K)) (ts : List C.K) (h : ts.length = ps.length) :
    horner s (List.zipWith (fun p t => C.low7 p Δ + t * Δ ^ 7) ps ts) =
      horner s (ps.map (·.getD 0 0)) + horner s (ps.map (·.getD 1 0)) * Δ
      + horner s (ps.map (·.getD 2 0)) * Δ ^ 2 + horner s (ps.map (·.getD 3 0)) * Δ ^ 3
      + horner s (ps.map (·.getD 4 0)) * Δ ^ 4 + horner s (ps.map (·.getD 5 0)) * Δ ^ 5
      + horner s (ps.map (·.getD 6 0)) * Δ ^ 6 + horner s ts * Δ ^ 7 := by
  simp only [horner_eq]
  induction ps generalizing ts with
  | nil => cases ts with
    | nil => simp only [List.zipWith_nil_left, List.map_nil, evalHigh_nil]; grind
    | cons => simp at h
  | cons p ps ih => cases ts with
    | nil => simp at h
    | cons t ts =>
      have h' : ts.length = ps.length := by simpa using h
      simp only [List.zipWith_cons_cons, List.map_cons, evalHigh_cons, ih ts h', List.length_zipWith,
        List.length_map, h', Nat.min_self]
      rw [low7_eq]
      clear ih h h'
      generalize s ^ ps.length = S
      grind only

variable {C}
variable {top : PK C.P → Vector C.K C.P.ell → Vector C.K C.P.ell → List C.K}

theorem owfVerify_unfold (pk : PK C.P) (d : BitVec C.P.ell) (Q : Vector C.K C.P.ell) (qbar : Vector C.K 10)
    (ch2 : C.Ch2) (Δ : C.K) (a : Vector C.K 6) :
    C.owfVerify pk d Q qbar ch2 Δ a =
      C.zkHash ch2 ((C.cons (verifierAlg Δ) pk
        (Vector.ofFn fun i => (Q[i] + .ofBool (d.getLsbD i) * Δ, 1))).map (·.1)) 0
      + (qbar[0] + qbar[1] * Δ + qbar[2] * Δ ^ 2 + qbar[3] * Δ ^ 3 + qbar[4] * Δ ^ 4 + qbar[5] * Δ ^ 5)
      + (a[0] * Δ + a[1] * Δ ^ 2 + a[2] * Δ ^ 3 + a[3] * Δ ^ 4 + a[4] * Δ ^ 5 + a[5] * Δ ^ 6) := by
  have e : C.owfVerify pk d Q qbar ch2 Δ a =
      C.zkHash ch2 ((C.cons (verifierAlg Δ) pk
        (Vector.ofFn fun i => (Q[i] + .ofBool (d.getLsbD i) * Δ, 1))).map (·.1))
        (0 + qbar.getD 0 0 * Δ ^ 0 + qbar.getD 1 0 * Δ ^ 1 + qbar.getD 2 0 * Δ ^ 2
          + qbar.getD 3 0 * Δ ^ 3 + qbar.getD 4 0 * Δ ^ 4 + qbar.getD 5 0 * Δ ^ 5)
      + a.getD 0 0 * Δ ^ 1 + a.getD 1 0 * Δ ^ 2 + a.getD 2 0 * Δ ^ 3 + a.getD 3 0 * Δ ^ 4
      + a.getD 4 0 * Δ ^ 5 + a.getD 5 0 * Δ ^ 6 := rfl
  rw [e, zkHash_add_mask]
  simp only [vec_getD_eq _ _ (by omega : (0:Nat) < 10), vec_getD_eq _ _ (by omega : (1:Nat) < 10),
    vec_getD_eq _ _ (by omega : (2:Nat) < 10), vec_getD_eq _ _ (by omega : (3:Nat) < 10),
    vec_getD_eq _ _ (by omega : (4:Nat) < 10), vec_getD_eq _ _ (by omega : (5:Nat) < 10),
    vec_getD_eq _ _ (by omega : (0:Nat) < 6), vec_getD_eq _ _ (by omega : (1:Nat) < 6),
    vec_getD_eq _ _ (by omega : (2:Nat) < 6), vec_getD_eq _ _ (by omega : (3:Nat) < 6),
    vec_getD_eq _ _ (by omega : (4:Nat) < 6), vec_getD_eq _ _ (by omega : (5:Nat) < 6)]
  grind

/-- (iii) `owfVerify` depends on the masks only through `q̄₀ … q̄₅`. -/
theorem owfVerify_congr_mask (pk : PK C.P) (d : BitVec C.P.ell) (Q : Vector C.K C.P.ell)
    {q q' : Vector C.K 10} (h : ∀ i (hi : i < 6), q[i] = q'[i]) (ch2 : C.Ch2) (Δ : C.K) (a : Vector C.K 6) :
    C.owfVerify pk d Q q ch2 Δ a = C.owfVerify pk d Q q' ch2 Δ a := by
  rw [owfVerify_unfold, owfVerify_unfold, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega)]

/-- (iii) `q̄₀` enters additively. -/
theorem owfVerify_mask0 (pk : PK C.P) (d : BitVec C.P.ell) (Q : Vector C.K C.P.ell)
    {q q' : Vector C.K 10} (h : ∀ i (hi : i < 6), 1 ≤ i → q[i] = q'[i]) (ch2 : C.Ch2) (Δ : C.K)
    (a : Vector C.K 6) :
    C.owfVerify pk d Q q ch2 Δ a + q[0] = C.owfVerify pk d Q q' ch2 Δ a + q'[0] := by
  rw [owfVerify_unfold, owfVerify_unfold, h 1 (by omega) (by omega), h 2 (by omega) (by omega),
    h 3 (by omega) (by omega), h 4 (by omega) (by omega), h 5 (by omega) (by omega)]
  have h1 := GF.add_self q[0]
  have h2 := GF.add_self q'[0]
  grind

theorem owfVerify_mask0_inj (pk : PK C.P) (d : BitVec C.P.ell) (Q : Vector C.K C.P.ell)
    {q q' : Vector C.K 10} (h : ∀ i (hi : i < 6), 1 ≤ i → q[i] = q'[i]) (ch2 : C.Ch2) (Δ : C.K)
    (a : Vector C.K 6) (e : C.owfVerify pk d Q q ch2 Δ a = C.owfVerify pk d Q q' ch2 Δ a) :
    q[0] = q'[0] := by
  have := owfVerify_mask0 pk d Q h ch2 Δ a
  rw [e] at this
  grind

/-- The verifier's value when `Q + dΔ = V + wΔ`. -/
theorem owfVerify_eq (hcs : C.CSComplete top) (pk : PK C.P) {d : BitVec C.P.ell} {Q V w : Vector C.K C.P.ell}
    {Δ : C.K} (hQ : ∀ i (h : i < C.P.ell), Q[i] + .ofBool (d.getLsbD i) * Δ = V[i] + w[i] * Δ)
    (qbar : Vector C.K 10) (ch2 : C.Ch2) (a : Vector C.K 6) :
    C.owfVerify pk d Q qbar ch2 Δ a =
      (C.coefHash pk V w ch2 0 + C.coefHash pk V w ch2 1 * Δ + C.coefHash pk V w ch2 2 * Δ ^ 2
        + C.coefHash pk V w ch2 3 * Δ ^ 3 + C.coefHash pk V w ch2 4 * Δ ^ 4
        + C.coefHash pk V w ch2 5 * Δ ^ 5 + C.coefHash pk V w ch2 6 * Δ ^ 6
        + C.zkHash ch2 (top pk V w) 0 * Δ ^ 7)
      + (qbar[0] + qbar[1] * Δ + qbar[2] * Δ ^ 2 + qbar[3] * Δ ^ 3 + qbar[4] * Δ ^ 4 + qbar[5] * Δ ^ 5)
      + (a[0] * Δ + a[1] * Δ ^ 2 + a[2] * Δ ^ 3 + a[3] * Δ ^ 4 + a[4] * Δ ^ 5 + a[5] * Δ ^ 6) := by
  have e : (Vector.ofFn fun i : Fin C.P.ell => (Q[i] + GF.ofBool (d.getLsbD i) * Δ, 1))
      = Vector.ofFn fun i : Fin C.P.ell => (V[i] + w[i] * Δ, 1) := by
    congr 1; funext i; exact congrArg (·, 1) (hQ i.val i.isLt)
  rw [owfVerify_unfold, e, hcs.eval, zkHash_eq, horner_zip _ _ _ _ _ (hcs.len pk V w),
    horner_zip _ _ _ _ _ (hcs.len pk V w)]
  simp only [coefHash, zkHash_eq]
  grind

theorem bitsToField_getElem (u : BitVec C.P.ell) (i : Nat) (h : i < C.P.ell) :
    (C.bitsToField u)[i] = GF.ofBool (u.getLsbD i) := by
  simp only [bitsToField, Vector.getElem_ofFn]

theorem owfProve_getElem (pk : PK C.P) (w : BitVec C.P.ell) (V : Vector C.K C.P.ell)
    (ubar vbar : Vector C.K 10) (ch2 : C.Ch2) (j : Nat) (hj : j < 7) :
    (C.owfProve pk w V ubar vbar ch2)[j] = C.coefHash pk V (C.bitsToField w) ch2 j
      + ((if j = 0 then 0 else ubar.getD (j - 1) 0) + (if j = 6 then 0 else vbar.getD j 0)) := by
  have e : (Vector.ofFn fun i : Fin C.P.ell => [V[i], GF.ofBool (w.getLsbD i)])
      = Vector.ofFn fun i : Fin C.P.ell => [V[i], (C.bitsToField w)[i]] := by
    congr 1; funext i; simp [bitsToField]
  simp only [owfProve, Vector.getElem_ofFn, coefHash, polys, e]
  rw [zkHash_add_mask]

/-- `(ã₁ … ã₆)` as it appears in a signature -/
abbrev tail6 (a : Vector C.K 7) : Vector C.K 6 := Vector.ofFn fun j => a.getD (j + 1) 0

theorem tail6_getElem (a : Vector C.K 7) (j : Nat) (hj : j < 6) : (tail6 a)[j] = a[j + 1] := by
  simp only [tail6, Vector.getElem_ofFn]; exact vec_getD_eq _ _ _ _

theorem toList_eq_cons_tail6 (a : Vector C.K 7) : a.toList = a[0] :: (tail6 a).toList := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  cases i with
  | zero => simp
  | succ i =>
    have : i < 6 := by simp at h1; omega
    simp only [List.getElem_cons_succ, Vector.getElem_toList, tail6_getElem _ _ this]

/-- (i) completeness of the QuickSilver check. -/
theorem qs_complete_of (hcs : C.CSComplete top) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    {u : BitVec C.P.ell} {Q V : Vector C.K C.P.ell} {qbar ubar vbar : Vector C.K 10} {Δ : C.K}
    (hQ : ∀ i (h : i < C.P.ell), Q[i] = V[i] + Δ * (C.bitsToField u)[i])
    (hq : ∀ i (h : i < 10), qbar[i] = vbar[i] + Δ * ubar[i]) (ch2 : C.Ch2) :
    C.owfVerify pk (C.ext pk.x k ^^^ u) Q qbar ch2 Δ
        (tail6 (C.owfProve pk (C.ext pk.x k) V ubar vbar ch2))
      = (C.owfProve pk (C.ext pk.x k) V ubar vbar ch2)[0] := by
  have h2 : ∀ x : C.K, x + x = 0 := GF.add_self
  rw [owfVerify_eq hcs pk (V := V) (w := C.bitsToField (C.ext pk.x k)) (fun i h => by
    rw [hQ i h, bitsToField_getElem, bitsToField_getElem, BitVec.getLsbD_xor, GF.ofBool_xor]
    have := h2 (Δ * GF.ofBool (u.getLsbD i)); grind),
    zkHash_of_all_zero _ _ (hcs.complete pk V k hk)]
  simp only [tail6_getElem, owfProve_getElem, hq]
  simp [vec_getD_eq]
  generalize C.coefHash pk V _ ch2 = A
  have two : (1 : C.K) + 1 = 0 := h2 1
  grind

theorem qs_complete (hcs : C.CSOK top) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    {u : BitVec C.P.ell} {Q V : Vector C.K C.P.ell} {qbar ubar vbar : Vector C.K 10} {Δ : C.K}
    (hQ : ∀ i (h : i < C.P.ell), Q[i] = V[i] + Δ * (C.bitsToField u)[i])
    (hq : ∀ i (h : i < 10), qbar[i] = vbar[i] + Δ * ubar[i]) (ch2 : C.Ch2) :
    C.owfVerify pk (C.ext pk.x k ^^^ u) Q qbar ch2 Δ
        (tail6 (C.owfProve pk (C.ext pk.x k) V ubar vbar ch2))
      = (C.owfProve pk (C.ext pk.x k) V ubar vbar ch2)[0] := qs_complete_of hcs.toComplete hk hQ hq ch2

/-- (i) `D̃ = Ṽ`. -/
theorem dTilde_complete (ch1 : C.Ch1) (rc : Recon C) {U V : Vector C.K C.P.ell}
    {ubar vbar : Vector C.K 10} {Δ : C.K}
    (hQ : ∀ i (h : i < C.P.ell), rc.Q[i] = V[i] + Δ * U[i])
    (hq : ∀ i (h : i < 10), rc.qbar[i] = vbar[i] + Δ * ubar[i]) :
    C.dTilde ch1 rc Δ (C.voleHash ch1 U ubar) = C.voleHash ch1 V vbar := by
  apply Vector.ext; intro j hj
  simp only [dTilde, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [C.voleHash_add_smul ch1 Δ hQ hq j hj, GF.add_assoc, GF.add_self, GF.add_zero]

theorem dTilde_getElem (ch1 : C.Ch1) (rc : Recon C) (Δ : C.K) (ut : Vector C.K 4) (j : Nat) (hj : j < 4) :
    (C.dTilde ch1 rc Δ ut)[j] = (C.voleHash ch1 rc.Q rc.qbar)[j] + Δ * ut[j] := by
  simp [dTilde]

/-- (ii) On a line `(V + ΔU, v̄ + Δū)` the final check is a degree-7 equation in `Δ`. -/
theorem qs_poly (hcs : C.CSOK top) (pk : PK C.P) (d : BitVec C.P.ell) (V U w : Vector C.K C.P.ell)
    (hw : ∀ i (h : i < C.P.ell), w[i] = U[i] + GF.ofBool (d.getLsbD i))
    (vbar ubar : Vector C.K 10) (ch2 : C.Ch2) (a : Vector C.K 6) (a0 : C.K) :
    ∃ p : List C.K, p.length = 7 ∧ ∀ (Δ : C.K) (Q : Vector C.K C.P.ell) (qbar : Vector C.K 10),
      (∀ i (h : i < C.P.ell), Q[i] = V[i] + Δ * U[i]) → (∀ i (h : i < 6), qbar[i] = vbar[i] + Δ * ubar[i]) →
      C.owfVerify pk d Q qbar ch2 Δ a = a0 →
      evalLow (p ++ [C.zkHash ch2 (top pk V w) 0]) Δ = 0 := by
  let A := C.coefHash pk V w ch2
  refine ⟨[A 0 + vbar[0] + a0, A 1 + vbar[1] + ubar[0] + a[0], A 2 + vbar[2] + ubar[1] + a[1],
    A 3 + vbar[3] + ubar[2] + a[2], A 4 + vbar[4] + ubar[3] + a[3], A 5 + vbar[5] + ubar[4] + a[4],
    A 6 + ubar[5] + a[5]], rfl, fun Δ Q qbar hQ hq e => ?_⟩
  rw [owfVerify_eq hcs.toComplete pk (V := V) (w := w) (fun i h => by rw [hQ i h, hw i h]; grind),
    hq 0 (by omega), hq 1 (by omega), hq 2 (by omega), hq 3 (by omega), hq 4 (by omega), hq 5 (by omega)] at e
  simp only [List.cons_append, List.nil_append, evalLow_cons, evalLow_nil, A]
  have := GF.add_self a0
  grind

/-- (ii) At most 7 points of a line pass the final check if the leading coefficient is non-zero. -/
theorem qs_sound [GF.IsField C.P.lam] (hcs : C.CSOK top) (pk : PK C.P) (d : BitVec C.P.ell)
    (V U w : Vector C.K C.P.ell) (hw : ∀ i (h : i < C.P.ell), w[i] = U[i] + GF.ofBool (d.getLsbD i))
    (vbar ubar : Vector C.K 10) (ch2 : C.Ch2) (a : Vector C.K 6) (a0 : C.K)
    (hne : C.zkHash ch2 (top pk V w) 0 ≠ 0) {l : List C.K} (hl : l.Nodup)
    (h : ∀ Δ ∈ l, ∃ (Q : Vector C.K C.P.ell) (qbar : Vector C.K 10),
      (∀ i (h : i < C.P.ell), Q[i] = V[i] + Δ * U[i]) ∧ (∀ i (h : i < 6), qbar[i] = vbar[i] + Δ * ubar[i]) ∧
      C.owfVerify pk d Q qbar ch2 Δ a = a0) : l.length ≤ 7 := by
  obtain ⟨p, hp, hr⟩ := qs_poly hcs pk d V U w hw vbar ubar ch2 a a0
  have := GF.roots_lt (p := p ++ [C.zkHash ch2 (top pk V w) 0]) ⟨_, by simp, hne⟩ hl (fun Δ hΔ => by
    obtain ⟨Q, q, h1, h2, h3⟩ := h Δ hΔ; exact hr Δ Q q h1 h2 h3)
  simp [hp] at this; omega

end Ctx
end Faest
