import Selection.Proof.Sdith.Constraints
/-! The values of signer and verifier as functions of the streams. -/
namespace Selection.Sdith
open Faest Seeds
open Eval (ev ev_bind ev_pure)
variable {P : Params}

abbrev Streams := Nat → Nat → Word 1144

def rOf (leaves : Leaves P) : Streams := fun e j => (leaves.map stream).getD (j * P.tau + e) 0
def uOf (P : Params) (r : Streams) : Word 1144 := total P.N (r 0)
def auxOf (P : Params) (r : Streams) : Vector (Word 1144) (P.tau - 1) := .ofFn fun e => uOf P r + total P.N (r (e + 1))
def vOf (P : Params) (r : Streams) : Vector K 1144 :=
  .ofFn fun l => total P.tau fun e => total P.N fun j => times ((r e j).bit l) (omega P e j)
def qOf (r : Streams) (i : Indices P) (aux : Vector (Word 1144) (P.tau - 1)) : Vector K 1144 :=
  .ofFn fun l => total P.tau fun e =>
    total P.N (fun j => times ((r e j).bit l) (omega P e j + omega P e (i.get e))) +
      if e = 0 then 0 else times ((aux.getD (e - 1) 0).bit l) (omega P e (i.get e))

def lift {n : Nat} (u : Word n) (l : Nat) : K := .ofBool (u.bit l)

def gOf (F : Constraints) (w : Vector K 5) (V : Nat → K) : Poly :=
  F.eval Poly.const fun l => ⟨[lift (witness w) l, V (144 + l)]⟩

def alphas (F : Constraints) (w : Vector K 5) (u : Word 1144) (V : Nat → K) : Vector K 4 :=
  .ofFn fun k => (gOf F w V).coeff (k + 1) + (if k ≤ 2 then packed (lift u) k else 0) +
    if 1 ≤ k then packed V (k - 1) else 0

section
variable (f : Fns P) (pk : PK) (salt : Block) (coms : Vector Com P.leaves)

def mOf (aux : Vector (Word 1144) (P.tau - 1)) : Vector (Word 1000) 144 :=
  ev (S := O P) f (checkMatrix (ev (S := O P) f (auxDigest salt coms aux)))

def pubOf (y : Masked P) (base : Vector K 144) : Pub P :=
  ⟨pk, salt, coms, y, base, ev (S := O P) f (linesDigest (ev (S := O P) f (auxDigest salt coms y.aux)) y base)⟩

def fOf (pub : Pub P) : Constraints := ev (S := O P) f (constraints pub.pk pub.hLines)

def signerPub (w : Vector K 5) (r : Streams) : Pub P :=
  let M := mOf f salt coms (auxOf P r)
  pubOf f pk salt coms ⟨auxOf P r, checkBits M (uOf P r), witness w + (uOf P r).part 144 616⟩
    (check M ((vOf P r).getD · 0))

def verifierPub (i : Indices P) (r : Streams) (y : Masked P) : Pub P :=
  pubOf f pk salt coms y (check (mOf f salt coms y.aux) ((qOf r i y.aux).getD · 0) +
    .ofFn fun row => times (y.plain.bit row) (delta i))

theorem ev_prove (w leaves) : ev (S := O P) f (prove pk w salt leaves) =
    let pub := signerPub f pk salt (leaves.map commitment) w (rOf leaves)
    (pub, alphas (fOf f pub) w (uOf P (rOf leaves)) ((vOf P (rOf leaves)).getD · 0)) := by
  simp only [prove, ev_bind, ev_pure]; rfl

theorem ev_recompute (i z c y free) : ev (S := O P) f (recompute pk salt i z c y free) =
    let leaves := (ev (S := O P) f (expand salt (openingOf i z c (.replicate _ (.replicate _ 0))))).2
    let pub := verifierPub f pk salt (leaves.map commitment) i (rOf leaves) y
    (pub, #v[firstCoefficient (fOf f pub) (delta i) y.wit ((qOf (rOf leaves) i y.aux).getD · 0) free,
      free[0], free[1], free[2]]) := by
  simp only [recompute, ev_bind]
  generalize ev (S := O P) f (expand salt _) = E
  obtain ⟨_, leaves⟩ := E
  rfl
end

/-- The streams agree at the open leaves. -/
def SameOpen (i : Indices P) (r r' : Streams) : Prop := ∀ e < P.tau, ∀ j < P.N, j ≠ i.get e → r e j = r' e j

theorem lift_add {n : Nat} (a b : Word n) (l : Nat) : lift (a + b) l = lift a l + lift b l := ofBool_bit_add a b l

theorem aux_getD (r : Streams) {e : Nat} (he : e < P.tau) (h0 : e ≠ 0) :
    (auxOf P r).getD (e - 1) 0 = uOf P r + total P.N (r e) := by
  rw [auxOf, getD_ofFn _ _ (by omega)]
  simp only [show e - 1 + 1 = e by omega]

theorem getD_ge {n l : Nat} (v : Vector K n) (h : ¬l < n) : v.getD l 0 = 0 := by
  simp [Vector.getD, h]

theorem total_lin (n : Nat) (c : K) (s A B : Nat → K) :
    total n (fun j => s j * (A j + c * B j)) = total n (fun j => s j * A j) + c * total n fun j => s j * B j := by
  rw [← total_mul, ← total_add]
  exact total_congr fun j _ => by grind

theorem q_eq {i : Indices P} {r r' : Streams} (h : SameOpen i r' r) (l : Nat) :
    (qOf r' i (auxOf P r)).getD l 0 = (vOf P r).getD l 0 + delta i * lift (uOf P r) l := by
  by_cases hl : l < 1144
  · rw [qOf, vOf, getD_ofFn _ _ hl, getD_ofFn _ _ hl, GF.mul_comm, delta, ← total_mul, ← total_add]
    refine total_congr fun e he => ?_
    have : total P.N (fun j => times ((r' e j).bit l) (omega P e j + omega P e (i.get e))) =
        total P.N (fun j => times ((r e j).bit l) (omega P e j)) + omega P e (i.get e) * lift (total P.N (r e)) l := by
      rw [lift, ofBool_bit_total, ← total_mul, ← total_add]
      refine total_congr fun j hj => ?_
      simp only [times_eq]
      by_cases e' : j = i.get e
      · rw [e']; grind
      · rw [h e he j hj e']; grind
    simp only [this]
    split
    · subst e; rw [uOf]; grind
    · rw [aux_getD r he (by assumption), times_eq, ofBool_bit_add]; simp only [lift]; grind
  · have : (uOf P r).bit l = false := BitVec.getLsbD_of_ge _ _ (by omega)
    rw [getD_ge _ hl, getD_ge _ hl, lift, this, GF.ofBool_false, GF.mul_zero, GF.add_zero]

theorem lift_checkBits (M : Vector (Word 1000) 144) (u : Word 1144) {row : Nat} (h : row < 144) :
    lift (checkBits M u) row = (check M (lift u))[row] := by
  simp only [lift, checkBits, Word.bit, getLsbD_bvOfFn, h, decide_true, Bool.true_and, GF.ofBool_xor, check,
    Vector.getElem_ofFn, dot_eq_parity, ofBool_parity, vec_getD_eq _ _ h, Fin.getElem_fin]
  refine congrArg _ (total_congr fun c hc => ?_)
  rw [times_eq, GF.ofBool_and]
  simp [Word.part, hc]

theorem check_lin (M : Vector (Word 1000) 144) (A B : Nat → K) (c : K) {row : Nat} (h : row < 144) :
    (check M fun l => A l + c * B l)[row] = (check M A)[row] + c * (check M B)[row] := by
  simp only [check, Vector.getElem_ofFn, times_eq, total_lin]
  generalize (total 1000 _ : K) = x
  generalize (total 1000 _ : K) = y
  grind

theorem packed_lin (A B : Nat → K) (c : K) (k : Nat) :
    packed (fun l => A l + c * B l) k = packed A k + c * packed B k := total_lin ..

theorem check_base (M : Vector (Word 1000) 144) (V : Nat → K) (Δ : K) (u : Word 1144) :
    check M (fun l => V l + Δ * lift u l) + (.ofFn fun row => times ((checkBits M u).bit row) Δ) = check M V := by
  ext row hr : 1
  rw [Vector.getElem_add, check_lin _ _ _ _ hr, Vector.getElem_ofFn, times_eq, ← lift_checkBits M u hr, lift]
  generalize (check M V)[row] = a
  generalize GF.ofBool _ = b
  grind

theorem verifierPub_mk (f : Fns P) (pk salt coms) (i : Indices P) (r aux plain wit) :
    verifierPub f pk salt coms i r ⟨aux, plain, wit⟩ = pubOf f pk salt coms ⟨aux, plain, wit⟩
      (check (mOf f salt coms aux) ((qOf r i aux).getD · 0) + .ofFn fun row => times (plain.bit row) (delta i)) := rfl

theorem signerPub_masked (f : Fns P) (pk salt coms w r) : (signerPub f pk salt coms w r).masked =
    ⟨auxOf P r, checkBits (mOf f salt coms (auxOf P r)) (uOf P r), witness w + (uOf P r).part 144 616⟩ := rfl

/-- `q = V + Δ u` -/
def OnLine (q V : Vector K 1144) (Δ : K) (u : Word 1144) : Prop := ∀ l, q.getD l 0 = V.getD l 0 + Δ * lift u l

theorem OnLine.check {q V Δ u} (h : OnLine q V Δ u) (M : Vector (Word 1000) 144) :
    check M (q.getD · 0) + (.ofFn fun row => times ((checkBits M u).bit row) Δ) = check M (V.getD · 0) := by
  rw [funext h, check_base]

theorem pub_eq (f : Fns P) (pk salt coms w) {i : Indices P} {r r' : Streams} (h : SameOpen i r' r) :
    verifierPub f pk salt coms i r' (signerPub f pk salt coms w r).masked = signerPub f pk salt coms w r := by
  rw [signerPub_masked, verifierPub_mk, OnLine.check (q_eq h), signerPub]

theorem alphas_zero (F w u V) : (alphas F w u V)[0] = (gOf F w V).coeff 1 + packed (lift u) 0 := by
  simp [alphas, GF.add_zero]
theorem alphas_one (F w u V) : (alphas F w u V)[1] = (gOf F w V).coeff 2 + packed (lift u) 1 + packed V 0 := by
  simp [alphas]
theorem alphas_two (F w u V) : (alphas F w u V)[2] = (gOf F w V).coeff 3 + packed (lift u) 2 + packed V 1 := by
  simp [alphas]
theorem alphas_three (F w u V) : (alphas F w u V)[3] = (gOf F w V).coeff 4 + packed V 2 := by
  simp [alphas, GF.add_zero]

theorem lift_part (u : Word 1144) {l : Nat} (h : l < 616) : lift (u.part 144 616) l = lift u (144 + l) := by
  simp [lift, bit_part, h]

theorem first_eq {F : Constraints} {w : Vector K 5} (hF : F.eval id (lift (witness w)) = 0) {Δ : K} (hΔ : Δ ≠ 0)
    (u : Word 1144) (V : Nat → K) :
    let a := alphas F w u V
    firstCoefficient F Δ (witness w + u.part 144 616) (fun l => V l + Δ * lift u l) #v[a[1], a[2], a[3]] = a[0] := by
  intro a
  have hδ := mul_inverse hΔ
  have h0 := constraintsDegree F (lift (witness w)) (fun l => V (144 + l)) 0
  have h1 := constraintsDegree F (lift (witness w)) (fun l => V (144 + l)) (inverse Δ)
  simp only [GF.zero_mul, GF.add_zero] at h0
  rw [show (fun l => lift (witness w) l) = lift (witness w) from rfl, hF] at h0
  rw [firstCoefficient, eval_congr F (x' := fun l => lift (witness w) l + inverse Δ * V (144 + l)) fun l hl => by
    rw [← lift, lift_add, lift_part u hl]; grind, h1]
  simp only [a, packed_lin, total, alphas_zero, alphas_one, alphas_two, alphas_three, GF.pow_succ, GF.pow_zero, gOf]
    at h0 ⊢
  simp only [Vector.getD, List.size_toArray, List.length_cons, List.length_nil, Array.getD,
    Nat.reduceAdd, Nat.reduceLT, dite_eq_left, Array.getInternal_eq_getElem, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  generalize inverse Δ = δ at *
  generalize F.eval Poly.const _ = G at *
  generalize packed (lift u) = pu, packed V = pV
  grind

/-- The masked values and the free coefficients determine `u`. -/
theorem u_inj {F : Constraints} {w : Vector K 5} {Δ : K} (hΔ : Δ ≠ 0) {u u' : Word 1144} {q : Nat → K}
    {M : Vector (Word 1000) 144} (hw : u.part 144 616 = u'.part 144 616) (hp : checkBits M u = checkBits M u')
    (ha : ∀ k (h : k < 4), 1 ≤ k → (alphas F w u fun l => q l + Δ * lift u l)[k] =
      (alphas F w u' fun l => q l + Δ * lift u' l)[k]) : u = u' := by
  have hG : gOf F w (fun l => q l + Δ * lift u l) = gOf F w fun l => q l + Δ * lift u' l :=
    eval_congr F fun l hl => by simp only []; rw [← lift_part u hl, hw, lift_part u' hl]
  have h1 := ha 1 (by omega) (by omega)
  have h2 := ha 2 (by omega) (by omega)
  have h3 := ha 3 (by omega) (by omega)
  simp only [alphas_one, alphas_two, alphas_three, hG, packed_lin] at h1 h2 h3
  have key : ∀ p p' : Nat → K, ∀ g₂ g₃ g₄ q₀ q₁ q₂ : K, g₂ + p 1 + (q₀ + Δ * p 0) = g₂ + p' 1 + (q₀ + Δ * p' 0) →
      g₃ + p 2 + (q₁ + Δ * p 1) = g₃ + p' 2 + (q₁ + Δ * p' 1) → g₄ + (q₂ + Δ * p 2) = g₄ + (q₂ + Δ * p' 2) →
      p 0 = p' 0 ∧ p 1 = p' 1 ∧ p 2 = p' 2 := by
    intro p p' _ _ _ _ _ _ h1 h2 h3
    have e2 : p 2 = p' 2 := GF.mul_left_cancel hΔ (by grind)
    have e1 : p 1 = p' 1 := GF.mul_left_cancel hΔ (by grind)
    exact ⟨GF.mul_left_cancel hΔ (by grind), e1, e2⟩
  obtain ⟨e0, e1, e2⟩ := key _ _ _ _ _ _ _ _ h1 h2 h3
  have hr (k) (e : packed (lift u) k = packed (lift u') k) (t) (ht : t < 128) :
      u.bit (760 + (2 - k) * 128 + t) = u'.bit (760 + (2 - k) * 128 + t) := by
    have := congrArg (Word.bit · t) e
    simpa only [packed, lift, bit_xi_sum _ ht] using this
  have hhigh (l) (h : 144 ≤ l) (h' : l < 1144) : u.bit l = u'.bit l := by
    by_cases a : l < 760
    · have := congrArg (Word.bit · (l - 144)) hw
      simpa only [bit_part, show l - 144 < 616 by omega, decide_true, Bool.true_and,
        show 144 + (l - 144) = l by omega] using this
    · by_cases b : l < 888
      · simpa only [show 760 + (2 - 2) * 128 + (l - 760) = l by omega] using hr 2 e2 (l - 760) (by omega)
      · by_cases c : l < 1016
        · simpa only [show 760 + (2 - 1) * 128 + (l - 888) = l by omega] using hr 1 e1 (l - 888) (by omega)
        · simpa only [show 760 + (2 - 0) * 128 + (l - 1016) = l by omega] using hr 0 e0 (l - 1016) (by omega)
  have hrest : u.part 144 1000 = u'.part 144 1000 :=
    word_ext fun l hl => by rw [bit_part, bit_part, hhigh _ (by omega) (by omega)]
  refine word_ext fun l hl => ?_
  by_cases a : l < 144
  · have := congrArg (Word.bit · l) hp
    simpa [checkBits, Word.bit, a, hrest] using this
  · exact hhigh l (by omega) hl

theorem OnLine.first {q V Δ u} (h : OnLine q V Δ u) {F : Constraints} {w : Vector K 5}
    (hF : F.eval id (lift (witness w)) = 0) (hΔ : Δ ≠ 0) {a} (ha : a = alphas F w u (V.getD · 0)) :
    firstCoefficient F Δ (witness w + u.part 144 616) (q.getD · 0) #v[a[1], a[2], a[3]] = a[0] := by
  rw [funext h, ha]; exact first_eq hF hΔ u _

theorem OnLine.inj {q V V' Δ u u'} (h : OnLine q V Δ u) (h' : OnLine q V' Δ u') (hΔ : Δ ≠ 0) {F : Constraints}
    {w : Vector K 5} {M : Vector (Word 1000) 144} (hw : witness w + u.part 144 616 = witness w + u'.part 144 616)
    (hp : checkBits M u = checkBits M u') {a a'} (ha : a = alphas F w u (V.getD · 0))
    (ha' : a' = alphas F w u' (V'.getD · 0)) (e : #v[a[1], a[2], a[3]] = #v[a'[1], a'[2], a'[3]]) : u = u' := by
  have flip {V u} (h : OnLine q V Δ u) : (V.getD · 0) = fun l => q.getD l 0 + Δ * lift u l :=
    funext fun l => by rw [h l, GF.add_assoc, GF.add_self, GF.add_zero]
  rw [flip h] at ha; rw [flip h'] at ha'
  refine u_inj hΔ (F := F) (w := w) (q := (q.getD · 0)) ?_ hp fun k hk h1 => ?_
  · have := congrArg (witness w + ·) hw
    simpa only [← GF.add_assoc, GF.add_self, GF.zero_add] using this
  · rw [← ha, ← ha']
    match k, hk, h1 with
    | 1, _, _ => exact congrArg (·[0]) e
    | 2, _, _ => exact congrArg (·[1]) e
    | 3, _, _ => exact congrArg (·[2]) e

end Selection.Sdith
