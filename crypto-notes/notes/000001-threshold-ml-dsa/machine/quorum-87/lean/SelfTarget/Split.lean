import SelfTarget.Terms
import Oracle.Octets
import Oracle.Tools
/-! The matrix, the inputs of the oracle and the solution. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT)
open MM (univ card)
open Fields (Fq)

open Skel.Dist
open E2E (draws unifNat polysQ polyQ)
open Sig.Assemble (Rq matVec toq ofInts)
attribute [local irreducible] List.finRange List.range

theorem flat_law (m : Nat) (g : (Fin m → Fq) → Rat) :
    (draws (unifNat 8380417) 0 m).E (fun w => g fun n => MM.nat (w n.val)) = (unifT (Fin m → Fq)).E g := by
  rw [E2E.PF.draws_fin (unifNat 8380417) 0 m fun e => g fun n => MM.nat (e n),
    ← prodF_map (fun _ => unifNat 8380417) (fun (_ : Fin m) (x : Nat) => (MM.nat x : Fq)) (fun _ => 0),
    prodF_congr (k' := fun _ => unifT Fq) _ (fun j _ G => by rw [E_map]; exact E2E.PF.unifNat_Zp Fields.q G),
    prodF_base _ _ (fun _ => 0), Orc.unifT_fun (0 : Fq)]
  exact E_congr _ fun e => by simp only [List.mem_finRange, if_true]
theorem mat_law (f : Mat → Rat) :
    matLaw.E f = (unifT (Fin 14336 → Fq)).E fun u => f (E2E.matOf fun n => if h : n < 14336 then (u ⟨n, h⟩).val else 0) := by
  rw [← flat_law]
  unfold matLaw
  rw [E_map]
  refine E_congr_supp fun v hv => congrArg (fun v => f (E2E.matOf v)) (funext fun n => ?_)
  have h := Orc.draws_supp hv
  split
  · next c => exact (Nat.mod_eq_of_lt (E2E.PF.unifNat_supp (h.1 n c))).symm
  · next c => exact h.2 n (Nat.le_of_not_lt c)
theorem col_law (f : List Fq → Rat) :
    flatT.E f = (unifT (Fin 2048 → Fq)).E fun u => f (E2E.tab 2048 fun n => if h : n < 2048 then u ⟨n, h⟩ else 0) := by
  rw [← flat_law]
  unfold flatT
  rw [E_map]
  exact E_congr _ fun v => congrArg f (List.map_congr_left fun n hn => by rw [dif_pos (List.mem_range.1 hn)])
noncomputable def halves (A : Wide) : (Fin 14336 → Fq) × (Fin 2048 → Fq) :=
  (fun n => A (.ofNat 8 (n / 1792)) (.ofNat 8 (n / 256 % 7)) (.ofNat 256 n), fun n => - A (.ofNat 8 (n / 256)) 7 (.ofNat 256 n))
noncomputable def whole (p : (Fin 14336 → Fq) × (Fin 2048 → Fq)) : Wide := fun i l j =>
  if h : l.val < 7 then p.1 ⟨1792 * i + 256 * l + j, by omega⟩ else - p.2 ⟨256 * i + j, by omega⟩
theorem neg_neg' (a : Fq) : - - a = a := by grind
theorem whole_halves (A : Wide) : whole (halves A) = A := by
  funext i l j
  unfold whole halves
  split
  · exact congr (congr (congrArg A (Fin.ext (by simp only [Fin.val_ofNat]; omega))) (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
      (Fin.ext (by simp only [Fin.val_ofNat]; omega))
  · exact (neg_neg' _).trans (congr (congr (congrArg A (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
      (Fin.ext (show 7 = l.val by omega))) (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
theorem halves_whole (p : (Fin 14336 → Fq) × (Fin 2048 → Fq)) : halves (whole p) = p := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · unfold halves whole
    dsimp only
    rw [dif_pos (by simp only [Fin.val_ofNat]; omega)]
    exact congrArg p.1 (Fin.ext (by simp only [Fin.val_ofNat]; omega))
  · unfold halves whole
    dsimp only
    rw [dif_neg (by decide), neg_neg']
    exact congrArg p.2 (Fin.ext (by simp only [Fin.val_ofNat]; omega))
theorem split_law (g : Mat → List Fq → Rat) :
    (unifT Wide).E (fun A => g (left A) (right A)) = matLaw.E fun M => flatT.E fun t => g M t := by
  simp only [mat_law, col_law]
  rw [← LazyTools.unifT_prod fun p : (Fin 14336 → Fq) × (Fin 2048 → Fq) =>
      g (E2E.matOf fun n => if h : n < 14336 then (p.1 ⟨n, h⟩).val else 0) (E2E.tab 2048 fun n => if h : n < 2048 then p.2 ⟨n, h⟩ else 0),
    ← E2E.PF.unifT_bij halves (fun a b e => by rw [← whole_halves a, e, whole_halves]) fun p => ⟨_, halves_whole p⟩]
  refine E_congr _ fun A => congr (congrArg g rfl) (List.map_congr_left fun n hn => ?_)
  rw [dif_pos (List.mem_range.1 hn)]
  rfl

theorem code1_ne (n : Nat) : code1 n ≠ [] := by simp [code1]
theorem code1_inj {n m : Nat} {r r' : Octets} (h : code1 n ++ r = code1 m ++ r') : n = m ∧ r = r' := by
  have key : ∀ (a b : Nat) (x y : Fin 256), x ≠ 255 → y ≠ 255 → List.replicate a 255 ++ [x] ++ r = List.replicate b 255 ++ [y] ++ r' →
      a = b ∧ x = y ∧ r = r' := by
    intro a
    induction a with
    | zero =>
      intro b x y hx _ e
      cases b with
      | zero => exact ⟨rfl, List.cons.inj e⟩
      | succ b => exact absurd (List.cons.inj e).1 hx
    | succ a ih =>
      intro b x y hx hy e
      cases b with
      | zero => exact absurd (List.cons.inj e).1.symm hy
      | succ b => exact (ih b x y hx hy (List.cons.inj e).2).imp_left (congrArg (· + 1))
  have ne : ∀ k : Nat, Fin.ofNat 256 (k % 255) ≠ 255 := fun k e => by
    have : k % 255 % 256 = 255 := congrArg Fin.val e
    omega
  obtain ⟨a, b, c⟩ := key _ _ _ _ (ne n) (ne m) h
  have : n % 255 % 256 = m % 255 % 256 := congrArg Fin.val b
  exact ⟨by omega, c⟩
theorem code_inj {μ μ' : Bytes} (h : μ.flatMap code1 = μ'.flatMap code1) : μ = μ' := by
  induction μ generalizing μ' with
  | nil =>
    cases μ' with
    | nil => rfl
    | cons m _ => exact absurd (List.append_eq_nil_iff.1 h.symm).1 (code1_ne m)
  | cons n μ ih =>
    cases μ' with
    | nil => exact absurd (List.append_eq_nil_iff.1 h).1 (code1_ne n)
    | cons m μ' => exact (code1_inj h).elim fun a b => by rw [a, ih b]
theorem parse_inj {x x' : Bytes} {g : Pt} (h : parse x = some g) (h' : parse x' = some g) : x = x' := by
  unfold parse at h h'
  dsimp only at h h'
  split at h
  case isFalse => cases h
  split at h'
  case isFalse => cases h'
  rename_i c c'
  obtain ⟨e1, e2⟩ := Prod.mk.inj ((Option.some.inj h).trans (Option.some.inj h').symm)
  rw [← List.take_append_drop (x.length - 1024) x, ← List.take_append_drop (x'.length - 1024) x', code_inj e2, ← c.1, ← c'.1]
  refine congrArg _ (Sig.Encode.w1Encode_congr fun i j hi hj => ?_)
  have a := c.2 i hi j hj
  have b := c'.2 i hi j hj
  have e := congrFun (congrFun e1 ⟨i, hi⟩) ⟨j, hj⟩
  dsimp only at e
  rw [Int.toNat_natCast, Int.toNat_natCast] at e
  have := MM.nat_inj (p := Fields.q) (show _ < 8380417 by omega) (show _ < 8380417 by omega) e
  omega
theorem w1_length (w1 : Nat → Nat → Int) : (Sig.Encode.w1Encode w1).length = 1024 := by
  rw [Sig.Encode.w1Encode_rows, Sig.Encode.length_flatMap_const _ _ 128 (fun _ => Sig.Encode.length_simpleBitPack 4 _), List.length_range]
theorem w1_read {w1 : Nat → Nat → Int} (h : ∀ i j, 0 ≤ w1 i j ∧ w1 i j < 16) {i j : Nat} (hi : i < 8) (hj : j < 256) :
    (OnLists.unpack 4 (((Sig.Encode.w1Encode w1).drop (i * 128)).take 128) j : Int) = w1 i j := by
  have e := Sig.Encode.block_of_flatMap (List.range 8) (fun i => Sig.Encode.simpleBitPack 4 fun j => (w1 i j).toNat) 128
    (fun _ => Sig.Encode.length_simpleBitPack 4 _) [] i (by rw [List.length_range]; exact hi)
  rw [List.append_nil, List.getElem_range] at e
  rw [OnLists.unpack_eq, Sig.Encode.w1Encode_rows, e, Sig.Encode.simpleBitUnpack_pack _ _ _ hj]
  have := h i j
  omega
theorem parse_input {x : Sol} (h : ∀ i j, 0 ≤ x.w1 i j ∧ x.w1 i j < 16) : parse (input x) = some (point x.μ x.w1) := by
  have l : (input x).length - 1024 = x.μ.length := by unfold input; rw [List.length_append, w1_length]; omega
  unfold parse
  dsimp only
  rw [l]
  unfold input
  rw [List.drop_left, List.take_left, if_pos ⟨Sig.Encode.w1Encode_congr fun i j hi hj => w1_read h hi hj,
    fun i hi j hj => by rw [w1_read h hi hj]; exact (h i j).2⟩]
  refine congrArg some (Prod.ext (funext fun i => funext fun j => ?_) rfl)
  unfold point
  dsimp only
  rw [w1_read h i.isLt j.isLt]

theorem left_eq (A : Wide) (i : Fin 8) (l : Fin 8) (hl : l.val < 7) : left A i l = .ofCoeffs fun n => A i l (.ofNat 256 n) := by
  refine Sig.NP.ext_coeff fun j hj => ?_
  unfold left E2E.matOf ofInts
  rw [Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]
  beta_goal
  rw [if_pos (by omega)]
  refine (Sig.ZP.intCast_val _).trans ?_
  exact congr (congr (congrArg A (Fin.ext (by simp only [Fin.val_ofNat]; omega))) (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
      (Fin.ext (by simp only [Fin.val_ofNat]; omega))
theorem right_eq (A : Wide) (i : Fin 8) :
    polyQ ((right A).getD · 0) 0 i = - (Sig.NP.ofCoeffs fun n => A i 7 (.ofNat 256 n) : Rq) := by
  refine Sig.NP.ext_coeff fun j hj => ?_
  have e : 0 + 256 * i.val + j < 2048 := by omega
  show _ = - Sig.NP.coeff _ j
  unfold polyQ right E2E.tab
  rw [Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]
  beta_goal
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range e]
  exact congrArg (- ·) (congr (congrArg (A · 7) (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
    (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
theorem polysQ_at {a b : Nat → Int} {i k : Nat} (h : ∀ j, j < 256 → a (256 * i + j) = b (256 * k + j)) : polysQ a i = polysQ b k :=
  Sig.NP.ext_coeff fun j hj => by
    unfold polysQ ofInts
    rw [Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]
    beta_goal
    rw [h j hj]
theorem sum_fin {R : Type} [Lean.Grind.CommRing R] (n : Nat) (f : Nat → R) :
    MM.lsum (List.finRange n) (fun l => f l.val) = Sig.sumTo n f := by
  rw [← MM.lsum_map (List.finRange n) Fin.val f, ← E2E.PF.range_eq]
  induction n with
  | zero => rw [List.range_zero]; rfl
  | succ n ih => rw [MM.lsum_range_succ, ih]; rfl
theorem coef_le (c : Ball) (j : Fin 256) : (c.coef j).natAbs ≤ 1 := by
  unfold Ball.coef
  generalize c.1 j = a
  revert a
  decide
theorem finish_ok {ζ : Nat} (hζ : 1 ≤ ζ) {A : Wide} {c : Ball} {x : Sol} (h : Good ζ (left A) (right A) c.poly x) :
    let y : Nat → Int := fun n => if n < 2048 then x.e n else if n < 3840 then x.z (n - 2048) else c.coef (.ofNat 256 n)
    image A y = (point x.μ x.w1).1 ∧ (∀ n < 256 * 16, (y n).natAbs ≤ ζ) ∧ ∀ j : Fin 256, y (256 * 15 + j) = c.coef j := by
  intro y
  obtain ⟨hw, hz, he, hq⟩ := h
  have last : ∀ j < 256, y (256 * 15 + j) = c.coef (.ofNat 256 j) := fun j hj => by
    unfold y
    rw [if_neg (by omega), if_neg (by omega)]
    exact congrArg c.coef (Fin.ext (by simp only [Fin.val_ofNat]; omega))
  refine ⟨funext fun i => funext fun j => ?_, fun n _ => ?_, fun j => (last j j.isLt).trans
    (congrArg c.coef (Fin.ext (Nat.mod_eq_of_lt j.isLt)))⟩
  · have e1 : polysQ y i = polysQ x.e i := polysQ_at fun j hj => if_pos (by omega)
    have e2 : ∀ l < 7, polysQ y (8 + l) = polysQ x.z l := fun l hl => polysQ_at fun j hj => by
      unfold y
      rw [if_neg (by omega), if_pos (by omega)]
      exact congrArg x.z (by omega)
    have e3 : polysQ y (8 + 7) = toq c.poly := Sig.NP.ext_coeff fun j hj => by
      unfold polysQ ofInts toq Ball.poly
      rw [Sig.NP.map_coeff, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj, ← last j hj]
    have e4 : (MM.lsum (List.finRange 8) fun l : Fin 8 => (Sig.NP.ofCoeffs fun n => A i l (.ofNat 256 n) : Rq) * polysQ y (8 + l)) =
        matVec (left A) (polysQ x.z) i + (Sig.NP.ofCoeffs fun n => A i 7 (.ofNat 256 n) : Rq) * toq c.poly := by
      refine ((MM.lsum_congr fun l _ => ?_).trans (sum_fin 8 fun l : Nat =>
        (Sig.NP.ofCoeffs fun n => A i (.ofNat 8 l) (.ofNat 256 n) : Rq) * polysQ y (8 + l))).trans ?_
      · beta_goal
        rw [show Fin.ofNat 8 l.val = l from Fin.ext (Nat.mod_eq_of_lt l.isLt)]
      rw [Sig.sumTo_succ 7, e3]
      unfold matVec
      refine congr (congrArg HAdd.hAdd (Sig.sumTo_congr fun l hl => ?_)) rfl
      rw [e2 l hl, ← left_eq A i (.ofNat 8 l) (by simp only [Fin.val_ofNat]; omega), Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    have e5 := hq i i.isLt
    rw [right_eq] at e5
    unfold image
    rw [e1, e4, show polysQ x.e i + (matVec (left A) (polysQ x.z) i +
      (Sig.NP.ofCoeffs fun n => A i 7 (.ofNat 256 n) : Rq) * toq c.poly) = ofInts fun j => 523776 * x.w1 i j by rw [← e5]; grind]
    unfold ofInts point
    rw [Sig.NP.coeff_ofCoeffs _ j.isLt]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hw i j).1
    dsimp only
    rw [hk, Int.toNat_natCast]
    exact Lean.Grind.Ring.intCast_natCast (523776 * k)
  · unfold y
    split
    · exact he n ‹_›
    · split
      · exact hz _ (by omega)
      · exact Nat.le_trans (coef_le ..) hζ
end Threshold.Target
