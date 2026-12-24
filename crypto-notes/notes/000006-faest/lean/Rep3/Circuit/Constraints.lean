import Rep3.Circuit.ConstraintPoly
import Rep3.Circuit.ConstraintLinear
import Faest.Proof.CSHom
/-! The constraint circuit computes the signer's polynomials, for every witness and public key. -/
namespace Faest.Rep3
namespace Constraint
open UPoly
variable {n t : Nat} {Γ : Frame} {α β ι : Type}

theorem holds_sideBySide {P : α → Prop} (φ : α → β) {f : ι → Build α} {g : ι → α} : ∀ {l : List ι},
    (∀ i ∈ l, Holds Γ (f i) fun y => P y ∧ φ y = φ (g i)) →
    Holds Γ (sideBySide (l.map f)) fun ys => Every P ys ∧ ys.map φ = (l.map g).map φ
  | [], _ => .pure ⟨.nil, rfl⟩
  | i :: _, h => (h i (.head _)).bind fun _ a => (holds_sideBySide φ fun j hj => h j (.tail _ hj)).bind fun _ b =>
    .pure ⟨.cons a.1 b.1, by simp only [List.map_cons, a.2, b.2]⟩

def final (Γ : Frame) (p : Poly n) := p Γ.s

/-- `ys` are known after `t` rounds, and have the values of `l`. -/
def Gives (Γ : Frame) (t : Nat) (l ys : List (Poly n)) : Prop := Every (Aff (Γ.At t)) ys ∧ ys.map (final Γ) = l.map (final Γ)

theorem holds_joined {f : Nat → Build (List (Poly n))} {g : Nat → List (Poly n)} {k} (h : ∀ i, Holds Γ (f i) (Gives Γ t (g i))) :
    Holds Γ (joined (tab k f)) (Gives Γ t (tab k g).flatten) :=
  (holds_sideBySide (g := g) (List.map (final Γ)) fun i _ => h i).bind fun _ a =>
    .pure ⟨a.1.flatten, by rw [List.map_flatten, List.map_flatten, a.2]; rfl⟩

local notation "𝕫" => mkZK (onSecrets n)

theorem hom (Γ : Frame) : (onSecrets n).Hom (signerAlg n) (final Γ) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem add_at (p q : Poly n) (s) : (𝕫).A.add p q s = (signerAlg n).add (p s) (q s) := rfl
theorem mul_at (p q : Poly n) (s) : (𝕫).A.mul p q s = mulCoeffs (p s) (q s) := rfl
theorem addc_at (p : Poly n) (c s) : (𝕫).A.addc p c s = (signerAlg n).addc (p s) c := rfl
theorem final_lift (p : Poly n) (f) : final Γ ((𝕫).A.lift p f) = (signerAlg n).lift (final Γ p) f := rfl
theorem map_lift (l : List (Poly n)) : (l.map ((𝕫).A.lift · 5)).map (final Γ) = (l.map (final Γ)).map ((signerAlg n).lift · 5) := by
  simp only [List.map_map]; rfl

theorem linear : Closed (𝕫) (Ready Γ t 1) := ⟨.add, fun c h => h.smul c, fun c h => h.addc c, fun _ => ⟨.const _, rfl⟩⟩
theorem affine : Closed (𝕫) (Aff (Γ.At t)) := ⟨aff_add, fun c h => h.map (Aff.id.smul c), fun c h => aff_addc h c, fun _ => .const _⟩

variable [GF.IsField n] (hn : n = 128) (ht : t + 3 ≤ Γ.last) {x : Byte (Poly n)} {i o w k : List (Byte (Poly n))} {p : OWF}
include hn ht

theorem holds_backwards (hx : Eight (Ready Γ t 1) x) :
    Holds Γ (backwards (𝕫) t x) fun y => Aff (Γ.At (t + 3)) y ∧ final Γ y = final Γ ((𝕫).inverseSBoxEval x) := by
  have h := linear.conjugates (linear.inverseAffine hx)
  unfold backwards ZK.inverseSBoxEval
  generalize (𝕫).conjugates _ = c at h
  refine (holds_times hn h.b2 h.b3).bind fun _ h23 => (holds_times hn h.b4 h.b5).bind fun _ h45 =>
    (holds_times hn h.b6 h.b7).bind fun _ h67 => (holds_times hn h.b1.mono h23.1).bind fun _ h13 =>
    (holds_times hn h45.1 h67.1).bind fun _ h47 => (holds_times hn h13.1 h47.1).imp fun y hy => ⟨hy.1.aff, ?_⟩
  refine poly_ext hn (k := 8) (Nat.le_refl _) hy.1.length (length_mul (length_mul (length_mul (length_mul (length_mul
    (length_mul h.b1.length h.b2.length) h.b3.length) h.b4.length) h.b5.length) h.b6.length) h.b7.length) fun i _ => ?_
  simp only [final, mul_at, hy.2, h47.2, h13.2, h23.2, h45.2, h67.2, evalLow_mulCoeffs, GF.mul_assoc]

theorem holds_half {a b c d : Poly n} (ha : Ready Γ t 1 a) (hb : Ready Γ t 1 b) (hc : Ready Γ t 1 c) (hd : Ready Γ t 1 d) {ζa ζb ζc ζd} :
    Holds Γ (half (𝕫) t a b c d ζa ζb ζc ζd) fun y => Ready Γ (t + 2) 4 y.1 ∧ Ready Γ (t + 2) 3 y.2 ∧
      y.1 Γ.s = mulCoeffs (mulCoeffs (a Γ.s) (b Γ.s)) (mulCoeffs (c Γ.s) (d Γ.s)) ∧
      y.2 Γ.s = (signerAlg n).add
        (mulCoeffs ((𝕫).A.add ((𝕫).A.smul ((𝕫).lift8 (byte ζa)) b) ((𝕫).A.smul ((𝕫).lift8 (byte ζb)) a) Γ.s) (mulCoeffs (c Γ.s) (d Γ.s)))
        (mulCoeffs ((𝕫).A.add ((𝕫).A.smul ((𝕫).lift8 (byte ζc)) d) ((𝕫).A.smul ((𝕫).lift8 (byte ζd)) c) Γ.s) (mulCoeffs (a Γ.s) (b Γ.s))) := by
  unfold half
  refine (holds_times hn ha hb).bind fun _ ab => (holds_times hn hc hd).bind fun _ cd => (holds_times hn ab.1 cd.1).bind fun _ all =>
    (holds_times hn ((hb.smul _).add (ha.smul _)).mono cd.1).bind fun _ l =>
    (holds_times hn ((hd.smul _).add (hc.smul _)).mono ab.1).bind fun _ r => .pure ⟨all.1, l.1.add r.1, ?_⟩
  simp only [add_at, all.2, l.2, r.2, ab.2, cd.2, and_self]

theorem holds_forwards (hx : Eight (Ready Γ t 1) x) :
    Holds Γ (forwards (𝕫) t x) fun y => Aff (Γ.At (t + 3)) y ∧ final Γ y = final Γ ((𝕫).sBoxEval x) := by
  have h := linear.conjugates hx
  unfold forwards ZK.sBoxEval
  generalize (𝕫).conjugates _ = c at h
  refine (holds_half hn ht h.b0 h.b1 h.b2 h.b3).bind fun _ lo => (holds_half hn ht h.b4 h.b5 h.b6 h.b7).bind fun _ hi =>
    (holds_times hn lo.2.1 hi.1).bind fun _ l => (holds_times hn hi.2.1 lo.1).bind fun _ r => .pure ⟨((l.1.add r.1).addc _).aff, ?_⟩
  simp only [final, addc_at, add_at, mul_at, l.2, r.2, lo.2.2, hi.2.2]

theorem holds_encryption (hi : Every (Eight (Ready Γ t 1)) i) (ho : Every (Eight (Ready Γ t 1)) o) (hw : Every (Eight (Ready Γ t 1)) w)
    (hk : Every (Eight (Ready Γ t 1)) k) : Holds Γ (encryption (𝕫) p t i o w k) (Gives Γ (t + 3) ((𝕫).encCstrnts p i o w k)) := by
  refine holds_joined fun r => ?_
  have mid : Every (Eight (Ready Γ t 1)) ((𝕫).inverseShiftRows p.Nst ((𝕫).encMid p o w k r)) :=
    .tab fun _ => (linear.encMid p ho hw hk r).getD linear.z8 _
  refine (holds_sideBySide (final Γ) fun x hx => holds_forwards hn ht (linear.encState p hi ho hw hk r x hx)).bind fun st hs =>
    (holds_sideBySide (final Γ) fun x hx => holds_backwards hn ht (mid x hx)).bind fun b hb => .pure ⟨?_, ?_⟩
  · have sh : Every (Aff (Γ.At (t + 3))) (shiftRows (𝕫).z1 p.Nst st) := .tab fun _ => hs.1.getD (affine.cbit _) _
    exact hb.1.zipWith (Q := Aff (Γ.At (t + 3))) ((affine.mixColumnsBytes sh _).zipWith (hk.roundKey _ _) fun a b =>
      affine.add a (linear.byteCombine b).aff.mono) affine.add
  · simp only [map_zipWith' (ZK.h_add (hom Γ)), ZK.h_addRoundKeyBytes (hom Γ), ZK.h_mixColumnsBytes (hom Γ), map_shiftRows, hs.2, hb.2]

theorem holds_keySchedule (hp : p.lam = 128) (hw : Every (Eight (Ready Γ t 1)) w) :
    Holds Γ (keySchedule (𝕫) p t w) (Gives Γ (t + 3) ((𝕫).keyExpCstrnts p w).1) := by
  have hk := linear.keyExpFwd p hw
  have ne : ¬ p.lam = 256 := by omega
  simp only [keySchedule, ZK.keyExpCstrnts, ne, false_and, ite_false]
  refine holds_joined fun j => holds_joined fun r => ?_
  have a := (hk.word (p.Nk - 1 + p.step * j)).rotWord.getD linear.z8 r
  have b := (linear.keyExpBkwd p (hw.drop (p.lam / 8)) hk).getD linear.z8 (4 * j + r)
  refine (holds_times hn (linear.squareAndCombine a) (linear.byteCombine b)).bind fun _ l =>
    (holds_times hn (linear.byteCombine a) (linear.squareAndCombine b)).bind fun _ r => .pure
      ⟨.cons (affine.add l.1.aff.mono (linear.byteCombine a).aff.mono) (.cons (affine.add r.1.aff.mono (linear.byteCombine b).aff.mono) .nil), ?_⟩
  simp only [List.map_cons, final, add_at, mul_at, l.2, r.2]

theorem holds_oneWay (hp : p.lam = 128) (hw : Every (Eight (Ready Γ t 1)) w) (x y) :
    Holds Γ (oneWay (𝕫) p t w x y) (Gives Γ (t + 3) ((𝕫).owfConstraints p w x y)) := by
  have c (l : List B8) : Every (Eight (Ready Γ t 1)) (l.map (𝕫).cbyte) := .map fun _ _ => linear.cbyte _
  have w0 := hw.getD linear.z8 0
  have one : p.beta = 1 := by simp [OWF.beta, OWF.nx, OWF.Nst, hp]
  have tab1 (f : Nat → List (Poly n)) : (tab 1 f).flatten = f 0 := by simp [tab]
  simp only [oneWay, ZK.owfConstraints, one, tab1, Nat.zero_mul, Nat.add_zero, Nat.zero_ne_one, ite_false]
  refine (holds_times hn w0.b0 w0.b1).bind fun sp h => ?_
  have a : Aff (Γ.At (t + 3)) ((𝕫).A.lift sp 5) := aff_lift h.1.aff.mono 5
  have e : final Γ sp = final Γ ((𝕫).A.mul (w.getD 0 (𝕫).z8).b0 (w.getD 0 (𝕫).z8).b1) := h.2
  split
  · refine (holds_encryption hn ht (hw.take _) (linear.addBits (hw.take _) (c _)) ((hw.drop _).take _) (c _)).bind fun _ en =>
      .pure ⟨.cons a en.1, ?_⟩
    simp only [List.map_cons, final_lift, e, en.2]
  · refine (holds_keySchedule hn ht hp (hw.take _)).bind fun _ ks =>
      (holds_encryption hn ht (c _) ((c _).roundKey _ _) ((hw.drop _).take _) (linear.keyExpFwd p (hw.take _))).bind fun _ en =>
      .pure ⟨.append (.cons a (.map fun q hq => aff_lift (ks.1 q hq) 5)) en.1, ?_⟩
    simp only [List.map_append, List.map_cons, final_lift, e, en.2, map_lift, ks.2]; rfl

theorem holds_all (hp : p.lam = 128) {m} {w : Sec (BitVec m)} {V : Sec (Vector (GF n) m)} (hw : Aff (Γ.At t) w) (hV : Aff (Γ.At t) V) (x y) :
    Holds Γ (all (𝕫) p t w V x y) fun l => Every (Aff (Γ.At (t + 3))) l ∧ l.map (final Γ) =
      (mkZK (signerAlg n)).allConstraints p (Vector.ofFn fun i : Fin m => [(V Γ.s)[i], .ofBool ((w Γ.s).getLsbD i)]) x y := by
  let f (i : Fin m) : Poly n := fun s => [(V s)[i], .ofBool ((w s).getLsbD i)]
  have hf (i) : Ready Γ t 1 (f i) := ⟨(hV.vget i i.2).cons ((hw.getLsbD i).ofBool.cons (.const [])), rfl⟩
  refine (holds_oneWay hn ht hp (linear.groupBytes hf) x y).bind fun l h => .pure ⟨.append (.map fun i _ => ?_) h.1, ?_⟩
  · have : Aff (Γ.At (t + 3)) fun s => (V s)[i] := (hV.vget i i.2).mono
    aff
  refine Eq.trans (b := ((𝕫).allConstraints p (Vector.ofFn f) x y).map (final Γ)) ?_ ?_
  · rw [ZK.allConstraints, List.map_append, List.map_append, h.2]
    refine congrArg (· ++ _) (List.ext_getElem (by simp) fun i _ _ => ?_)
    have bit (v b : GF n) : [0, 0, 0, 0, 0, v ^ 2, v, 0] = (signerAlg n).lift (mulCoeffs [v, b] ((signerAlg n).add [0, 1] [v, b])) 5 := by
      have e : v ^ 2 = v * (0 + v) + 0 ∧ v = v * (1 + b) + b * (0 + v) := by clear hn h hf; constructor <;> grind
      exact show _ = [0, 0, 0, 0, 0, v * (0 + v) + 0, v * (1 + b) + b * (0 + v), 0] by rw [← e.1, ← e.2]
    simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_finRange]
    exact bit _ _
  · rw [ZK.allConstraints_eq, ZK.allConstraints_eq, List.map_append, map_lift, ZK.h_part2 (hom Γ), ZK.h_part7 (hom Γ),
      ZK.h_groupBytes (hom Γ), Vector.map_ofFn]; rfl

end Constraint

theorem Holds.constraintCircuit {Γ : Frame} {s : ParamSet} {T : Tables s.params} {sk : Bool} {t : Nat} {pk : PK (faest s T sk).P}
    {w : Sec (BitVec (faest s T sk).P.ell)} {V : Sec (Vector (faest s T sk).K (faest s T sk).P.ell)}
    (hs : s.params.lam = 128) (ht : t + 3 ≤ Γ.last) (hw : Aff (Γ.At t) w) (hV : Aff (Γ.At t) V) :
    Holds Γ (constraintCircuit s T sk t pk w V) fun z => ∀ j, j < 7 → Aff (Γ.At (t + 3)) (z j) ∧
      z j Γ.s = ((faest s T sk).cons (signerAlg _) pk
        (Vector.ofFn fun i => [(V Γ.s)[i], .ofBool ((w Γ.s).getLsbD i)])).map (·.getD j 0) := by
  have : GF.IsField (faest s T sk).P.lam := show GF.IsField s.params.lam from hs ▸ inferInstance
  refine (Constraint.holds_all (n := (faest s T sk).P.lam) (p := s.owf) hs ht hs hw hV _ _).bind fun l h => .pure fun j _ =>
    ⟨.mapOver fun q hq => (h.1 q hq).getD j 0, ?_⟩
  exact (List.map_map ..).symm.trans (congrArg (List.map (·.getD j 0)) h.2)

end Faest.Rep3
