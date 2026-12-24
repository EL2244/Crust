import Signer.WrapDef
import Orc.Read
import Signer.BackEncode
/-! One attempt on polynomials. -/
namespace MlDsa.Signer.Sd
open Lean.Grind Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf tab polysQ polyQ abar sigW1 solOf sigFlat)
open Sig.Polys Sig.Encode
open Rounding (highBits lowBits power2Round)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

namespace Fc
theorem idx (i : Nat) {j : Nat} (hj : j < 256) : (256 * i + j) / 256 = i ∧ (256 * i + j) % 256 = j := by omega
theorem polysQ_on {a b : Nat → Int} {n i : Nat} (h : ∀ m < 256 * n, a m = b m) (hi : i < n) : polysQ a i = polysQ b i :=
  ofInts_congr fun j hj => by rw [h _ (by omega)]
theorem matVec_on (A : Mat) {u v : Nat → Rq} (h : ∀ l < 4, u l = v l) (i : Nat) : matVec A u i = matVec A v i :=
  Sig.sumTo_congr fun l hl => by rw [h l hl]
theorem polysQ_cent (p : Nat → Rq) (l : Nat) : polysQ (cent p) l = p l := by
  rw [← ofInts_cmod (p l)]
  exact ofInts_congr fun j hj => by unfold cent flat; rw [(idx l hj).1, (idx l hj).2]
theorem polys_nil (i : Nat) : polys [] i = 0 := Sig.NP.ext_coeff fun j hj => by
  unfold polys polyQ
  rw [Sig.NP.coeff_ofCoeffs _ hj]
  exact (Sig.NP.zero_f _).symm
theorem polys_tOf (A : Mat) (s : Nat → Int) {i : Nat} (hi : i < 4) : polys (tOf A s) i = matVec A (polysQ s) i + polysQ s (4 + i) :=
  Sig.NP.ext_coeff fun j hj => by
    unfold polys polyQ tOf
    rw [Sig.NP.coeff_ofCoeffs _ hj, Nat.zero_add]
    refine (Orc.getD_tab _ _ (show 256 * i + j < 1024 by omega)).trans ?_
    rw [(idx i hj).1, (idx i hj).2]; rfl
theorem commitment_bare (A : Mat) (μ : Bytes) (y : Nat → Int) (i : Nat) : commitment A { μ } y i = matVec A (polysQ y) i := by
  show _ + polys [] i = _
  rw [polys_nil]; grind
theorem back_eq (A : Mat) (s : Nat → Int) {z y : Nat → Rq} {c : Rq} (hz : ∀ l < 4, z l = y l + c * polysQ s l) {i : Nat} (hi : i < 4) :
    matVec A z i - c * polys (tOf A s) i = matVec A y i - c * polysQ s (4 + i) := by
  have e : matVec A z i = matVec A y i + c * matVec A (polysQ s) i := by
    unfold matVec
    rw [← Sig.sumTo_mul_left, ← Sig.sumTo_add]
    exact Sig.sumTo_congr fun l hl => by rw [hz l hl]; grind
  rw [e, polys_tOf A s hi]; grind
theorem high_on {w w' : Nat → Rq} (h : ∀ i < 4, w i = w' i) : high w = high w' := w1Encode_congr fun i j hi _ => by rw [h i hi]
theorem tab_on {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ k < n, f k = g k) : tab n f = tab n g :=
  List.map_congr_left fun k hk => h k (List.mem_range.1 hk)
theorem tab_inj {n : Nat} {f g : Nat → Int} (h : tab n f = tab n g) {k : Nat} (hk : k < n) : f k = g k := by
  rw [← Orc.getD_tab f 0 hk, h, Orc.getD_tab g 0 hk]
theorem or_tab {n : Nat} {f : Nat → Bool} (h : (tab n f).or = false) {k : Nat} (hk : k < n) : f k = false := by
  have := List.any_eq_false.1 (show (tab n f).any id = false from h) (f k) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  simpa using this
theorem flat_on {p p' : Nat → Rq} {n m : Nat} (h : ∀ i < n, p i = p' i) (hm : m < 256 * n) : flat p m = flat p' m := by
  unfold flat; rw [h _ (by omega)]
theorem mul_small {c : Sig.NP Int} (hc : ∃ n : Nat, n ≤ 39 ∧ Sig.IsChallenge n c) (v : Nat → Int) (i : Nat) {b : Int} (hb : 0 ≤ b)
    (hv : ∀ j < 256, -b ≤ v (256 * i + j) ∧ v (256 * i + j) ≤ b) (j : Nat) :
    ∃ u : Int, -(39 * b) ≤ u ∧ u ≤ 39 * b ∧ coef (toq c * polysQ v i) j = u % 8380417 := by
  obtain ⟨n, hn, hc⟩ := hc
  have a := Sig.challenge_mul_abs_le (b := b) (s := .ofCoeffs fun j => v (256 * i + j)) hc
    (fun j hj => by rw [Sig.NP.coeff_ofCoeffs _ hj]; exact hv j hj) j
  have m : (n : Int) * b ≤ 39 * b := Int.mul_le_mul_of_nonneg_right (by omega) hb
  refine ⟨_, by omega, Int.le_trans a.2 m, ?_⟩
  rw [← coef_toq, show toq (c * .ofCoeffs fun j => v (256 * i + j)) = toq c * toq (.ofCoeffs fun j => v (256 * i + j)) from
    (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _, Orc.toq_ofCoeffs]; rfl
theorem chal_ok (E : Env) (y : Y) : ∃ n : Nat, n ≤ 39 ∧ Sig.IsChallenge n (E.chal y) := Problems.PK.sib_challenge E _
theorem high_stable {c : Sig.NP Int} (hc : ∃ n : Nat, n ≤ 39 ∧ Sig.IsChallenge n c) {s : Nat → Int} (hs : Problems.Short s) (w : Nat → Rq)
    (h : (failR fun i => w i - toq c * polysQ s (4 + i)).or = false) : high w = high fun i => w i - toq c * polysQ s (4 + i) :=
  w1Encode_congr fun i j hi hj => by
    obtain ⟨u, u1, u2, e⟩ := mul_small hc s (4 + i) (b := 2) (by decide) (fun j hj => hs _ (by omega)) j
    have l := _root_.of_decide_eq_false (or_tab h (show 256 * i + j < 1024 by omega))
    unfold flat at l
    rw [(idx i hj).1, (idx i hj).2] at l
    have l' : ¬ 95154 ≤ (lowBits 95232 (coef (w i - toq c * polysQ s (4 + i)) j)).natAbs := l
    have n : (Rounding.norm u : Int) ≤ 78 := by rw [norm_centred u (by omega)]; omega
    have a := Rounding.highBits_stable valid 78 (coef (w i - toq c * polysQ s (4 + i)) j) u n (by omega)
    refine Eq.trans (Rounding.highBits_congr _ ?_) a.symm
    rw [coef_sub, e]; omega

theorem bitPack_on (c : Nat) (b : Int) {w w' : Nat → Int} (h : ∀ j < 256, w j = w' j) : bitPack c b w = bitPack c b w' :=
  congrArg bitsToBytes (flatMap_congr' fun j hj => by
    show intToBits (b - w j).toNat c = intToBits (b - w' j).toNat c
    rw [h j (List.mem_range.1 hj)])
theorem packed_on (c : Nat) (b : Int) (n : Nat) {v v' : Nat → Int} (h : ∀ m < 256 * n, v m = v' m) : packed c b n v = packed c b n v' :=
  flatMap_congr' fun i hi => by
    rw [Fips.bitPack_eq]; exact bitPack_on c b fun j hj => h _ (by have := List.mem_range.1 hi; omega)
theorem length_packed (c : Nat) (b : Int) (n : Nat) (v : Nat → Int) : (packed c b n v).length = n * (32 * c) := by
  have a := length_flatMap_const (List.range n) (fun i => bitPack c b (rows v i)) (32 * c) fun _ => length_simpleBitPack c _
  rwa [List.length_range, ← Fips.bitPack_eq] at a
theorem unpacked_packed (c : Nat) (b : Int) {n o m : Nat} (v : Nat → Int) {pre : Bytes} (ho : pre.length = o) (post : Bytes)
    (hm : m < 256 * n) (h0 : 0 ≤ b - v m) (h1 : (b - v m).toNat < 2 ^ c) : unpacked c b (pre ++ (packed c b n v ++ post)) o m = v m := by
  have a := block_of_flatMap (List.range n) (fun i => bitPack c b (rows v i)) (32 * c) (fun _ => length_simpleBitPack c _) post
    (m / 256) (by rw [List.length_range]; omega)
  rw [List.getElem_range] at a
  unfold unpacked
  rw [← List.drop_drop, List.drop_left' ho, Nat.mul_comm (32 * c), packed, Fips.bitPack_eq, Fips.bitUnpack_eq, a, bitUnpack, bitPack,
    simpleBitUnpack_pack c _ _ (Nat.mod_lt _ (by decide)), rows, Nat.div_add_mod, Nat.mod_eq_of_lt h1]
  omega

theorem hint_on {a a' r r' : Nat → Rq} (ha : ∀ i < 4, a i = a' i) (hr : ∀ i < 4, r i = r' i) {i : Nat} (hi : i < 4) (j : Nat) :
    hint a r i j = hint a' r' i j := by unfold hint; rw [ha i hi, hr i hi]
theorem hintOk_on {a a' r r' : Nat → Rq} (ha : ∀ i < 4, a i = a' i) (hr : ∀ i < 4, r i = r' i) : hintOk a r ↔ hintOk a' r' := by
  unfold hintOk
  simp only [Sig.Encode.weight_to]
  rw [weightTo_congr 4 fun i j hi _ => hint_on ha hr hi j]
  refine and_congr_left' (forall_congr' fun n => forall_congr' fun hn => ?_)
  unfold cent; rw [flat_on ha hn]
theorem passEq_of {p p' : Pass} (h1 : p.ct = p'.ct) (h2 : p.full = p'.full) (h3 : p.okZ = p'.okZ) (h4 : p.okR = p'.okR)
    (h5 : p.okZ = true → p.okR = true → p.okH = p'.okH ∧ (p.okH = true → (∀ n < 1024, p.z n = p'.z n) ∧ ∀ i < 4, ∀ j < 256, p.h i j = p'.h i j)) :
    PassEq p p' := by
  obtain ⟨ct, f, a, b, c, z, h⟩ := p
  obtain ⟨ct', f', a', b', c', z', h'⟩ := p'
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4
  cases a
  · exact ⟨fun q => by cases q <;> cases b <;> simp [Pass.shows, Pass.accepts], by simp [Pass.stops, Pass.accepts],
      by simp [Pass.sig, Pass.accepts]⟩
  cases b
  · exact ⟨fun q => by cases q <;> simp [Pass.shows, Pass.accepts], by simp [Pass.stops, Pass.accepts], by simp [Pass.sig, Pass.accepts]⟩
  obtain ⟨rfl, h6⟩ := h5 rfl rfl
  rcases Bool.eq_false_or_eq_true c with hc | rfl
  rotate_left
  · exact ⟨fun q => by cases q <;> simp [Pass.shows, Pass.accepts], by simp [Pass.stops, Pass.accepts], by simp [Pass.sig, Pass.accepts]⟩
  obtain ⟨ez, eh⟩ := h6 hc
  have r : Pass.rest ⟨ct, f, true, true, c, z, h⟩ = Pass.rest ⟨ct, f, true, true, c, z', h'⟩ := by
    unfold Pass.rest
    dsimp only
    rw [packed_on 18 131072 4 ez, tab_on (g := fun n => (h' (n / 256) (n % 256)).toNat) fun n hn => by rw [eh _ (by omega) _ (by omega)]]
  refine ⟨fun q => ?_, rfl, ?_⟩
  · cases q <;> simp only [Pass.shows, r] <;> rfl
  · have a : sigEncode ct (rows z) h = sigEncode ct (rows z') h' :=
      sigEncode_congr ct (fun l j hl hj => ez (256 * l + j) (by omega)) fun i j hi hj => eh i hi j hj
    show (if (f && true && true && c) = true then sigEncode ct (rows z) h else []) =
      if (f && true && true && c) = true then sigEncode ct (rows z') h' else []
    rw [a]

attribute [local irreducible] tab
theorem high_range (x : Int) : 0 ≤ highBits 95232 x ∧ highBits 95232 x < 44 := by
  have := Rounding.decompose_spec valid x
  omega
theorem view_z (y : Y) (w : Bytes) (a b : List Bool) (z : Nat → Int) (ok : Bool) :
    (view y w a b z ok).z = if (a.or || b.or || !ok) = true then none else some (tab 1024 z) := rfl
theorem real_eq (A : Mat) (chal : Y → Sig.NP Int) (s : Nat → Int) (μ : Bytes) (y : Nat → Int) (Y : Y) : realView A chal s { μ } y Y =
    view Y (high (commitment A { μ } y)) (failZ 0 (cent fun l => polysQ y l + toq (chal Y) * polysQ s l))
      (failR fun i => commitment A { μ } y i - toq (chal Y) * polysQ s (4 + i)) (cent fun l => polysQ y l + toq (chal Y) * polysQ s l)
      (hintPasses (tOf A s) (toq (chal Y)) fun i => commitment A { μ } y i - toq (chal Y) * polysQ s (4 + i)) := rfl
theorem passOf_z (E : Env) (k : Key) (v : View) (n : Nat) : (passOf E k v).z n = (v.z.getD []).getD n 0 := rfl
def t0f (k : Key) (n : Nat) : Int := (power2Round (k.t.getD n 0).val).2
variable {E : Env} {ρ : Rho} {s : Nat → Int}
theorem pass_core {s' t' y' y : Nat → Int} (e1 : ∀ n < 2048, s' n = s n) (e2 : ∀ n < 1024, t' n = t0f (keyAt E ρ s) n)
    (e3 : ∀ n < 1024, y' n = y n) (μ : Bytes) (Y : Y) :
    let c := toq (E.chal Y)
    let z := cent fun l => polysQ y' l + c * polysQ s' l
    let r := fun i => matVec (E.xa ρ) (polysQ y') i - c * polysQ s' (4 + i)
    let ct₀ := fun i => c * polysQ t' i
    PassEq ⟨(bytesOf Y).take 32, full E Y, !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩
      (passOf E (keyAt E ρ s) (realView (E.xa ρ) E.chal s { μ } y Y)) := by
  intro c z r ct₀
  let p := fun l => polysQ y l + c * polysQ s l
  let r' := fun i => commitment (E.xa ρ) { μ } y i - c * polysQ s (4 + i)
  have ey : ∀ l < 4, polysQ y' l = polysQ y l := fun l hl => polysQ_on (n := 4) e3 hl
  have ez : ∀ n < 1024, z n = cent p n := fun n hn => congrArg (Sig.cmod · 8380417)
    (flat_on (n := 4) (fun l hl => by rw [ey l hl, polysQ_on (n := 8) e1 (by omega)]) hn)
  have er : ∀ i < 4, r i = r' i := fun i hi => by
    show _ - _ = commitment _ _ _ _ - _
    rw [commitment_bare, matVec_on _ ey, polysQ_on (n := 8) e1 (by omega)]
  have fz : failZ 0 z = failZ 0 (cent p) := tab_on fun n hn => by rw [ez n hn]
  have fr : failR r = failR r' := tab_on fun n hn => by rw [flat_on (n := 4) er hn]
  refine passEq_of rfl rfl (congrArg (! ·.or) fz) (congrArg (! ·.or) fr) fun a b => ?_
  have hp : hintPasses (tOf (E.xa ρ) s) c r' = decide (hintOk ct₀ r) :=
    decide_eq_decide.2 (hintOk_on (fun i hi => congrArg (c * ·) (polysQ_on (n := 4) e2 hi)) er).symm
  cases ok : decide (hintOk ct₀ r) with
  | false =>
    have v : (realView (E.xa ρ) E.chal s { μ } y Y).z = none := by
      rw [real_eq, view_z]
      refine if_pos ?_
      show ((failZ 0 (cent p)).or || (failR r').or || !hintPasses (tOf (E.xa ρ) s) c r') = true
      rw [hp, ok, Bool.not_false, Bool.or_true]
    refine ⟨?_, fun x => nomatch x⟩
    show false = ((realView (E.xa ρ) E.chal s { μ } y Y).z.isSome && _)
    rw [v]; rfl
  | true =>
  have v : (realView (E.xa ρ) E.chal s { μ } y Y).z = some (tab 1024 (cent p)) := by
    rw [real_eq, view_z]
    refine if_neg ?_
    show ¬ ((failZ 0 (cent p)).or || (failR r').or || !hintPasses (tOf (E.xa ρ) s) c r') = true
    rw [← fz, ← fr, hp, ok]
    simp only [Bool.not_eq_true'] at a b
    rw [a, b]; decide
  let zz := fun n => (((realView (E.xa ρ) E.chal s { μ } y Y).z.getD []).getD n 0 : Int)
  have ezz : ∀ n < 1024, zz n = cent p n := fun n hn => by
    show ((_ : Option (List Int)).getD []).getD n 0 = _
    rw [v]; exact Orc.getD_tab _ _ hn
  have rr : ∀ i < 4, r i = matVec (E.xa ρ) (polysQ zz) i - c * polys (tOf (E.xa ρ) s) i := fun i hi => by
    rw [back_eq (y := polysQ y) _ s (fun l hl => by rw [polysQ_on (n := 4) ezz hl, polysQ_cent]) hi, er i hi]
    show commitment _ _ _ _ - _ = _
    rw [commitment_bare]
  have tt : ∀ i < 4, ct₀ i = c * polysQ (t0f (keyAt E ρ s)) i := fun i hi => congrArg (c * ·) (polysQ_on (n := 4) e2 hi)
  refine ⟨?_, fun _ => ⟨fun n hn => by
    dsimp only; rw [passOf_z, ez n hn, v]; exact (Orc.getD_tab _ _ hn).symm, fun i hi j _ => hint_on tt rr hi j⟩⟩
  show true = ((realView (E.xa ρ) E.chal s { μ } y Y).z.isSome && _)
  rw [show (realView (E.xa ρ) E.chal s { μ } y Y).z.isSome = true from by rw [v]; rfl, Bool.true_and]
  exact ok.symm.trans (decide_eq_decide.2 (hintOk_on tt rr))
end Fc
open Fc
variable {E : Env} {ρ : Rho} {s : Nat → Int}
attribute [local irreducible] tab

/-- An attempt that shows z has passed both tests, and its w1 follows from z and t. -/
theorem real_shown (hs : Problems.Short s) (μ : Bytes) (y : Nat → Int) (Y : Y) {z : Nat → Int}
    (hz : (realView (E.xa ρ) E.chal s { μ } y Y).z = some (tab 1024 z)) : let v := realView (E.xa ρ) E.chal s { μ } y Y
    (v.fz.or || v.fr.or) = false ∧ v.w1 = high fun i => Sig.Polys.matVec (E.xa ρ) (Problems.polysQ z) i -
      Sig.Polys.toq (E.chal Y) * polys (tOf (E.xa ρ) s) i := by
  rw [real_eq] at hz ⊢
  rw [view_z] at hz
  split at hz
  · cases hz
  next ok =>
  have ok := (Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 ok)).1
  refine ⟨ok, ?_⟩
  have ez := fun n (hn : n < 1024) => (tab_inj (Option.some.inj hz) hn).symm
  refine (high_stable (chal_ok E Y) hs (commitment (E.xa ρ) { μ } y) (Bool.or_eq_false_iff.1 ok).2).trans (high_on fun i hi => ?_)
  rw [back_eq (y := polysQ y) _ s (fun l hl => by rw [polysQ_on (n := 4) ez hl, polysQ_cent]) hi, commitment_bare]

theorem real_low (μ : Bytes) (y : Nat → Int) (Y : Y) {z : List Int} (hz : (realView (E.xa ρ) E.chal s { μ } y Y).z = some z) :
    ∀ n < 1024, (cent (fun i => toq (E.chal Y) * polysQ (t0f (keyAt E ρ s)) i) n).natAbs < 95232 := by
  rw [real_eq, view_z] at hz
  split at hz
  · cases hz
  next ok =>
  have a := (Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 ok)).2
  rw [Bool.not_eq_false'] at a
  exact (_root_.of_decide_eq_true a).1
/-- A valid signature with the w1 and z of an attempt is the signature of this attempt. -/
theorem shown_sig (k : Key) {σ : Bytes} (hσ : IsBytes σ) {w1} (hw : sigW1 E k σ = some w1) (μ : Y) {v : View}
    (hc : Sig.Encode.sigC σ = (bytesOf v.y).take 32) (hf : full E v.y = true) (ok : (v.fz.or || v.fr.or) = false)
    (hz : v.z = some (tab 1024 (solOf E k σ w1 μ).z)) (h1 : v.w1 = Sig.Encode.w1Encode w1)
    (hv : v.w1 = high fun i => Sig.Polys.matVec (E.xa k.ρ) (Problems.polysQ (solOf E k σ w1 μ).z) i -
      Sig.Polys.toq (E.chal v.y) * polys k.t i)
    (hb : ∀ n < 1024, (cent (fun i => toq (E.chal v.y) * polysQ (t0f k) i) n).natAbs < 95232) :
    (passOf E k v).accepts = true ∧ (passOf E k v).sig = σ := by
  rw [show (solOf E k σ w1 μ).z = sigFlat σ from rfl] at hz hv
  unfold sigW1 at hw
  split at hw
  rotate_left
  · cases hw
  next len =>
  obtain ⟨hh, e, rfl⟩ := Option.map_eq_some_iff.1 hw
  have ec : E.sib (sigC σ) = E.chal v.y := by rw [hc]; rfl
  rw [ec] at h1
  let c := toq (E.chal v.y)
  let zz := fun n => ((v.z.getD []).getD n 0 : Int)
  let r := fun i => matVec (E.xa k.ρ) (polysQ zz) i - c * polys k.t i
  let ct₀ := fun i => c * polysQ (t0f k) i
  have ezz : ∀ n < 1024, zz n = sigFlat σ n := fun n hn => by
    show (v.z.getD []).getD n 0 = _
    rw [hz]; exact Orc.getD_tab _ _ hn
  have m : ∀ i, matVec (E.xa k.ρ) (polysQ zz) i = matVec (E.xa k.ρ) (polysQ (sigFlat σ)) i :=
    matVec_on _ fun l hl => polysQ_on (n := 4) ezz hl
  have ew := w1Encode_inj (b := fun i j => highBits 95232 (coef (matVec (E.xa k.ρ) (polysQ (sigFlat σ)) i - c * polys k.t i) j))
    (useHints_range _ _ _ _ hh) (fun i j => high_range _) (h1.symm.trans hv)
  have eh : ∀ i j, i < 4 → j < 256 → hint ct₀ r i j = hh i j := fun i j hi hj => by
    have ap : approx (E.xa k.ρ) (fun i => ofInts fun j => (k.t1 i j : Int)) c (sigZ σ) i = r i + ct₀ i := by
      have a : polys k.t i = (ofInts fun j => (k.t1 i j : Int)) * 8192 + polysQ (t0f k) i :=
        (Problems.PK.t_split k i).trans (congrArg _ (Orc.toq_ofCoeffs _))
      show approx _ _ _ _ _ = matVec _ (polysQ zz) i - c * polys k.t i + c * polysQ (t0f k) i
      rw [m, a, show polysQ (sigFlat σ) = fun l => ofInts (sigZ σ l) from funext (Problems.PK.polysQ_sigFlat σ), approx]
      grind
    have u := hint_unique _ _ _ (ew i j hi hj)
    rw [u, ap, ← m]
    rw [hint, Rounding.makeHint_eq]
    show (highBits _ _ != highBits _ _) = (highBits _ _ != highBits _ (coef (r i) j))
    rw [Rounding.highBits_congr 95232 (r := coef (r i + ct₀ i) j) (s := coef (r i) j + coef (ct₀ i) j) (by rw [coef_add]; omega),
      show coef (r i) j + coef (ct₀ i) j + -coef (ct₀ i) j = coef (r i) j by omega]
  have good : hintOk ct₀ r := ⟨hb,
    by have := weight_sigH e; simp only [Sig.Encode.weight_to] at this ⊢; rwa [weightTo_congr 4 eh]⟩
  have acc : (passOf E k v).accepts = true := by
    show (full E v.y && !v.fz.or && !v.fr.or && (v.z.isSome && decide (hintOk ct₀ r))) = true
    rw [show v.z.isSome = true from by rw [hz]; rfl, hf, (Bool.or_eq_false_iff.1 ok).1, (Bool.or_eq_false_iff.1 ok).2, decide_eq_true good]; rfl
  refine ⟨acc, (if_pos acc).trans ?_⟩
  show sigEncode ((bytesOf v.y).take 32) (rows zz) (hint ct₀ r) = σ
  rw [← hc, sigEncode_congr _ (z' := sigZ σ) (fun l j hl hj => ?_) eh, sig_canonical σ len.1 hσ hh e]
  rw [rows, ezz _ (by omega), sigFlat, (idx l hj).1, (idx l hj).2]
end MlDsa.Signer.Sd
