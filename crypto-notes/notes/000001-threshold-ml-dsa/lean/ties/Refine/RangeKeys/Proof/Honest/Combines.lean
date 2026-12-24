import Refine.RangeKeys.Proof.Honest.Plan
import Refine.RangeKeys.Proof.Game.Oracles
import Refine.Nilas.Proof.Assemble
import Refine.Nilas.Proof.Signs.Outputs
import Refine.Nilas.Proof.Bodies
import Nilas.Proof.CorrectAlgebra
/-! # Combine on true shares, and when Assemble gives a signature -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Classical
open Refine.Nilas (FullBall RealH RealA aOf)
open Refine.Nilas.Signs (w1Encode_flat take_real)
variable {R : Run}

/-- ExpandA on a seed, where it ends. -/
def expanded (s : Rho) : Mat :=
  match Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn s) with | some A => Fips204.toMat A | none => 0
theorem expanded_eq {s : Rho} {A} (e : Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn s) = some A) :
    expanded s = Fips204.toMat A := by rw [expanded, e]
/-- Oracles whose matrix comes from the seed ρ by ExpandA. -/
def seededAt (O : Refine.Nilas.Oracles) (ρ : Rho) : Refine.Nilas.Oracles :=
  { O with g := fun _ _ i => (List.ofFn ρ)[i]!, mat := expanded }
theorem seeded_real (O : Refine.Nilas.Oracles) (ρ : Rho) : RealA (seededAt O ρ) := fun s A e r c k => by
  rw [show (seededAt O ρ).mat = expanded from rfl, expanded_eq e, Fips204.toMat]
theorem seeded_a (O : Refine.Nilas.Oracles) {a : Rho × Mat}
    (h : ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn a.1), a.2 = Fips204.toMat A) :
    aOf (seededAt O a.1) = a := by
  obtain ⟨A, e, h⟩ := h
  have r : fix 32 (Refine.Nilas.first ((List.ofFn a.1)[·]!) 32) = a.1 := by
    rw [Code.first_get _ List.length_ofFn, fix_ofFn]
  rw [aOf, show (seededAt O a.1).mat = expanded from rfl, show ∀ l x, (seededAt O a.1).g l x = ((List.ofFn a.1)[·]!) from
    fun _ _ => rfl, r, expanded_eq (Option.mem_def.1 e), ← h]
theorem seed_of (a : Rho × Mat) (t : Vec 6 Fq) : (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 = List.ofFn a.1 := by
  rw [Fips204.pkDecode_form, PK.encode_form, Fips204.part, List.drop_zero]
  exact List.take_left' List.length_ofFn
theorem shifted (z₀ : Vec 5 Fq) (κ : Fin 16) : Fips204.flat (Vector.ofFn fun i : Fin 5 => Vector.ofFn fun k : Fin 256 =>
    (List.ofFn z₀)[256 * i.val + k.val]! + if i.val = 0 ∧ k.val = κ.val then 1 else 0) = z₀ + modq (Nilas.unit κ) :=
  funext fun i => by
    have e : (i.val / 256 = 0 ∧ i.val % 256 = κ.val) ↔
        i = finProdFinEquiv ((0 : Fin 5), (⟨κ.val, by omega⟩ : Fin 256)) := by
      rw [Fin.ext_iff, finProdFinEquiv_apply_val]
      show _ ↔ i.val = κ.val + 256 * 0
      omega
    simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod, ofFn_get,
      Pi.add_apply, modq, Nilas.unit, e]
    split <;> simp
theorem assemble_at {O : Refine.Nilas.Oracles} (hH : RealH O) {a : Rho × Mat}
    (ha : ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn a.1), a.2 = Fips204.toMat A)
    {x : Key} {t : Vec 6 Fq} (hx : x.pk = (PK.of a t).encode) {ct : Bytes} (hb : FullBall ct) (κ : Fin 16) (w1 c₀) (z₀ : Vec 5 Fq) :
    let z := z₀ + modq (Nilas.unit κ)
    let u := a.2.app z - scale (sampleInBall (O.h ct)) (scaleUp (high t)); let h := Nilas.hintsFor u w1
    (x.assemble ⟨κ.val, w1, ct, c₀⟩ (List.ofFn z₀)).isSome ↔
      (∀ i, useHint (h i) (u i) = w1 i) ∧ size (centred z) < 524288 - 196 ∧ weight h ≤ 55 := by
  have ea := seeded_a O ha
  have := Refine.Nilas.assemble_model (O := seededAt O a.1) hH (seeded_real _ _) hb t
    (by obtain ⟨B, e, -⟩ := ha; rw [ea, seed_of, Option.mem_def.1 e]; rfl)
    (Vector.ofFn fun i => Vector.ofFn fun k => (List.ofFn z₀)[256 * i.val + k.val]! + if i.val = 0 ∧ k.val = κ.val then 1 else 0)
    (Vector.ofFn fun i => Vector.ofFn fun k => ((w1 (finProdFinEquiv (i, k))).val : ℤ)) w1 fun i => by
      simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn]
      exact congrArg (fun j => ((w1 j).val : ℤ)) (finProdFinEquiv.apply_symm_apply i)
  rw [ea, shifted, show (seededAt O a.1).h = O.h from rfl] at this
  intro z u h
  rw [Key.assemble, hx]
  refine (congrArg (·.isSome = true) this).to_iff.trans ?_
  split
  · next c => exact iff_of_true rfl c
  · next c => exact iff_of_false nofun c
theorem assemble_iff (h : R.Fair) (hb : FullBall R.c.1) (z₀ : Vec 5 Fq) :
    let A := R.g.a.2; let r : ℤ := R.g.row.radius.val; let W := ShortLived.dec R.w
    let z := z₀ + modq (Nilas.unit (ShortLived.pick r A W))
    let u := A.app z - scale R.c.2 (scaleUp (high (image A R.s))); let h := Nilas.hintsFor u (ShortLived.steered r A W)
    (R.key.assemble R.found (List.ofFn z₀)).isSome ↔
      (∀ i, useHint (h i) (u i) = ShortLived.steered r A W i) ∧ size (centred z) < 524288 - 196 ∧ weight h ≤ 55 := by
  have c : R.c.2 = sampleInBall (R.O.h R.c.1) := by simp only [Run.c, challenge]
  have := assemble_at h.std.h h.std.a (x := R.key) (t := image R.g.a.2 R.s) rfl hb
    (ShortLived.pick R.g.row.radius.val R.g.a.2 (ShortLived.dec R.w))
    (ShortLived.steered R.g.row.radius.val R.g.a.2 (ShortLived.dec R.w)) R.c.2 z₀
  rw [← c] at this
  exact this

theorem assembled_verifies (h : R.Fair) (z σ) (hz : R.key.assemble R.found z = some σ) :
    Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used R.pk R.M σ R.ctx = some (some true) := by
  have hH := h.std.h
  have := h.ctx
  rw [Fips204.verify, if_neg (by omega), Refine.Nilas.formatted_eq]
  refine congrArg (some <$> ·) (Fips204.assembleSound _ (.inr (.inl rfl)) _ _ _ _ _ _ _ _ (encode_length _) ?_ hz)
  rw [w1Encode_flat _ R.found.w1 fun i => by
    simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn]
    exact congrArg (fun j => ((R.found.w1 j).val : ℤ)) (finProdFinEquiv.apply_symm_apply i),
    show R.found.ct = take 48 (R.O.h (R.mu ++ w1Encode R.found.w1)) by simp only [Run.found, Run.c, challenge], Run.mu,
    take_real hH _ (by norm_num), take_real hH _ (by norm_num), take_real hH _ (by norm_num)]
  rfl

theorem quiet_assembles (h : R.Fair) (q : R.Quiet) :
    (R.key.assemble R.found (List.ofFn (modq (R.y.1 + scale R.c.2 R.s.1)))).isSome := by
  obtain ⟨hn, hz, hh, hb⟩ := q
  refine (assemble_iff h hb _).2 ⟨fun i => ?_, hz, hh⟩
  generalize R.g.a.2 = A at *
  generalize (R.g.row.radius.val : ℤ) = r at *
  generalize ShortLived.dec R.w = W at *
  generalize R.c.2 = c at *
  generalize R.s = s at *
  generalize R.y = y at *
  set u := A.app (modq (y.1 + scale c s.1) + modq (Nilas.unit (ShortLived.pick r A W))) - scale c (scaleUp (high (image A s)))
    with hu
  have gap : W + rot (ShortLived.pick r A W).val (ShortLived.column A) - u = _root_.RangeKeys.Progress.noise A c s y W := by
    have := gap_of_response A c y s
    rw [hu, _root_.RangeKeys.Progress.noise, add_sub_assoc (W - _), ← this]
    simp only [app_add, Nilas.app_unit]
    abel
  have := congrFun (useHint_makeHint_vec (r := u) (gap ▸ hn)) i
  rw [add_sub_cancel] at this
  simp only [makeHint_form, add_sub_cancel] at this
  rw [Nilas.hintsFor, ShortLived.steered]
  exact (congrArg (useHint · (u i)) (decide_eq_decide.2 Iff.rfl)).trans this

theorem combine_at {O : Oracles} {g : Group} {x : Key} {t : Attempt g.b} {y : Found} (hp : t.plan = x.plan) (hy : t.found = some y)
    {rs : List Bytes} {T : List ℕ} {rows : List Vals} (hv : vectors g rs 1280 = (T, rows)) (seed : Bytes) :
    (T.length < g.f + 1 → x.combine O g t rs seed = .error .tooFew) ∧ ∀ z, g.f + 1 ≤ T.length →
      atZero (points T) rows (g.f + 1) = z → robust T rows g.f (own O seed 2560) = some (z, []) →
      x.combine O g t rs seed = .ok ((x.assemble y z).elim .missed (.signed · [])) := by
  unfold Key.combine
  simp only [hv, hy, if_neg (not_not.2 hp)]
  refine ⟨fun c => if_pos c, fun z c e₁ e₂ => ?_⟩
  rw [if_neg (not_lt.2 c), e₁, e₂]
  dsimp only
  generalize x.assemble y z = o
  cases o <;> rfl
theorem robust_few {T : List ℕ} (rows : List Vals) {f : ℕ} (w : Vals) (h : T.length < 2 * f + 1) : robust T rows f w = none := by
  have : agreeing (pick (points T) (List.range T.length)) ((pick rows (List.range T.length)).map (inner · (w.take (w.length / 2)))) f =
      none := if_pos (.inl (by simpa [pick] using h))
  simp only [robust, sift, this]; rfl
theorem combine_first {O : Oracles} {g : Group} {x : Key} {t : Attempt g.b} {y : Found} (hp : t.plan = x.plan) (hy : t.found = some y)
    {rs : List Bytes} {T : List ℕ} {rows : List Vals} (hv : vectors g rs 1280 = (T, rows)) (seed : Bytes) (c : g.f + 1 ≤ T.length) :
    let z := x.assemble y (atZero (points T) rows (g.f + 1))
    (∀ σ, z = some σ → x.combine O g t rs seed = .ok (.signed σ [])) ∧
      (z = none → T.length < 2 * g.f + 1 → x.combine O g t rs seed = .error .tooFew) := by
  unfold Key.combine
  simp only [hv, hy, if_neg (not_not.2 hp), if_neg (not_lt.2 c)]
  exact ⟨fun σ e => by rw [e], fun e n => by rw [e, robust_few _ _ n]⟩
theorem combines (h : R.Fair) (D : R.Decodes) : R.Combines := by
  have n := h.sizes
  refine ⟨fun r seed hr => ?_, fun T r seed hT c hr => ?_, assemble_iff h, assembled_verifies h, quiet_assembles h⟩
  · exact (combine_at (t := R.asked) (x := R.key) rfl rfl (D.vectors R.S r 1280 h.rising (by norm_num) hr.1) seed).2 _
      (by omega) (D.zero r _ hr) (D.robust r _ _ hr (by simp [own, vals]))
  · have := combine_first (O := R.O) (t := R.asked) (x := R.key) rfl rfl (D.vectors T r 1280 hT (by norm_num) hr) seed c
    have f := (group_sizes h.ok).2.2.1
    exact ⟨this.1, fun e l => this.2 e (by omega)⟩

end Refine.RangeKeys.Honest
