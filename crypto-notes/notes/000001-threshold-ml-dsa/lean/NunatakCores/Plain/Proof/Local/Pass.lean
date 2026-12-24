import NunatakCores.Plain.Proof.Local.Facts
/-! # A pass is a stock pass, and a stock pass that fits is a pass -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly NunatakCores.Local
open Gyre.Online (Bounds passOut cOf ctOf)
variable {p : Profile} {w : Widths} {κ : Scene p} {A : Mat} {s : Pair} {c : Chal} {x : Draw p} {H : Bytes → Out} {mu : Bytes}
namespace Near

/-- A draw behind `D°` on a nonce with the rounding `g`. -/
structure Drawn (w : Widths) (κ : Scene p) (A : Mat) (x : Draw p) : Prop where
  xi' : x.xi' = planting A x.items.1 x.dither (image A (x.masks.1, -x.masks.2)) (κ.own w A)
  u : ∀ i, x.items.1.u i = κ.arc.g i - κ.arc.U i + p.lift κ.arc.late x.items.1.xi x.items.1.coins i
  range : InRange w x.masks
theorem drawn (ok : Ok p w) (h : x ∈ (κ.start.behind w A (κ.own w A)).support) : Drawn w κ A x := by
  simp only [Start.behind, Start.solved, Scene.start, Born.again, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨m, hm, _, ⟨ξ, -, ω, -, rfl⟩, u', -, cores, hc, rfl⟩ := h
  exact ⟨funext fun i => planted_xi hc i, fun _ => rfl, inRange ok hm⟩
/-- By (T4) the lift of the nonce is true. -/
theorem Drawn.fits (ok : Ok p w) (hb : Bounds c s (image A s)) (d : Drawn w κ A x)
    (t4 : ∀ i, (p.above i + 8 * 196 : ℤ) ≤ (x.resp s c i).val ∧ ((x.resp s c i).val : ℤ) < q - p.below i - 8 * 196) :
    Fits w κ A s c x := by
  refine ⟨d.xi', fun i => ?_, d.range⟩
  obtain ⟨a, b, b'⟩ := ok.range κ.arc.late x.items.1.xi x.items.1.coins i
  have := abs_le.1 (hb.one i); have := t4 i
  have e : p.lift κ.arc.late x.items.1.xi x.items.1.coins i = (x.resp s c i).val - 8 * scale c s.1 i := by
    refine own_lift ?_ b b' (by omega) (by omega)
    rw [a]; push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, Draw.resp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scale_modq]
    ring
  rw [d.u, e]; push_cast
  rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, sub_zero]; rfl
/-- By (T1) the lift of each block is true. -/
theorem view_eq (ok : Ok p w) (hb : Bounds c s (image A s)) (t1 : ∀ i, rest p (κ.D i) + p.above' i + 16 * 196 ≤ (((κ.low x s c i).val : ℤ) : ℚ) ∧
    (((κ.low x s c i).val : ℤ) : ℚ) < rest p (κ.D i) + q - p.below' i - 16 * 196) : κ.view x s c = claimed κ x s c := by
  refine Prod.ext (funext fun i => ?_) rfl
  obtain ⟨a, b, b'⟩ := ok.range' (κ.named (p.slot i)) κ.known.late κ.D (x.items.2 (p.slot i)).xi (x.items.2 (p.slot i)).coins i
  have he := abs_le.1 (hb.two i); have t := t1 i
  simp only [Scene.view, Scene.top, claimed, down]
  generalize p.lift' (κ.named (p.slot i)) κ.known.late (fun i => (κ.D i).val) (x.items.2 (p.slot i)).xi (x.items.2 (p.slot i)).coins i = n at *
  have e : n = (κ.low x s c i).val + 16 * scale c s.2 i := by
    have e0 : (n : Fq) = (((κ.low x s c i).val + 16 * scale c s.2 i : ℤ) : Fq) := by
      rw [a]; push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id, Scene.low, Draw.xi', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scale_modq]
      ring
    obtain ⟨k, hk⟩ := Regularity.dvd_of_cast e0
    generalize scale c s.2 i = e at *
    have e1 : (-196 : ℚ) ≤ e := by exact_mod_cast he.1
    have e2 : (e : ℚ) ≤ 196 := by exact_mod_cast he.2
    have l1 : n - ((κ.low x s c i).val + 16 * e) < 8380417 := by
      have : (n : ℚ) - ((((κ.low x s c i).val : ℤ) : ℚ) + 16 * e) < 8380417 := by
        simp only [q, Nat.cast_ofNat] at b' t; linarith [t.1]
      exact_mod_cast this
    have l2 : ((κ.low x s c i).val + 16 * e) - n < 8380417 := by
      have : ((((κ.low x s c i).val : ℤ) : ℚ) + 16 * e) - (n : ℚ) < 8380417 := by
        simp only [q, Nat.cast_ofNat] at b t; linarith [t.2]
      exact_mod_cast this
    omega
  rw [e]; push_cast
  rw [show (16 : ZMod 16) = 0 from rfl, zero_mul, add_zero]

/-- The draw passes with true lifts, shows `y` and gives the signature `σ`. -/
structure Good (w : Widths) (κ : Scene p) (A : Mat) (H : Bytes → Out) (s : Pair) (mu : Bytes) (y : Outcome) (σ : Sig) (x : Draw p) : Prop where
  fits : Fits w κ A s (cOf H mu y.1.1) x
  valid : κ.Valid w
  view : y.1 = claimed κ x s (cOf H mu y.1.1)
  test : κ.Test w (image A s) (cOf H mu y.1.1) y.1
  rel : y.2 = some x.release
  sig : σ = κ.signature w A (image A s) (ctOf H mu y.1.1) (cOf H mu y.1.1) y.1 x.release
variable {y : Outcome} {σ : Sig}
theorem bounds' (hs : Short s) (H : Bytes → Out) (mu : Bytes) (A : Mat) (v : High) : Bounds (cOf H mu v) s (image A s) :=
  Gyre.Online.bounds _ hs _
theorem Drawn.good (ok : Ok p w) (hs : Short s) (d : Drawn w κ A x) (h : κ.settled w A H s mu x = (y, some σ)) : Good w κ A H s mu y σ x := by
  unfold Scene.settled at h
  dsimp only at h
  split_ifs at h with t
  swap; · simp at h
  obtain ⟨rfl, e⟩ := Prod.mk.inj h
  have hb := bounds' hs H mu A (κ.top x)
  exact ⟨d.fits ok hb fun i => ⟨(max_le_iff.1 (t.2.2.2.2.1 i).1).1, (lt_min_iff.1 (t.2.2.2.2.1 i).2).1⟩, t.1, view_eq ok hb t.2.1, t.2,
    rfl, (Option.some.inj e).symm⟩
theorem Good.settled (ok : Ok p w) (hs : Short s) (g : Good w κ A H s mu y σ x) : κ.settled w A H s mu x = (y, some σ) := by
  have t := g.test
  have e : κ.view x s (cOf H mu y.1.1) = y.1 := (view_eq ok (bounds' hs H mu A _) (by rw [g.view] at t; exact t.1)).trans g.view.symm
  have e1 : κ.top x = y.1.1 := congrArg Prod.fst e
  unfold Scene.settled
  dsimp only
  rw [e1, show Wrapped.chal H mu y.1.1 = cOf H mu y.1.1 from rfl, e, if_pos ⟨g.valid, t⟩, g.sig, ← g.rel]
  rfl
/-- The draw with the residues `ξ` whose lifts are taken as true. Coins play no part. -/
def flat (w : Widths) (κ : Scene p) (A : Mat) (s : Pair) (c : Chal) (ξ : Vec 5 Fq) (m : Pair) (u' : High) : Draw p :=
  let n : Nonce p := ⟨ξ, default, fun i => κ.arc.g i - κ.arc.U i + down 8 (ξ + (8 : Fq) • scale c (modq s.1)) i⟩
  ⟨(n, fun _ => ⟨planting A n u' (image A (m.1, -m.2)) (κ.own w A), default⟩), m, u'⟩
theorem fits_flat {ξ m u'} (h : InRange w m) : Fits w κ A s c (flat w κ A s c ξ m u') := ⟨rfl, fun _ => rfl, h⟩
theorem Fits.flat (F : Fits w κ A s c x) : let x' := flat w κ A s c x.items.1.xi x.masks x.dither
    claimed κ x' s c = claimed κ x s c ∧ x'.release = x.release := by
  intro x'
  have u : x'.items.1.u = x.items.1.u := funext fun i => (F.u i).symm
  have e : x'.xi' = x.xi' := by rw [F.xi', (fits_flat F.range : Fits w κ A s c x').xi', planting, planting, u]; rfl
  exact ⟨by simp only [claimed, Scene.low, e]; rfl, by unfold Draw.release; rw [u]; rfl⟩
theorem Drawn.settled_iff (ok : Ok p w) (hs : Short s) (d : Drawn w κ A x) : κ.settled w A H s mu x = (y, some σ) ↔
    Good w κ A H s mu y σ (flat w κ A s (cOf H mu y.1.1) x.items.1.xi x.masks x.dither) := by
  refine ⟨fun h => ?_, fun g => Good.settled ok hs ?_⟩
  · have g := d.good ok hs h
    obtain ⟨a, b⟩ := g.fits.flat
    exact ⟨fits_flat d.range, g.valid, g.view.trans a.symm, g.test, by rw [b]; exact g.rel, by rw [b]; exact g.sig⟩
  · have t := g.test
    rw [g.view] at t
    have F := d.fits ok (bounds' hs H mu A y.1.1) fun i => ⟨(max_le_iff.1 (t.2.2.2.1 i).1).1, (lt_min_iff.1 (t.2.2.2.1 i).2).1⟩
    obtain ⟨a, b⟩ := F.flat
    exact ⟨F, g.valid, g.view.trans a, g.test, by rw [← b]; exact g.rel, by rw [← b]; exact g.sig⟩

theorem Facts.signature_eq (F : Facts w κ A s c x) (ct : Bytes) :
    κ.signature w A (image A s) ct c (claimed κ x s c) x.release = ⟨ct, κ.nonce w x + scale c (modq s.1),
      makeHint (-scale c (modq (low (image A s)))) (A.app (κ.nonce w x) - scale c (modq s.2) + scale c (modq (low (image A s))))⟩ := by
  unfold Scene.signature
  dsimp only
  rw [show (claimed κ x s c).2.2 = x.resp s c from rfl, F.read, Gyre.Online.rounded_key, Gyre.Online.rest_eq, Gyre.Online.makeHint_eq, F.high]
theorem Good.facts (hs : Short s) (g : Good w κ A H s mu y σ x) : Facts w κ A s (cOf H mu y.1.1) x :=
  Near.facts (bounds' hs H mu A _) g.fits g.valid (g.view ▸ g.test)
theorem Good.pass (hs : Short s) (g : Good w κ A H s mu y σ x) : passOut H A s mu (κ.nonce w x) = some σ := by
  have F := g.facts hs
  have e : highBits (A.app (κ.nonce w x)) = y.1.1 := F.nonce.trans (congrArg Prod.fst g.view).symm
  unfold passOut
  dsimp only
  rw [e, if_pos ⟨F.short, F.small, F.carry, by
    simpa only [weight, Gyre.Online.makeHint_eq, F.high, decide_eq_true_eq] using F.few⟩, g.sig, ← F.signature_eq, ← g.view]

/-- The result of Fit on drawn values. -/
def fitOut (w : Widths) (κ : Scene p) (A : Mat) (H : Bytes → Out) (t : Vec 6 Fq) (σ : Sig) (u : Vec 5 (ZMod 8)) (m : Pair) (u' : High) :
    Option Outcome :=
  let c := sampleInBall (H σ.ct); let r := A.app σ.z - scale c t
  let ψ : Vec 5 ℤ := fun i => 8 * (centred σ.z i + m.1 i + κ.known.m i + G - w.c₀ i) + ((u i).val + κ.arc.U i) - (κ.arc.g i).val
  let ψ' : Vec 6 ℤ := fun i => 16 * (lowBits r i + m.2 i + κ.known.m' i - w.c₀' i) + ((u' i).val + κ.known.U' i) + 8 * G -
    (highBits r i).val
  let v : View := (highBits r, modq ψ', modq ψ)
  if (∀ i, 0 ≤ ψ i ∧ ψ i < q) ∧ (∀ i, 0 ≤ ψ' i ∧ ψ' i < q) ∧ κ.Valid w ∧ κ.Test w t c v
    then some (v, some fun i => 8 * m.1 i + (u i).val) else none
theorem modq_val {n : ℕ} (v : Vec n Fq) : modq (fun i => ((v i).val : ℤ)) = v := funext fun _ => val_cast _
/-- **Forward.** Fit rebuilds the outcome from the signature. -/
theorem Good.fit (hs : Short s) (g : Good w κ A H s mu y σ x) :
    fitOut w κ A H (image A s) σ x.items.1.u x.masks x.dither = some y := by
  have F := g.facts hs
  have v := g.view; have t := g.test
  have e := g.sig
  rw [v, ← congrArg Prod.fst v, F.signature_eq] at e
  have e1 : sampleInBall (H σ.ct) = cOf H mu y.1.1 := by rw [e]; rfl
  have e2 : σ.z = κ.nonce w x + scale (cOf H mu y.1.1) (modq s.1) := by rw [e]
  unfold fitOut
  dsimp only
  rw [e1, e2, Gyre.Online.rest_eq, F.high]
  simp only [F.psi, F.psi', modq_val]
  have v' : ((claimed κ x s (cOf H mu y.1.1)).1, κ.low x s (cOf H mu y.1.1), x.resp s (cOf H mu y.1.1)) = y.1 := v.symm
  rw [v', if_pos ⟨fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩,
    fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩, g.valid, t⟩]
  exact congrArg some (Prod.ext rfl g.rel.symm)
end Near
open Near

theorem stockPass : StockPass := fun p w κ A H s mu σ ok hs x hx h => by
  have g : Good w κ A H s mu (κ.settled w A H s mu x).1 σ x := (drawn ok hx).good ok hs (Prod.ext rfl h)
  refine ⟨Eq.trans ?_ (congrArg pure (g.pass hs)), (g.facts hs).box⟩
  simp only [Nunatak.stockOn, challengeOf, bind_assoc, pure_bind]
  rfl
end NunatakCores.Plain
