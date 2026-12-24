import Refine.Nunatak.Proof.JoinedLink.Any
import Refine.Nunatak.Proof.WholeLink.Kmac
import Refine.Nunatak.Proof.Whole.HonestRare
/-! # The run with a forged MAC as a win, on uniform bytes -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Sid B32 PairKey hiddenKey RState RandState Seed)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Output macWins)
open _root_.Nunatak.Engine.Wire (table val val_aside val_eager via_aside)
open _root_.Nunatak.Engine.Labels
open _root_.Nunatak.Whole (Raw fromRaw leftRaw HoldsRaw low_raw seed_raw raw_eager)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable (C : Outside) (c : Corruption) (h : Coded) (A : Adversary Output) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
/-- The hidden seeds and pads are read off uniform bytes. A sampler that runs past its bytes counts as a win. -/
def rawRun : world.Prog Prop :=
  aside (fun _ => unif (Raw padLen)) ((fun r => r.1 ∨ r.2) <$> (splitRun C c h false A).serve (fromRaw e e') False)
theorem raw_coupled {N : ℕ}
    (hB : ∀ x, ((toWire c C.O.mac A).rest x).Calls (Nunatak.Engine.Wire.back Nunatak.Engine.FAsk.isRead) N) :
    mean (lawWith (leftRaw (W := world) e e' shut padLen) (splitRun C c h false A) (False, fun _ => none, fun _ => none, ()))
        (fun r => ind (r.1 ∨ r.2.1)) ≤
      val (right (W := world) shut gfField etaMac padLen) (splitRun C c h false A) (fun _ => none, fun _ => none, ()) ind +
        N * (197 * (260 * Rd.eps)) := by
  let ν := Nunatak.Engine.ν gfField etaMac
  let μ := Nunatak.Engine.Wire.Hash.ν
  let Bs (T : Pairs gfField etaMac) (t₁ : ((y : Hash) → Option y.Reply) × ((y : Call gfField etaMac) → Option y.Reply) × Prop ×
      (Party × Sid → Option (Place → Fin 256)) × (PadAt → Option (Fin padLen → Fin 256)) × Unit) (t₂ : ((y : Hash) → Option y.Reply) ×
      ((y : Call gfField etaMac) → Option y.Reply) × (Party × Sid → Option Sd) × (PadAt → Option (Fin padLen → Fin 256)) × Unit) :
      Prop := t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ HoldsRaw e e' T t₁.2.2 t₂.2.2
  have low : ∀ T y, Nunatak.Engine.Labels.Calm
      (under (under (leftRaw (W := world) e e' shut padLen) (Common.keeps ν)) (Common.keeps μ))
      (under (under (right (W := world) shut gfField etaMac padLen) (Common.keeps ν)) (Common.keeps μ)) (Bs T)
      (call (.inl (.inl (.inl y)))) := by
    rintro T y ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ⟨e1, e2, h⟩
    refine Cp.call ?_
    simp only [under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((low_raw (W := world) e e' shut T y _ _ h).mono (fun _ _ r => ⟨r.1, e1, e2, r.2⟩) le_rfl le_rfl)
  let R := WithR (Two (Two world.R fun _ : PadAt => Fin padLen → Fin 256) fun _ : Party × Sid => Sd)
  have k := played_cp C c h false A (G₁ := under (under (leftRaw (W := world) e e' shut padLen) (Common.keeps ν)) (Common.keeps μ))
    (G₂ := under (under (right (W := world) shut gfField etaMac padLen) (Common.keeps ν)) (Common.keeps μ)) (Bs := Bs) (δ := 260 * Rd.eps)
    (lift := oracle) (hash := fun y => call (R := R) (.inr y)) (seed := fun p s => call (R := R) (.inl (.inl (.inr (p, s)))))
    (pad := fun p s i j => call (R := R) (.inl (.inl (.inl (.inr (p, s, i, j)))))) ?_ ?_ ?_ (fun T p s i j => low T (.inr (p, s, i, j))) hB
    (t₁ := (fun _ => none, fun _ => none, False, fun _ => none, fun _ => none, ()))
    (t₂ := (fun _ => none, fun _ => none, fun _ => none, fun _ => none, ()))
    ⟨rfl, rfl, rfl, id, fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ _ h => absurd h (by simp)⟩⟩
  · have := k (fun r => ind (r.1 ∨ r.2.2.2.1)) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' h =>
      h.elim (fun h => (ind_le_one _).trans (ind_pos h).ge) fun ⟨h, T, t⟩ => ind_mono fun a => h ▸ a.resolve_right t.2.2.2.1
    rw [one_mul] at this
    unfold Nunatak.Engine.Wire.val splitRun alone aside
    simp only [mean_lawWith_map, mean_lawWith_serve]
    exact this
  · rintro T (y | y)
    · exact y.elim
    rintro ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ⟨e1, e2, h⟩
    obtain rfl : b = b' := e2
    refine Cp.call (x := Sum.inl (Sum.inr y)) ?_
    rw [under_keeps_inl, under_keeps_inl]
    rcases hy : b y with _ | v
    · rw [under_keeps_none _ _ hy, under_keeps_none _ _ hy, PMF.map_comp, PMF.map_comp]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, e1, by rw [r]; rfl, h⟩) le_rfl le_rfl)
    · rw [under_keeps_some _ _ hy, under_keeps_some _ _ hy, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, e1, rfl, h⟩
  · rintro p sd K rq T ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ok ⟨e1, e2, h⟩
    refine Cp.call (x := Sum.inl (Sum.inl (Sum.inr (p, sd)))) ?_
    simp only [under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((seed_raw (W := world) e e' shut (p, sd) K rq T _ _ ok h).mono
      (fun _ _ ⟨T', h1, h2⟩ => ⟨T', ⟨e1, e2, h1⟩, h2⟩) le_rfl le_rfl)
  · rintro T y ⟨a, t₁⟩ ⟨a', t₂⟩ ⟨e1, h⟩
    obtain rfl : a = a' := e1
    refine Cp.call (x := Sum.inr y) ?_
    rcases hy : a y with _ | v
    · rw [under_keeps_none _ _ hy, under_keeps_none _ _ hy]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, by rw [r], h⟩) le_rfl le_rfl)
    · rw [under_keeps_some _ _ hy, under_keeps_some _ _ hy]
      exact Coupled.pure ⟨rfl, rfl, h⟩
/-- On uniform records, an adversary with no signature wins only by a slip or a forged body. -/
theorem open_rare (quiet : ∀ x, Leaves (fun o : Output => (Code.sigOf (bytes o.sig.val)).ct = []) (A.rest x)) {m d o}
    (makes : A.Makes m d o) : letI := EarlyRule.specified
    world.Pr (aside (fun _ => unif Record) (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw false (toWire c C.O.mac A))) ≤
      Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o := by
  letI := EarlyRule.specified
  obtain ⟨-, n, w⟩ := counts c C.O.mac A m d o makes
  have p := fun o m hv hs hx => Nunatak.Engine.Wire.passes _ _ _ _ (crateCode h) C.Fw c (toWire c C.O.mac A) o m hv hs hx
  have bad := Nunatak.Engine.Bound.badBound _ _ _ _ (Nunatak.Engine.Wire.seeds C.Fw) false c
    (Nunatak.Engine.Wire.toLink c (crateCode h) C.Fw (toWire c C.O.mac A)) (budget m d o) fun y =>
    ⟨p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.2.2) y⟩
  have link := Nunatak.Engine.Wire.realizes world _ _ _ (crateCode h) C.Fw false c (toWire c C.O.mac A) _ _ n
  rw [rand_eq c _ _ fun y => Code.leaves_map (Code.leaves_serve (P := fun r : Bytes × Sig => r.2.ct = [])
    (Code.leaves_map (Code.leaves_serve (P := fun r : Bytes × Sig => r.2.ct = []) (Code.leaves_map
      (Code.leaves_serve (P := fun r : Code.Output => (Code.sigOf (bytes r.sig.val)).ct = []) (quiet _) _ _)) _ _)) _ _)] at link
  have f : world.env.Pr (Prod.fst <$> (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw false (toWire c C.O.mac A)).serve
      (Common.Channels.underKeys C.Fw) fun _ => none) =
      world.Pr (Nunatak.Engine.Wire.game world c (crateCode h) C.Fw false (toWire c C.O.mac A)) :=
    congrArg ENNReal.toReal ((odds_val _).trans ((Nunatak.Engine.Wire.first_end c _ _ shut false _ ()).trans (odds_val _).symm))
  unfold Common.Channels.prfMany at link
  rw [f] at link
  change world.env.Pr _ ≤ _
  dsimp only at bad
  linarith
theorem raw_le (quiet : ∀ x, Leaves (fun o : Output => (Code.sigOf (bytes o.sig.val)).ct = []) (A.rest x)) {m d o}
    (makes : A.Makes m d o) : world.Pr (rawRun C c h A e e') ≤
      Nunatak.Whole.engineLoss gfField (budget m d o) (2 * d) o + macWins C.O.mac (forger C c h A) := by
  letI := EarlyRule.specified
  have top (p : world.Prog Prop) : Code.odds p ≠ ⊤ := PMF.apply_ne_top _ _
  have random : Code.odds (rawRun C c h A e e') ≤
      Code.odds (aside (fun _ => unif Record) (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw false (toWire c C.O.mac A))) +
        Code.odds (aside (fun _ => unif Record) (solver C c h A)) + .ofReal (((3 * d : ℕ) : ℝ) / 2 ^ 304) := by
    have r : val (right (W := world) shut gfField etaMac padLen) (splitRun C c h false A) (fun _ => none, fun _ => none, ()) ind =
        mean (table (Party × Sid) Record) fun ρ => Code.odds ((splitRun C c h false A).via
          (fromTables (W := world) (fun x => (ρ x).1) fun x => (ρ (x.1, x.2.1)).2 x.2.2.1 x.2.2.2)) := by
      rw [val_eager]
      simp only [val_eager, via_via, odds_val]
      rw [Nunatak.Engine.Wire.mean_table_split fun A' P => val shut ((splitRun C c h false A).via (fromTables (W := world) A' P)) () ind,
        mean_comm]
      rfl
    rw [odds_val, rawRun, raw_eager (W := world)]
    refine (raw_coupled C c h A e e' fun x => ((counts c C.O.mac A m d o makes).2.2 x).2.2.2.2.1).trans
      (add_le_add ?_ (loss_le _ 197 le_rfl))
    rw [r, odds_table, odds_table, ← mean_add]
    refine mean_mono _ fun ρ _ => ?_
    rw [split_records, open_records, solver_records]
    simp only [Code.odds, Env.law_map, ← mean_ind_true, mean_map]
    refine (mean_mono _ fun a _ => ind_mono fun x => ?_).trans (mean_ind_or_le _ _ _)
    exact (Classical.em (wonAt false a)).imp_right fun n => ⟨x.resolve_left n, fun y => n (.inr y)⟩
  have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨top _, top _⟩, ENNReal.ofReal_ne_top⟩) random
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨top _, top _⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add (top _) (top _),
    ENNReal.toReal_ofReal (by positivity)] at a
  have b := (forged h C c _ A).1
  have z := open_rare C c h A quiet makes
  change world.Pr _ ≤ world.Pr _ + world.Pr _ + _ at a
  have reads : ((budget m d o).reads : ℝ) = ((3 * d : ℕ) : ℝ) := rfl
  unfold Nunatak.Whole.engineLoss
  rw [reads]
  linarith

end Refine.Nunatak.Whole
