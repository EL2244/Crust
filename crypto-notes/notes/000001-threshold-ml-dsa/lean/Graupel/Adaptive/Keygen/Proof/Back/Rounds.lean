import Graupel.Adaptive.Keygen.Proof.Back.Rounds.Flags
import Graupel.Adaptive.Keygen.Proof.Back.Rounds.Stack
open Common.Hop Common.Hop.Key Graupel.Rejection
/-! # The way back: Lemma 7 in the game below the table -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Sign
open Common (Game)
open Graupel.Keygen.Whole (Halves)
open Graupel.Tamper (Named wider mm bm)
open Graupel.IdealKeygen (Drift Choice)
open Graupel.IdealKeygen.Gate (drifted)
open Graupel.Release (Freed noting)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Signer.least offsetPoint firstGood
namespace Round
variable {σ : Type} (rel : Bool) (g : (z : Oracles) → z.Ans)

/-! ## The simulated signer reads r through verdicts alone -/
abbrev Asker := Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output
abbrev data (ρ : Key) (A : Mat) (T : Vec 6 Fq) (r : Fin 128 → ℝ) : Sign.Plain := ⟨⟨ρ, A, high T⟩, T, r⟩
abbrev signer := Sign.simulated caps Graupel.engine.toEngine (R := Inner.Ans) call
/-- The chance that the caller p forges against the simulator with the vector r. -/
def won (ρ : Key) (A : Mat) (T : Vec 6 Fq) (p : Asker) (r : Fin 128 → ℝ) : ℝ≥0∞ := let g' z := g (.inr (.inr (.inr z)))
  Gamma.worth Graupel.engine.toEngine caps.tries (Prod.fst <$> (if rel then Tamper.Release.Gate.environment caps g' (bare ρ A T) p
    else Tamper.Phase.environment caps g' (bare ρ A T) p).serve (flagging caps Graupel.engine.toEngine) ([], [])) r 0
theorem won_opened (ρ A T p r) : Common.fixed (fun z => g (.inr (.inr (.inr z)))) (Prog.serve (Sign.hosting caps signer (·.pk)) p
    (data ρ A T r, .start, fun _ => none) >>= fun y => (signer y.2.1).forges y.2.1.pk y.1 y.2.2) true = won false g ρ A T p r := by
  refine (congrArg (Common.fixed _ · true) ((congrArg (· >>= _) (serve_hosting ..)).trans (bm ..))).trans ?_
  exact Tamper.Phase.fired_flags Graupel.engine.toEngine (fun z => g (.inr (.inr (.inr z)))) (bare ρ A T) p r
theorem won_noted (ρ A T p r) : Common.fixed (fun z => g (.inr (.inr (.inr z)))) (Prog.serve (noting caps signer (·.pk)) p
    ((data ρ A T r, .start, fun _ => none), .start) >>= fun y => (signer y.2.1.1).forges y.2.1.1.pk y.1
      (if rel then (Release.relisted y.2.1 y.2.2.freed).2 else y.2.1.2)) true = won rel g ρ A T p r := by
  cases rel
  · refine Eq.trans (congrArg (Common.fixed _ · true) ?_) (won_opened g ρ A T p r)
    rw [← Common.serve_abs (h := noting caps signer (·.pk)) (h' := Sign.hosting caps signer (·.pk)) Prod.fst
      (fun _ _ => (mm ..).trans (id_map _)) p ((data ρ A T r, .start, fun _ => none), .start), bm]
    rfl
  · refine (congrArg (Common.fixed _ · true) (Release.run_noting caps signer (·.pk)
      (fun o s => (signer s.1.1).forges s.1.1.pk o (Release.read s)) ..)).trans ?_
    exact Tamper.Release.Gate.fired_flags Graupel.engine.toEngine (fun z => g (.inr (.inr (.inr z)))) (bare ρ A T) p r

/-! ## The two games at a fixed table -/
variable (S : After.Caller After.ideal)
abbrev Rest := Choice → GeneratorSeed × Tamper.Near → Prog (Signer.Call Sign.Top Sign.Batch) (Signer.Reply caps Graupel.engine) Sign.Output → ℝ≥0∞
/-- The value of S on uniform halves c0, where Ψ gives the value after the change. -/
def value (P : Plant Graupel.engine.toEngine) (T : Vec 6 Fq) (Ψ : Rest) : ℝ≥0∞ := before (heard g P)
  (fun c f => avg (unif Halves) fun b => between (heard g P) (Ψ c) (f (some b))) (S ⟨P.rho, T, P.seed, 0, 0⟩)
/-- The mean over the key and the halves c1. -/
def spread (Ψ : Key → Mat → Vec 6 Fq → Plant Graupel.engine.toEngine → Rest) : ℝ≥0∞ :=
  avg (unif Halves) fun a => avg (unif Key) fun ρ => avg (unif Mat) fun A => avg Stock.key fun s => avg (unif Key) fun seed =>
    value g S ⟨ρ, seed, A, a.1, a.2⟩ (image A s) (Ψ ρ A (image A s) ⟨ρ, seed, A, a.1, a.2⟩)
theorem spread_le {Ψ Ψ'} {c e : ℝ≥0∞} (h : ∀ ρ A T P x d q, Ψ ρ A T P x d q ≤ c * Ψ' ρ A T P x d q + e) :
    spread g S Ψ ≤ c * spread g S Ψ' + e :=
  affine fun _ => affine fun _ => affine fun _ => affine fun _ => affine fun _ =>
    before_le _ (fun _ _ => affine fun _ => between_le _ (h _ _ _ _ _) _) _
theorem reorder {α β K X Y : Type} [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (μ : PMF α) (ν : PMF β)
    (F : α → β → K → K × (X × X) × Y × Y → ℝ≥0∞) :
    (avg μ fun A => avg ν fun s => avg (unif K) fun ρ => avg (unif _) (F A s ρ)) = avg (unif (X × Y)) fun a => avg (unif K) fun ρ =>
      avg μ fun A => avg ν fun s => avg (unif K) fun k => avg (unif (X × Y)) fun b => F A s ρ (k, (a.1, b.1), a.2, b.2) := by
  have e (G : K × (X × X) × Y × Y → ℝ≥0∞) : avg (unif _) G = avg (unif (X × Y)) fun a => avg (unif K) fun k =>
      avg (unif (X × Y)) fun b => G (k, (a.1, b.1), a.2, b.2) := by
    simp only [Table.avg_prod]
    refine (Key.avg_comm ..).trans (congrArg _ (funext fun a => ?_))
    refine (congrArg _ (funext fun k => Key.avg_comm ..)).trans (Key.avg_comm ..)
  simp only [e]
  refine (congrArg _ (funext fun A => (congrArg _ (funext fun s => Key.avg_comm ..)).trans (Key.avg_comm ..))).trans
    ((Key.avg_comm ..).trans (congrArg _ (funext fun a => ?_)))
  exact (congrArg _ (funext fun A => Key.avg_comm ..)).trans (Key.avg_comm ..)
section
variable {f : Prog Inner Inner.Ans (Sign.Given × σ)} {h : (x : Sign.Call Inner (Fin 8)) → σ → Prog Inner Inner.Ans (InReply x × σ)}
  {l : Sign.Output → σ → Prog Inner Inner.Ans Bool} (st : Sign.Plain → σ) (ora : ∀ k z, h (.ora z) (st k) = (·, st k) <$> call z)
  (lost : ∀ s, l none s = pure false)
  (wins : ∀ ρ A T p r, val (base g f h l).host (base g f h l).fin p (st (data ρ A T r)) = won rel g ρ A T p r)
include ora lost wins
theorem grid_worth (mv : Drift → σ → σ) (moves : ∀ d ρ A T r, mv d (st (data ρ A T r)) = st (data ρ A T (drifted d r)))
    (first : ∀ F, avg (Common.fixed (fun z => g (.inr (.inr (.inr z)))) f) F = avg (unif Mat) fun A => avg Stock.key fun s =>
      avg (unif Key) fun ρ => avg (gridGaussian caps.bits) fun r => F ((ρ, A, image A s), st (data ρ A (image A s) r))) :
    (Game.fix ((After.toCore After.drawn).comp (stack (Game.on Inner.dist f h l) mv)) g).worth S =
      spread g S fun ρ A T P c d q => avg (gridGaussian caps.bits) fun r => won rel g ρ A T (flat g P q) (drifted (c.centre, d.2) r) := by
  let L := After.toCore After.drawn
  refine (congrArg (·.worth S) (fix_eq g f h l _ L.first L.host L.last mv)).trans ((Up.first_under ..).trans
    ((first_below ..).trans ((first _).trans ?_)))
  have one (A T ρ r) (x : Key × (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R) :
      val ((lowest g f h l mv).under L fun z => g (.inl z)).host ((lowest g f h l mv).under L fun z => g (.inl z)).fin
        (S ⟨ρ, T, x.1, 0, 0⟩) (.inl (false, ((x.2.1.2, x.2.2.2), none), ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩), none, start (st (data ρ A T r))) =
      before (heard g ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩) (fun c k => between (heard g ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩)
        (fun d q => won rel g ρ A T (flat g ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩ q) (drifted (c.centre, d.2) r)) (k (some (x.2.1.2, x.2.2.2))))
        (S ⟨ρ, T, x.1, 0, 0⟩) := by
    refine (val_before (heard g ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩) (lowest g f h l mv) (fun z => g (.inl z)) _ (lost_below g f l lost mv _) _
      (fun c => .pure ((x.2.1.2, x.2.2.2), c)) (fun c => (((x.2.1.2, x.2.2.2), some c), ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩))
      (early_fixed g f l (ora _) mv _ _) (fun _ => early_fixed g f l (ora _) mv _ _)
      (fun c F => by rw [avg_pure]; exact val_ret ..) _).trans ?_
    refine congrArg (before _ · _) (funext₂ fun c k => (avg_pure ..).trans (congrArg (between _ · _) (funext₂ fun d q => ?_)))
    exact (after_change g f l mv (c.centre, d.2) _ q).trans ((congrArg _ (moves ..)).trans (wins ..))
  refine Eq.trans ?_ ((reorder (unif Mat) Stock.key fun A s ρ (x : Key × (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R) =>
    avg (gridGaussian caps.bits) fun r => before (heard g ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩) (fun c k =>
      between (heard g ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩) (fun d q => won rel g ρ A (image A s) (flat g ⟨ρ, x.1, A, x.2.1.1, x.2.2.1⟩ q)
        (drifted (c.centre, d.2) r)) (k (some (x.2.1.2, x.2.2.2)))) (S ⟨ρ, image A s, x.1, 0, 0⟩)).trans ?_)
  · refine congrArg _ (funext fun A => congrArg _ (funext fun s => congrArg _ (funext fun ρ =>
      Eq.trans (congrArg _ (funext fun r => ?_)) (Key.avg_comm ..))))
    refine (val_draw ..).trans (congrArg _ (funext fun x => (val_ret ..).trans ?_))
    exact one A _ ρ r x
  refine congrArg _ (funext fun a => congrArg _ (funext fun ρ => congrArg _ (funext fun A => congrArg _
    (funext fun s => congrArg _ (funext fun seed => ?_)))))
  simp only [before_avg, between_avg, value]
theorem coset_worth (s : Pair) (a : Halves) (mv : (Fin 128 → ℝ) → σ → σ) (moves : ∀ r ρ A T, mv r (st (data ρ A T 0)) = st (data ρ A T r))
    (first : ∀ F, avg (Common.fixed (fun z => g (.inr (.inr (.inr z)))) f) F = avg (unif Key) fun ρ => avg (unif Mat) fun A =>
      avg Stock.key fun s => F ((ρ, A, image A s), st (data ρ A (image A s) 0))) :
    (Game.fix ((toRows s a fun _ _ => unif _).comp (stack (Game.on Inner.dist f h l) mv)) g).worth S =
      avg (unif Key) fun ρ => avg (unif Mat) fun A => avg Stock.key fun s' => avg (unif Key) fun seed =>
        value g S ⟨ρ, seed, A, a.1, a.2⟩ (image A s') fun c d q => avg (each 128 fun k => gauss 2 (gammaCentre s k + c.centre.1 k)) fun γ =>
          if ∀ k, |γ k - (gammaCentre s k + c.centre.1 k)| ≤ 52 then won rel g ρ A (image A s') (flat g ⟨ρ, seed, A, a.1, a.2⟩ q)
            (drifted (c.centre, d.2) fun k => γ k - (gammaCentre s k + c.centre.1 k)) else 0 := by
  let L := toRows s a fun _ _ => unif Halves
  refine (congrArg (·.worth S) (fix_eq g f h l _ L.first L.host L.last mv)).trans ((Up.first_under ..).trans
    ((first_below ..).trans ((first _).trans ?_)))
  refine congrArg _ (funext fun ρ => congrArg _ (funext fun A => congrArg _ (funext fun s' => (val_draw ..).trans
    (congrArg _ (funext fun seed => (val_ret ..).trans ?_)))))
  let P : Plant Graupel.engine.toEngine := ⟨ρ, seed, A, a.1, a.2⟩
  let φ := Keygen.Whole.phi (moved A (image A s') s) ⟨⟨ρ, 0, seed, 0, 0⟩, A, a.1, a.2⟩ 0 0
  refine (val_before (heard g P) (lowest g f h l mv) (fun z => g (.inl z)) _ (lost_below g f l lost mv _) ((φ, none), P)
    (fun c => (each 128 fun k => gauss 2 (gammaCentre s k + c.centre.1 k)).bind fun γ => (unif Halves).map fun b =>
      (b + φ, if ∀ k, |γ k - (gammaCentre s k + c.centre.1 k)| ≤ 52 then some fun k => γ k - gammaCentre s k else none))
    (fun r => ((φ, r), P)) (early_fixed g f l (ora _) mv _ _) (fun _ => early_fixed g f l (ora _) mv _ _)
    (fun c F => ?_) _).trans ?_
  · rw [Hyb.avg_bind']
    refine (val_draw ..).trans (congrArg _ (funext fun γ => ?_))
    rw [Hyb.avg_map]
    exact (val_draw ..).trans (congrArg _ (funext fun b => val_ret ..))
  refine congrArg (before _ · _) (funext₂ fun c k => (Hyb.avg_bind' ..).trans ((congrArg _ (funext fun γ => Hyb.avg_map ..)).trans
    ((Key.avg_comm ..).trans ?_)))
  have shift (G : Halves → ℝ≥0∞) : (avg (unif Halves) fun b => G (b + φ)) = avg (unif Halves) G := (Hyb.avg_map (unif Halves) (· + φ) G).symm.trans
    (congrArg (avg · G) ((Reprogram.unif_equiv (Equiv.addRight φ) PMF.pure).trans (PMF.bind_pure _)))
  refine Eq.trans ?_ (shift fun b => between (heard g P) _ (k (some b)))
  refine congrArg _ (funext fun b => ?_)
  dsimp only
  refine (between_avg ..).trans ?_
  refine congrArg (between _ · _) (funext₂ fun d q => congrArg _ (funext fun γ => ?_))
  split_ifs
  · refine (after_change g f l mv _ P q).trans ((congrArg _ (moves ..)).trans ((wins ..).trans (congrArg _ (funext fun i => ?_))))
    simp only [drifted]; ring
  · exact (val_ret ..).trans (After.rest_lost (lost_below g f l lost mv) ..)
end

/-! ## The claim -/
theorem answers_countable : ∀ z : Oracles, Countable z.Ans
  | .inl (.a _) => inferInstanceAs (Countable Mat)
  | .inl (.main _) => inferInstanceAs (Countable rowsSk.R)
  | .inl (.sub _) => inferInstanceAs (Countable rowsOk.R)
  | .inr (.inl (.tau _)) => inferInstanceAs (Countable Dig)
  | .inr (.inl (.name ..)) => inferInstanceAs (Countable Seed)
  | .inr (.inl (.gen _)) => inferInstanceAs (Countable Streams)
  | .inr (.inr (.inl e)) => e.elim
  | .inr (.inr (.inr z)) => inferInstanceAs (Countable z.Ans)
def allLaws : (z : Oracles) → PMF z.Ans := laws (Fixed.dist Graupel.engine.toEngine) (laws Label.dist (laws (fun e => e.elim) Inner.dist))
/-- The game judge below the layer toRows, and its value at a fixed table. -/
abbrev keyless : Game Sign.Given InReply Sign.Output := Game.on Inner.dist
  (do let (ρ, A) ← sample (unif (Key × Mat)); let t := image A (← sample Stock.key)
      pure ((ρ, A, t), (data ρ A t 0, Tries.start, fun _ => none), Freed.start))
  (noting caps signer (·.pk)) fun o s => (signer s.1.1).forges s.1.1.pk o (if rel then (Release.relisted s.1 s.2.freed).2 else s.1.2)
abbrev judging (s : Pair) (a : Halves) :=
  (toRows s a fun _ _ => unif _).comp (stack (keyless rel) fun (r : Fin 128 → ℝ) s => (({ s.1.1 with r }, s.1.2), s.2))
theorem judged_eq (s a) : judged rel s a (fun _ _ => unif _) S = lazy allLaws (Game.play (judging rel s a) S) (fun _ => none) true := by
  have e := (stack_eq exactly (keyless rel) (fun (r : Fin 128 → ℝ) s => (({ s.1.1 with r }, s.1.2), s.2))
    ((toRows s a fun _ _ => unif _).run S)).trans ((chance_comp ..).symm.trans (chance_eq (judging rel s a) S))
  exact (congrArg ENNReal.ofReal e).trans (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))
theorem won_back (ρ A T p) (d : Drift) (a : Fin 128 → ℝ) : avg (gridGaussian caps.bits) (fun r => won rel g ρ A T p (drifted d r)) ≤
    .ofReal (2 ^ (0.0001 : ℝ)) * avg (each 128 fun k => gauss 2 (a k)) (fun γ =>
      if ∀ k, |γ k - a k| ≤ 52 then won rel g ρ A T p (drifted d fun k => γ k - a k) else 0) + .ofReal (2 ^ (-158 : ℝ)) :=
  back (N := caps.tries) le_rfl (by decide) Tamper.Phase.rates d a _
theorem judging_worth (s : Pair) : (avg (unif Halves) fun a => (Game.fix (judging rel s a) g).worth S) = spread g S fun ρ A T P c d q =>
    avg (each 128 fun k => gauss 2 (gammaCentre s k + c.centre.1 k)) fun γ => if ∀ k, |γ k - (gammaCentre s k + c.centre.1 k)| ≤ 52 then
      won rel g ρ A T (flat g P q) (drifted (c.centre, d.2) fun k => γ k - (gammaCentre s k + c.centre.1 k)) else 0 := by
  refine congrArg _ (funext fun a => coset_worth rel g S (fun k => ((k, .start, fun _ => none), .start)) (fun k z => ?_) (fun _ => rfl)
    (fun ρ A T p r => (fixed_run ..).symm.trans (won_noted ..)) s a _ (fun _ _ _ _ => rfl) fun F => ?_)
  · exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (Tamper.Phase.reading_none call z)))
  · refine (Hyb.avg_bind' ..).trans ((Table.avg_prod _).trans (congrArg _ (funext fun ρ => congrArg _ (funext fun A => ?_))))
    exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun s => avg_pure ..))
theorem plains_first {st : Sign.Plain → σ} (F : Sign.Given × σ → ℝ≥0∞) : avg (Common.fixed (fun z => g (.inr (.inr (.inr z))))
    (do let A ← sample (unif Mat); let T ← sample (Stock.key.map (image A)); let k ← sample (plains caps (A, T)); pure (k.given, st k))) F =
      avg (unif Mat) fun A => avg Stock.key fun s => avg (unif Key) fun ρ => avg (gridGaussian caps.bits) fun r =>
        F ((ρ, A, image A s), st (data ρ A (image A s) r)) := by
  refine (Hyb.avg_bind' ..).trans (congrArg _ (funext fun A => (Hyb.avg_bind' ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun s => ?_)))))
  refine (Hyb.avg_bind' ..).trans ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun ρ => (Hyb.avg_map ..).trans ?_)))
  exact congrArg _ (funext fun r => avg_pure ..)
/-- A game whose value at each table is that on the grid lies below the games on the coset. -/
theorem onto_coset (s : Pair) (p : Prog Oracles Oracles.Ans Bool) (e : ∀ g, Common.fixed g p true = spread g S fun ρ A T P c d q =>
    avg (gridGaussian caps.bits) fun r => won rel g ρ A T (flat g P q) (drifted (c.centre, d.2) r)) :
    lazy allLaws p (fun _ => none) true ≤
      .ofReal (2 ^ (-158 : ℝ)) + .ofReal (2 ^ (0.0001 : ℝ)) * mean (unif Halves) fun a => judged rel s a (fun _ _ => unif _) S := by
  have := answers_countable
  have le := lazy_le allLaws p (sample (unif Halves) >>= fun a => Game.play (judging rel s a) S) (pure false)
    (.ofReal (2 ^ (0.0001 : ℝ))) (.ofReal (2 ^ (-158 : ℝ))) fun g => by
      refine (e g).trans_le ((spread_le g S fun ρ A T P c d q =>
        won_back rel g ρ A T _ (c.centre, d.2) fun k => gammaCentre s k + c.centre.1 k).trans
        (add_le_add_left (le_of_eq_of_le (congrArg _ ?_) le_self_add) _))
      exact (judging_worth rel g S s).symm.trans ((congrArg _ (funext fun a => Up.worth_on ..)).trans (bind_true ..).symm)
  have zero : lazy allLaws (pure false) (fun _ => none) true = 0 := PMF.pure_apply_of_ne false true nofun
  have all : lazy allLaws (sample (unif Halves) >>= fun a => Game.play (judging rel s a) S) (fun _ => none) true =
      mean (unif Halves) fun a => judged rel s a (fun _ _ => unif _) S :=
    (bind_true ..).trans (congrArg _ (funext fun a => (judged_eq rel S s a).symm))
  exact le.trans_eq ((add_comm ..).trans (congrArg _ ((congrArg₂ (_ * · + ·) all zero).trans (add_zero _))))
/-- The same for each form of the simulated game. -/
theorem from_grid (s : Pair) (st : Sign.Plain → σ) (h : (x : Sign.Call Inner (Fin 8)) → σ → Prog Inner Inner.Ans (InReply x × σ))
    (l : Sign.Output → σ → Prog Inner Inner.Ans Bool) (mv : Drift → σ → σ) (ora : ∀ k z, h (.ora z) (st k) = (·, st k) <$> call z)
    (lost : ∀ s, l none s = pure false) (moves : ∀ d ρ A T r, mv d (st (data ρ A T r)) = st (data ρ A T (drifted d r)))
    (wins : ∀ (g : (z : Oracles) → z.Ans) ρ A T p r, Common.fixed (fun z => g (.inr (.inr (.inr z))))
      (Prog.serve h p (st (data ρ A T r)) >>= fun y => l y.1 y.2) true = won rel g ρ A T p r) :
    .ofReal (Game.chance (Tamper.late (Game.on Inner.dist (do
        let A ← sample (unif Mat); let T ← sample (Stock.key.map (image A)); let k ← sample (plains caps (A, T)); pure (k.given, st k)) h l)
      Sign.Call.isOra Tamper.any false fun d s => pure (true, mv d s)) ((After.toStatic After.drawn).run (After.freshBlocks After.drawn S))) ≤
      .ofReal (2 ^ (-158 : ℝ)) + .ofReal (2 ^ (0.0001 : ℝ)) * mean (unif Halves) fun a => judged rel s a (fun _ _ => unif _) S := by
  refine ((congrArg ENNReal.ofReal ((stack_eq After.drawn (Game.on Inner.dist _ h l) mv _).trans
    ((chance_comp (After.toCore After.drawn) (stack (Game.on Inner.dist _ h l) mv) S).symm.trans
      (chance_eq ((After.toCore After.drawn).comp (stack (Game.on Inner.dist _ h l) mv)) S)))).trans
    (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))).trans_le (onto_coset rel S s
      (Game.play ((After.toCore After.drawn).comp (stack (Game.on Inner.dist _ h l) mv)) S) fun g => ?_)
  exact (Up.worth_on ..).symm.trans (grid_worth rel g S st ora lost (fun ρ A T p r => (fixed_run ..).symm.trans (wins g ρ A T p r)) mv moves
    (plains_first g))
end Round
open Round in
attribute [local irreducible] judged Game.chance in
theorem rounds : Rounds := fun rel S s => by
  cases rel
  · have := from_grid false S s (fun k => (k, .start, fun _ => none)) (Sign.hosting caps signer (·.pk))
      (fun o s => (signer s.1).forges s.1.pk o s.2) (fun d s => (After.Opened.shift After.Opened.offset d s.1, s.2))
      (fun k z => (mm ..).trans (congrArg (_ <$> ·) (Tamper.Phase.reading_none call z))) (fun _ => rfl) (fun _ _ _ _ _ => rfl) won_opened
    rw [gridded, if_neg nofun]
    exact this
  · have := from_grid true S s (fun k => ((k, .start, fun _ => none), .start)) (noting caps signer (·.pk))
      (fun o s => (signer s.1.1).forges s.1.1.pk o (Release.read s)) (fun d s => (({ s.1.1 with r := drifted d s.1.1.r }, s.1.2), s.2))
      (fun k z => (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (Tamper.Phase.reading_none call z)))) (fun _ => rfl)
      (fun _ _ _ _ _ => rfl) (won_noted true)
    rw [gridded, if_pos rfl]
    exact this
end Graupel.Adaptive.Keygen.Back
