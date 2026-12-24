import Graupel.Proof.IdealKeygen.LowEnding
import Graupel.Proof.IdealKeygen.Opened.LowSet
open Common Common.Hop Common.Stock Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Rejection
/-! # Graupel after the ideal key generation, first online round: from the simulated game to key-only forgery -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Function Common Graupel.Proof Graupel.Proof.Hops.Tool Graupel.Proof.Sign Graupel.Key
open Common (Game Gains World)
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Tamper (ora mm bm)
open Graupel.Tamper.Phase (phases via_phases early early_rest reading_none fixed_phases fixed_early le_phases upto_split)
open Graupel.IdealKeygen.End (shift split cycled)
open scoped ENNReal
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

def ends {β : Type} (last : Sign.Plain → Sign.Output → Tries engine.Block × Cover → Key.Mixed β) (k : Sign.Plain)
    (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) : Key.Mixed β :=
  run (Sign.simulated caps engine.toEngine Sign.outer k) caps k.pk (last k) q (.start, fun _ => none)
def wonHere (B : End.Caller) : Key.Mixed Bool :=
  sample (keys caps) >>= split (ends fun k => (Sign.simulated caps engine.toEngine Sign.outer k).forges k.pk) false B
def forged (B : End.Caller) : Key.Mixed Bool := sample (keys caps) >>= fun k =>
  split (ends fun _ o _ => pure (o.getD spare)) spare B k >>= fun f => accepting k.pk (some f)
theorem fixed_le (g) (B : End.Caller) (few : ∀ i, Leaves Hinted (B i)) :
    fixed g (wonHere B) true ≤ 1 * fixed g (forged B) true + fixed g (cycled B) true + 0 := by
  rw [one_mul, add_zero]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_)
    ((avg_add ..).trans (congrArg₂ _ (bind_true ..) (bind_true ..)).symm))
  have e (rest : Drift → _ → Key.Mixed Bool) := fixed_phases g (fixed_early fun z => (yields_outer g z).fixed) rest (B k.given)
  refine (e _).trans_le ((upto_split (fun d q l => ?_) (few _)).trans (add_le_add
    (le_phases g (fixed_early fun z => (yields_outer g z).fixed) ..) (e _).ge))
  have same : (ends (fun _ o _ => pure (o.getD spare)) (shift d k) q >>= fun f => accepting k.pk (some f)) =
    ends (fun k o _ => accepting k.pk o) (shift d k) q := Law.bind_assoc ..
  rw [same, ends, ends, ← show (begin engine.toEngine).1 = (Tries.start, fun _ => none) from rfl, run_noting, run_noting,
    fixed_bind, fixed_bind, fixed_bind, bind_true, bind_true, bind_true, ← avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨a, b⟩ := serve_keeps g (noting_tidy caps engine.toEngine g (shift d k)) l _
    ⟨fun _ h => (h rfl).elim, fun h => (List.not_mem_nil h).elim⟩ r hr
  exact last_le caps engine.toEngine g _ r.1 r.2 a b
theorem plain_won (B) : plain.chance B = (lazy bothLaw (wonHere B) (fun _ => none) true).toReal := by
  refine (Tamper.Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => (k, Tries.start, fun _ => none)) (Sign.hosting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1).forges s.1.pk o s.2) _
    (fun (d : Drift) s => (shift d s.1, s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
  rw [wonHere, Core.lazy_sample, keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind (Stock.key.map (image A))) (funext fun T => congrArg (PMF.bind (plains caps (A, T))) (funext fun k => ?_))
  refine (Moment.tables.1 _ _ _ _ Both Inner.dist bothLaw toBoth fromBoth _
      (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _)).symm.trans ?_
  rw [show (fun z => fromBoth z <$> call (toBoth z)) = Sign.outer from funext (by rintro ((_ | _) | _) <;> rfl)]
  refine congrArg (lazy _ · _) ((via_phases ..).trans ?_)
  congr 1
  · funext x; cases x <;> first | rfl | exact Table.via_call ..
  · funext d q
    refine (congrArg (Prog.via _) ((congrArg (· >>= _) (serve_hosting ..)).trans (bm ..))).trans ?_
    simp only [ends, run, Hop.via_bind, Hop.via_serve, Table.via_code, Table.via_forges, routed_simulated, Table.via_call]
theorem nma_forged (B) : World.rom.nma65 true (toForger.run B) = (lazy bothLaw (forged B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [forged, Core.lazy_sample, keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Inner) → PMF (Both z)) (p p' : Key.Mixed Bool) (U : Tab Both) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  refine (same _ bothLaw _ (sample (gridGaussian caps.bits) >>= fun r => _) _ (fun z => ?_)
    (congrArg (Prog.draw _) (funext fun r => ?_)) fun z => ?_).trans rfl
  · cases z <;> rfl
  · refine congrArg (· >>= _) ((Tamper.Phase.serve_early (Graupel.toForger caps engine.toEngine) _ _ _ (fun (d : Drift) s => (shift d s.1, s.2))
      (ora := early Sign.outer) (fun x hx => ?_) (early_rest _) _).trans ?_)
    · rcases x with z | _ | _ <;> try cases hx
      exact (mm ..).trans (congrArg (_ <$> ·) (reading_none Sign.outer z))
    · refine congrArg (phases _ · spare _) (funext fun d => funext fun q => ?_)
      exact (congrArg (· >>= _) (serve_hosting ..)).trans (bm ..)
  · cases z <;> rfl
theorem ending (B) (v : Gains) (b : v.Bounds ora B) (few : ∀ i, Leaves Key.Hinted (B i)) :
    plain.chance B ≤ World.rom.nma65 true (toForger.run B) + max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  have h := lazy_le bothLaw _ _ _ 1 0 fun g => fixed_le g B few
  rw [one_mul, add_zero] at h
  refine le_trans ?_ (add_le_add_right (End.looped_le B v b) _)
  rw [plain_won, nma_forged, End.looped_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) h
end Graupel.IdealKeygen.Opened
