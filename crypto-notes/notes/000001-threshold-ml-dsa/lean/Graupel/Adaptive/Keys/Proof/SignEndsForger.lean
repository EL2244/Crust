import Graupel.Proof.Tamper.Ending
open Common Common.Hop Common.Stock Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Rejection
/-! # From the simulated game to key-only forgery at the opening, for any move of the vector r -/
noncomputable section
namespace Graupel.Adaptive.After.Opened
open Classical Function Common Graupel.Proof Graupel.Proof.Hops.Tool Graupel.Proof.Sign Graupel.Key
open Common (Game Gains World)
open Common.Hop (Seen reads logger raise)
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Tamper (Named game late any ora mm bm profile_late own_late)
open Graupel.Tamper.Phase (phases early ends fixed_phases fixed_early upto_split le_phases chance_phases reading_none early_rest via_phases
  serve_early)
open scoped ENNReal
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {Δ : Type} (off : Δ → Fin 128 → ℝ)

/-- The simulator's data with the vector r moved by the change. -/
def shift (d : Δ) (k : Sign.Plain) : Sign.Plain := { k with r := fun i => k.r i + off d i }
abbrev Caller (Δ : Type) := Sign.Given → Prog (Sign.Call Inner (Fin 8) ⊕ Δ) (Named InReply Δ) Sign.Output
/-- The simulated game and the forger, which both move r at the change. -/
def plain := game (Sign.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)) Sign.Call.isOra
  fun (d : Δ) s => (true, shift off d s.1, s.2)
def forger := late (Graupel.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Δ) s => pure (true, shift off d s.1, s.2)
/-- The two phases under the key k, where rest gives the second. -/
def split {β : Type} (rest : Sign.Plain → Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output → Key.Mixed β) (lost : β)
    (B : Caller Δ) (k : Sign.Plain) : Key.Mixed β := phases (early Sign.outer) (fun d q => rest (shift off d k) q) lost (B k.given)
def won (B : Caller Δ) : Key.Mixed Bool :=
  sample (keys caps) >>= split off (ends fun k => (Sign.simulated caps engine.toEngine Sign.outer k).forges k.pk) false B
def forged (B : Caller Δ) : Key.Mixed Bool := sample (keys caps) >>= fun k =>
  split off (ends fun _ o _ => pure (o.getD spare)) spare B k >>= fun f => accepting k.pk (some f)
def cycled (B : Caller Δ) : Key.Mixed Bool := sample (keys caps) >>= split off (fun k q =>
  q.serve (noting caps engine.toEngine k) (begin engine.toEngine) >>= fun r => loops k.pk r.2.2) false B
def looped := game (Key.looped caps engine.toEngine) Sign.Call.isOra fun (d : Δ) s => (true, shift off d s.1, s.2)
theorem fixed_le (g) (B : Caller Δ) (few : ∀ i, Leaves Hinted (B i)) :
    fixed g (won off B) true ≤ 1 * fixed g (forged off B) true + fixed g (cycled off B) true + 0 := by
  rw [one_mul, add_zero]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_)
    ((avg_add ..).trans (congrArg₂ _ (bind_true ..) (bind_true ..)).symm))
  have e (rest : Δ → _ → Key.Mixed Bool) := fixed_phases g (fixed_early fun z => (yields_outer g z).fixed) rest (B k.given)
  refine (e _).trans_le ((upto_split (fun d q l => ?_) (few _)).trans (add_le_add
    (le_phases g (fixed_early fun z => (yields_outer g z).fixed) ..) (e _).ge))
  have same : (ends (fun _ o _ => pure (o.getD spare)) (shift off d k) q >>= fun f => accepting k.pk (some f)) =
    ends (fun k o _ => accepting k.pk o) (shift off d k) q := Law.bind_assoc ..
  rw [same, ends, ends, ← show (begin engine.toEngine).1 = (Tries.start, fun _ => none) from rfl, run_noting, run_noting,
    fixed_bind, fixed_bind, fixed_bind, bind_true, bind_true, bind_true, ← avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨a, b⟩ := serve_keeps g (noting_tidy caps engine.toEngine g (shift off d k)) l _
    ⟨fun _ h => (h rfl).elim, fun h => (List.not_mem_nil h).elim⟩ r hr
  exact last_le caps engine.toEngine g _ r.1 r.2 a b
theorem looped_eq (B) : (looped off).chance B = (lazy bothLaw (cycled off B) (fun _ => none) true).toReal := by
  have h := chance_phases (R := InReply) (α := Sign.Output) bothLaw (sample (keys caps)) Sign.Plain.given
    (fun k => (k, begin engine.toEngine))
    (fun x (s : Sign.Plain × Noted engine.toEngine) => (fun r => (r.1, s.1, r.2)) <$> noting caps engine.toEngine s.1 x s.2)
    (fun _ s => loops s.1.pk s.2.2) Sign.Call.isOra (fun (d : Δ) s => (shift off d s.1, s.2)) (early Sign.outer) (fun k x hx => by
      rcases x with z | _ | _ <;> try cases hx
      simp only [noting, serve_ora, Functor.map_map, named, List.nil_append, ite_self]
      exact congrArg (_ <$> ·) (reading_none Sign.outer z)) (early_rest _) B
  refine h.trans ?_
  refine congrArg (fun p => (lazy bothLaw p (fun _ => none) true).toReal) (bind_congr fun k => ?_)
  refine congrArg (phases _ · false _) (funext fun d => funext fun q => ?_)
  exact (congrArg (· >>= _) (serve_carry (noting caps engine.toEngine) ..)).trans (bm ..)
theorem looped_le (B) (v : Gains) (b : v.Bounds ora B) : (looped off).chance B ≤ max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) := by
  refine le_trans ?_ (((tools.collides _ _ _ _ (looped off) ora Sum.isLeft B).2 v 1 (Sign.own caps)
    (profile_late (Key.profile caps engine.toEngine)) b).2 rare _ (by positivity) few ?_)
  · refine le_of_eq_of_le ((Rule.logged_same (looped off) ora Sum.isLeft B tools.plays tools.fixes).symm.trans
      (Rule.chance_logged (looped off) ora Sum.isLeft B tools.fixes fun b _ => b)) (le_of_le_of_eq ?_
      (Rule.chance_logged (looped off) ora Sum.isLeft B tools.fixes fun _ l => ∃ a ∈ l, a.2 ∈ rare a.1).symm)
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le _ ?_ _)
    refine leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_true _) fun r _ => ?_
    obtain ⟨o, ⟨_ | b, s⟩, l⟩ := r
    · exact fun u => by simp at u
    have e : raise ((looped off).last o (some b, s)) = (if b then · else false) <$> loops s.1.pk s.2.2 :=
      (raise_map ..).trans (congrArg _ (raise_lower _))
    refine (congrArg (fun t => Leaves _ (Prog.serve (logger Sum.isLeft) t l)) e).mpr ?_
    refine (congrArg (Leaves _) (Common.serve_map ..)).mpr (leaves_bind (leaves_loops _ _ _) fun a h u => ?_)
    simp only [decide_eq_true_eq] at u ⊢
    cases b
    exacts [(Bool.false_ne_true u).elim, h u]
  · refine own_late (L := Key.looped caps engine.toEngine) (move := fun d s => pure (true, shift off d s.1, s.2)) (fun s => Key.left caps engine.toEngine s.2) (fun _ k _ => ?_)
      (fun x s n hx h => spends_lower (Law.spends_map.2 (noting_spends caps engine.toEngine s.1 x s.2 n hx h))) (fun _ _ _ h => h)
      (fun o s => calls_lower (calls_le (n := 1) (m := s.2.2.length) (calls_one _)
        (fun _ => Law.calls_map.2 (Law.calls_mono (calls_reads _) (List.length_map ..).le)) ?_)) B
    · show (caps.tries - 0) * 19 + 0 + 1 ≤ Sign.own caps
      unfold Sign.own; omega
    · simp only [Key.left]; omega
theorem plain_won (B) : (plain off).chance B = (lazy bothLaw (won off B) (fun _ => none) true).toReal := by
  refine (chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => (k, Tries.start, fun _ => none)) (Sign.hosting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1).forges s.1.pk o s.2) _
    (fun (d : Δ) s => (shift off d s.1, s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
  rw [won, Core.lazy_sample, keys, PMF.bind_bind]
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
theorem nma_forged (B) : World.rom.nma65 true ((forger off).run B) = (lazy bothLaw (forged off B) (fun _ => none) true).toReal := by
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
  · refine congrArg (· >>= _) ((serve_early (Graupel.toForger caps engine.toEngine) _ _ _ (fun (d : Δ) s => (shift off d s.1, s.2))
      (ora := early Sign.outer) (fun x hx => ?_) (early_rest _) _).trans ?_)
    · rcases x with z | _ | _ <;> try cases hx
      exact (mm ..).trans (congrArg (_ <$> ·) (reading_none Sign.outer z))
    · refine congrArg (phases _ · spare _) (funext fun d => funext fun q => ?_)
      exact (congrArg (· >>= _) (serve_hosting ..)).trans (bm ..)
  · cases z <;> rfl
theorem ending (B) (v : Gains) (b : v.Bounds ora B) (few : ∀ i, Leaves Key.Hinted (B i)) : (plain off).chance B ≤
    World.rom.nma65 true ((forger off).run B) + max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  have h := lazy_le bothLaw _ _ _ 1 0 fun g => fixed_le off g B few
  rw [one_mul, add_zero] at h
  refine le_trans ?_ (add_le_add_right (looped_le off B v b) _)
  rw [plain_won, nma_forged, looped_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) h
end Graupel.Adaptive.After.Opened
