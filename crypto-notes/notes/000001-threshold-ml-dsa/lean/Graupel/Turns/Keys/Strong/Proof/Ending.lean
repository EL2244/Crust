import Graupel.Filter.Main
import Graupel.Proof.IdealKeygen.LowEnding
import Graupel.Proof.LastMessage.NumGains
import Graupel.Proof.Strong.Release.EndAll
import Graupel.Turns.Keys.Strong.Proof.LowPlan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # After key generation, the strong forms: a valid signature at a point that is not spent gives a key-only forgery -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
namespace End
open Classical Function Graupel.Proof.Hops.Tool Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Common (Game Gains World)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind')
open Graupel.Key (bothLaw keys accepting spare)
open Graupel.Tamper (Named any ora mm bm upto upto_le upto_mono own_late profile_late lateOn lateOn_via)
open Graupel.Tamper.Phase (phases early heard early_rest reading_none fixed_phases fixed_early le_phases upto_split)
open Graupel.Tamper.Release.End (Tilts unseen_nonneg)
open Graupel.Release.Marks (Points noting serving noting_eq fixed_serving fixed_noted run_noting calls_choose pointed_profile)
open Graupel.Release.Marks.End (trial yields_trial tracked tracked_le spot answering beaten_le looping_le fixed_paired spot_le spends_shift)
open WithTokens (Moved)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

/-! ## The simulator is the game with two tables, at the moved r -/
section
variable (C : Caps) (E : Engine) (G : (z : Sign.Inner) → z.Ans) {k : Sign.Plain} (tilt : Tilts E k) (good : SetAt.Good k.pk.A)
include tilt good
theorem opens_split (x mu b) (s : Covers) : fixed G ((Sign.simulated C E call k).opens x mu b (vis s)) =
    (fixed G ((Once.twin C E true k).opens x mu b s)).map fun r => (r.1, r.2.1, vis r.2.2) := by
  rw [Tamper.Release.End.opens_split C E G tilt, LastMessage.End.fixed_twin, Once.fixed_twin]
  refine Once.pmf_ext fun F => ?_
  rw [Core.avg_map, Core.avg_map, avg_bind', avg_bind']
  refine congrArg _ (funext fun d => ?_)
  have inj := Once.cells_inj good.2 x mu
  cases d
  · rw [(Once.avg_opening E G good.2 x mu b s _).2]
    simp only [LastMessage.End.opening, avg_bind', Core.avg_map]; rfl
  · rw [(Once.avg_opening E G good.2 x mu b s _).1]
    simp only [LastMessage.End.opening, avg_bind', Core.avg_map, vis_moved, Once.vis_first _ _ (inj _)]
    exact (Once.avg_swap _ fun f => avg (Sign.after k.pk.A k.T f (ballsOf (seen G (vis s)) f) (outcome E k x b true)) fun r =>
      F (r.1, r.2, (vis s).put (x.cells k.pk.A mu r.1) f)).symm
theorem serve_twin (x) (s : Board E) : fixed G ((Sign.simulated C E call k).serve C k.pk x (s.1, vis s.2)) =
    (Once.answers C E G k true x s).map fun r => (r.1, r.2.1, vis r.2.2) := by
  obtain ⟨t, s⟩ := s
  unfold Once.answers
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; rfl
  · rw [serve_more, serve_more]
    show fixed G (_ <$> fresh C E nb _ (vis s)) = (fixed _ (_ <$> fresh C E nb _ s)).map _
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.Anew.fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none => rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e, fixed_map, fixed_map, PMF.map_comp]; rfl
    | some m =>
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (Once.twin C E true k).hash s) (yields_vis _ _),
        yields_digest (hash := (Sign.simulated C E call k).hash (vis s)) (yields_vis _ _), fixed_bind, fixed_bind,
        opens_split C E G tilt good, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => by simp only [comp, fixed_pure, PMF.pure_map])
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, fixed_map, fixed_map, PMF.map_comp]; rfl
theorem listing_le (g : (z : Bytes ⊕ Sign.Inner) → Both z) (luck : Once.Lucky (inside g))
    (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (Graupel.Release.Marks.End.simulating C E g k) (Graupel.Release.Marks.End.listing E g k) p ((.start, fun _ => none), .start) ≤
      .ofReal unseen * val (answering C E k (inside g) true) (spot E k (inside g)) p ((.start, fun _ => none, fun _ => none), .start) := by
  have a := val_proj (h := Graupel.Release.Marks.End.simulating C E g k) (h' := tracked C E (inside g) k)
    (fun s => ((s.1.1.1, vis s.1.1.2), s.2)) (fun x s => by
      rw [Graupel.Release.Marks.End.simulating, fixed_serving, serve_twin C E _ tilt good x s.1.1, tracked, Once.watched, PMF.map_comp,
        PMF.map_comp, PMF.map_comp]; rfl) (Graupel.Release.Marks.End.listing E g k) p (Once.outset E, .start)
  have b := val_proj (h := answering C E k (inside g) true) (h' := tracked C E (inside g) k) (fun s => (s.1.1, s.2))
    (fun x s => by rw [Graupel.Release.Marks.End.answering, fixed_serving, tracked, Once.watched, PMF.map_comp, PMF.map_comp]; rfl)
    (spot E k (inside g)) p (Once.outset E, .start)
  refine a.trans_le ((tracked_le C E _ k good luck p).trans_eq (congrArg _ (Eq.trans ?_ b.symm)))
  refine congrArg (val _ · _ _) (funext fun y => funext fun s => ?_)
  simp only [spot, good, and_true]; rfl
end

/-! ## The moved r -/
variable (o : Origin)
abbrev Caller := Sign.Given → Prog (Sign.Call Sign.Inner (Fin 8) ⊕ Moved o) (Named InReply (Moved o)) Sign.Output
/-- The simulator's data with the vector r moved by the change. -/
def shift (d : Moved o) (k : Sign.Plain) : Sign.Plain := { k with r := fun i => k.r i + slide o d i }
abbrev shifts {σ : Type} (d : Moved o) (s : (Sign.Plain × σ) × Points) : (Sign.Plain × σ) × Points := ((shift o d s.1.1, s.1.2), s.2)
theorem tilts {k : Sign.Plain} (fine : Fine k) (d : Moved o) : Tilts engine.toEngine (shift o d k) := by
  cases o
  exacts [Tamper.Release.End.tilts LastMessage.capped fine d, IdealKeygen.End.tilts LastMessage.capped fine d]
/-- The two phases under the key k, where rest gives the second. -/
def split {Z β : Type} {V : Z → Type} (up : (z : Sign.Inner) → Prog Z V z.Ans)
    (rest : Sign.Plain → Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output → Prog Z V β) (lost : β) (B : Caller o)
    (k : Sign.Plain) : Prog Z V β := phases (early up) (fun d q => rest (shift o d k) q) lost (B k.given)
theorem fixed_split (G : (z : Sign.Inner) → z.Ans) (rest B k) : fixed G (split o call rest false B k) true =
    upto (heard G) (fun d q => fixed G (rest (shift o d k) q) true) (B k.given) := fixed_phases G (fixed_early fun _ => rfl) ..
def cycled (B : Caller o) : Key.Mixed Bool := sample (keys caps) >>= split o Sign.outer (fun k q =>
  q.serve (Key.noting caps engine.toEngine k) (Key.begin engine.toEngine) >>= fun r => Key.loops k.pk r.2.2) false B
theorem cycled_le (B) (v : Gains) (b : v.Bounds ora B) :
    (lazy bothLaw (cycled o B) (fun _ => none) true).toReal ≤ max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) := by
  cases o
  exacts [(Tamper.Phase.looped_eq B).symm.trans_le (Tamper.Phase.looped_le B v b),
    (IdealKeygen.End.looped_eq B).symm.trans_le (IdealKeygen.End.looped_le B v b)]

/-! ## The game with two tables, and the simulated game -/
def paired (new : Bool) := Tamper.late (Graupel.Release.Marks.End.paired caps engine.toEngine new) Sign.Call.isOra any false
  fun d s => pure (true, shifts o d s)
def pairing (new : Bool) (k : Sign.Plain) (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :=
  q.serve (noting caps (Once.twin caps engine.toEngine new) (·.pk)) ((k, .start, fun _ => none, fun _ => none), .start) >>=
    fun r => trial (Sign.read call (vis r.2.1.2.2)) r.2.1.1 r.2.1.2.1.mus r.2.1.2.2.1 r.2.2 r.1
def beating (k : Sign.Plain) (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :=
  q.serve (noting caps (Sign.simulated caps engine.toEngine call) (·.pk)) ((k, .start, fun _ => none), .start) >>=
    fun r => Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk) r.1 r.2
theorem paired_eq (new B) : Game.chance (paired o new) B =
    (lazy Inner.dist (sample (keys caps) >>= split o call (pairing new) false B) (fun _ => none) true).toReal := by
  refine Tamper.Phase.chance_phases Inner.dist (sample (keys caps)) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none, fun _ => none), Points.start)) (noting caps (Once.twin caps engine.toEngine new) (·.pk))
    (fun y s => trial (Sign.read call (vis s.1.2.2)) s.1.1 s.1.2.1.mus s.1.2.2.1 s.2 y) _ (shifts o) (early call) (fun k x hx => ?_)
    (early_rest _) B
  rcases x with z | _ | _ <;> try cases hx
  exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
theorem plain_eq (B) : Game.chance (plain o) B =
    (lazy Inner.dist (sample (keys caps) >>= split o call beating false B) (fun _ => none) true).toReal := by
  refine (Tamper.Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Points.start)) (noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk)) _ (shifts o) (early call) (fun k x hx => ?_)
    (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  rw [Core.lazy_sample, keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  rw [PMF.bind_bind]
  rfl
theorem plain_le (B) : Game.chance (plain o) B ≤ unseen * Game.chance (paired o true) B +
    (lazy bothLaw (cycled o B) (fun _ => none) true).toReal + (1 / 2 ^ 198 + 1 / 2 ^ 300) := by
  rw [plain_eq, paired_eq, ← lazy_outer, ← lazy_outer]
  refine real_le ((Once.lazy_luck Filter.rate _ _ _ _ (.ofReal (1 / 2 ^ 198)) fun g luck => ?_).trans_eq (congrArg _
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) unseen_nonneg
    (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few caps rfl))
  rw [← avg_mul, ← avg_add, ← avg_add]
  refine (bind_true ..).trans_le (avg_le_avg fun k _ => ?_)
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_split ..).trans_le ((upto_split (P := fun _ => True) (Ψ := fun d q => .ofReal unseen *
    fixed (inside g) (pairing true (shift o d k) q) true) (fun d q _ => ?_) (leaves_true _)).trans (add_le_add
      (((upto_le _ fun _ _ => le_self_add).trans_eq (add_zero _)).trans_eq (congrArg _ (fixed_split ..).symm))
      (fixed_phases g (fixed_early fun z => (yields_outer g z).fixed) ..).ge)))
  refine (fixed_noted caps (Sign.simulated caps engine.toEngine call) (·.pk) _
    (Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk)) (shift o d k) _
    ((.start, fun _ => none), .start)).trans_le ((avg_le_avg fun r _ => beaten_le caps _ g _ r.1 r.2).trans ((avg_add ..).trans_le
      (add_le_add ((listing_le caps _ (tilts o fine d) fine.1 g luck q).trans_eq (congrArg _ ?_)) (looping_le caps _ g _ q))))
  exact (fixed_paired caps _ _ _ true _).symm

/-! ## From the game that reads the true hash to the forger -/
def forged (B : Caller o) : Key.Mixed Bool := sample (keys caps) >>= fun k => split o Sign.outer (fun k q =>
  Graupel.Release.Marks.running (OneMore.single caps engine.toEngine Sign.outer k) caps k.pk
    (fun y s => (·.getD spare) <$> s.2.choose (Sign.read Sign.outer s.1.2) k.pk y) q (.start, fun _ => none)) spare B k >>=
    fun f => accepting k.pk (some f)
theorem nma_forged (B) : World.rom.nma65 true ((toForger o).run B) = (lazy bothLaw (forged o B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [forged, Core.lazy_sample, Key.keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((Common.moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Sign.Inner) → PMF (Both z)) (p p' : Key.Mixed Bool) (U : Tab Both) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  refine (same _ bothLaw _ (sample (Rejection.gridGaussian caps.bits) >>= fun r => _) _ (fun z => ?_)
    (congrArg (Prog.draw _) (funext fun r => ?_)) fun z => ?_).trans rfl
  · cases z <;> rfl
  · refine congrArg (· >>= _) ((Tamper.Phase.serve_early (Graupel.Release.Marks.toForger caps engine.toEngine) _ _ _ (shifts o)
      (ora := early Sign.outer) (fun x hx => ?_) (early_rest _) _).trans ?_)
    · rcases x with z | _ | _ <;> try cases hx
      exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none Sign.outer z)))
    · refine congrArg (phases _ · spare _) (funext fun d => funext fun q => ?_)
      exact run_noting caps (OneMore.single caps engine.toEngine Sign.outer) (·.pk)
        (fun y s => (·.getD spare) <$> s.2.choose (Sign.read Sign.outer s.1.2.2) s.1.1.pk y) ..
  · cases z <;> rfl
theorem paired_le (B) : Game.chance (paired o false) B ≤ World.rom.nma65 true ((toForger o).run B) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [paired_eq, nma_forged, ← lazy_outer]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [fixed_outer]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm)
  refine (fixed_split ..).trans_le ((upto_mono _ fun d q => ?_).trans (le_phases g (fixed_early fun z => (yields_outer g z).fixed) ..))
  refine ((fixed_paired caps _ _ _ false _).trans_le (spot_le caps _ g (shift o d k) q)).trans_eq (congrArg (fixed g · true) (Eq.symm ?_))
  exact (Law.bind_assoc ..).trans (bind_congr fun _ => bm ..)

/-! ## Reading the true hash in place of fresh values costs one redraw -/
section
open Graupel.Proof.Sign.SetAt (merged back place_injective back_law fixed_under fixed_route down_of)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
variable (C : Caps) (E : Engine)
def boxed := Tamper.late (Graupel.Release.Marks.End.toBox C E) Sign.Call.isOra any false fun d s => pure (true, shifts o d s)
def pairedAt (new : Bool) : Game Sign.Given (Named InReply (Moved o)) Sign.Output := lateOn Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none, fun _ => none), Points.start)) <$> sample (keys C))
  (noting C (Once.twin C E new) (·.pk)) (fun y s => trial (Sign.read call (vis s.1.2.2)) s.1.1 s.1.2.1.mus s.1.2.2.1 s.2 y)
  Sign.Call.isOra any (shifts o)
theorem box_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((boxed o C E).run B) = (pairedAt o C E new).chance B := by
  rw [Core.Anew.game_eq, boxed, Tamper.box_late (Graupel.Release.Marks.End.toBox C E) (shifts o), pairedAt, ← lateOn_via (ν := Inner.dist)
    (ν' := laws Inner.dist fun _ : Bytes => unif Out) (fun z => back z <$> call (SetAt.place z))
    fun p => tools.tables.1 _ _ _ _ SetAt.Both.Ans _ _ SetAt.place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) :
      fixed g (Law.nest (Graupel.Release.Marks.End.toBox C E).host (Hop.under Inner.Ans (SetAt.box C new)) x s) =
      (SetAt.down C g new s.2 ((Once.boxing C E s.1.1.1).serve C s.1.1.1.pk x s.1.1.2)).map fun r =>
        (r.1.1, ((s.1.1.1, r.1.2), s.1.2.next s.1.1.1.pk.A s.1.1.2.1 r.1.2.1 x r.1.1), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans ((congrArg (SetAt.down C g new s.2)
      (noting_eq C (Once.boxing C E) (·.pk) x s.1)).trans (with_map ..)))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) :
      fixed g ((noting C (Once.twin C E new) (·.pk) x s).via fun z => back z <$> call (SetAt.place z)) =
      (fixed (merged g) ((Once.twin C E new s.1.1).serve C s.1.1.pk x s.1.2)).map fun r =>
        (r.1, (s.1.1, r.2), s.2.next s.1.1.pk.A s.1.2.1 r.2.1 x r.1) := by rw [fixed_route, noting_eq, fixed_map]
  have last (g : SetAt.Table) (y) (s : (Graupel.Release.Marks.End.toBox C E).σ × ℕ × Cover) :
      fixed g (((Graupel.Release.Marks.End.toBox C E).last y s.1).serve (Hop.under Inner.Ans (SetAt.box C new)) s.2 >>=
        fun r => second (pure r.1)) = (SetAt.down C g new s.2 (s.1.2.choose (Sign.read SetAt.asking s.1.1.2.2) s.1.1.1.pk y >>=
          tested (Sign.read SetAt.asking s.1.1.2.2) s.1.1.1.pk s.1.1.2.1.mus (s.1.1.2.2 · = none))).map
          fun r => r.1 && decide (SetAt.Good s.1.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine Tamper.late_live (Z := SetAt.Both) (V := SetAt.Both.Ans)
    (fun s => (((LastMessage.End.proj E s.1).1, s.2), (LastMessage.End.proj E s.1).2)) (fun s => SetAt.Good s.1.1.1.pk.A) (fun g => ?_)
    (fun g x t good => ?_) (fun g y t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g y s bad => ?_)
    (fun _ _ => rfl) fun _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · refine (host g x _).trans ((congrArg _ (Once.serve_eq C E g new good x t.1.2.1 t.1.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g y _).trans ((congrArg _ (down_of C g new (yields_trial (yields_read' C g new _ t.1.2.2) _ _ _ _ _))).trans ?_)
    rw [fixed_route, trial, ((yields_trial (yields_vis _ _) _ _ _ _ _).map _).fixed, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g y s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem near (B) (v : Gains) (bounds : v.Bounds ora B) : Common.Near ((pairedAt o C E true).chance B) ((pairedAt o C E false).chance B)
    (v.freshX 1 (OneMore.own C + 2) C.tries eCell) (v.freshE 1 (OneMore.own C + 2) C.tries eCell) := by
  have own : (boxed o C E).Own ora SetAt.asks B (OneMore.own C + 2) := by
    refine own_late (L := Graupel.Release.Marks.End.toBox C E) (move := fun d s => pure (true, shifts o d s))
      (fun s => Once.left C E s.1.2.1 + 2) (fun _ k _ => ?_) (fun x s n hx h => ?_) (fun _ _ _ l => l)
      (fun y s => Law.calls_map.2 (calls_le (calls_choose (d := 1) s.2 _ (calls_read _) y) (fun _ => calls_tested ..)
        (by unfold Once.left; omega))) B
    · show (C.tries - 0) * 66 + 6 + 2 ≤ OneMore.own C + 2 - 0
      unfold OneMore.own; omega
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact Law.spends_map.2 (Law.spends_map.2 (spends_shift 2 (Once.serve_spends C E x s.1.2 n hx (by omega))))
  have pass := Pass.bounds_layer (L := boxed o C E) (none, ((keys C).support_nonempty.some, .start, fun _ => none), .start)
    (profile_late (pointed_profile (Once.profile C E))) own bounds
  have := tools.redraws Bytes Common.Pair Out ((boxed o C E).run B) (v.under (max · 1) (OneMore.own C + 2)) C.tries eCell true
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [box_eq o C E true, box_eq o C E (!true)] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
theorem paired_at (new B) : Game.chance (paired o new) B = (pairedAt o caps engine.toEngine new).chance B := Tamper.late_on
end
end End
set_option exponentiation.threshold 400 in
theorem ends : Ending := fun o B v _ b => by
  have n := End.near o caps engine.toEngine B v b
  rw [← End.paired_at, ← End.paired_at] at n
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (End.paired_le o B) _) le_rfl n)
  have c := End.plain_le o B
  have d := End.cycled_le o B v b
  have e := mul_le_mul_of_nonneg_left a Tamper.Release.End.unseen_nonneg
  linarith
end Graupel.Turns.Keys.Strong
