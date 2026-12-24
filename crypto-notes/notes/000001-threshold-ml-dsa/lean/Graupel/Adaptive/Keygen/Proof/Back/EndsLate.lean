import Graupel.Adaptive.Keygen.Proof.Back.EndsOpened
import Graupel.Proof.Tamper.Release.Ending
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # The way back: a valid signature on a value μ that was not released gives a key-only forgery, where the change names r -/
noncomputable section
namespace Graupel.Adaptive.After.Exact.Late
open Classical Function Graupel.Proof.Hops.Tool
open Common (Game Gains World)
open Graupel.Tamper (Named late game any ora mm bm upto upto_le own_late profile_late lateOn lateOn_via)
open Graupel.Tamper.Phase (phases early heard early_rest reading_none fixed_phases fixed_early le_phases upto_split)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

open Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind')
open Graupel.Key (bothLaw keys Hinted accepting spare)
open Graupel.Release (serving fixed_serving fixed_noted Freed)
open Graupel.Release.End (forges_le looping_le)
open Graupel.Tamper.Release.End (Tilts listing_le pairing listed unseen_nonneg upto_leaves)

/-! ## The rate of acceptance at a short r -/
/-- A short vector r: entries of at most 64, and a move. -/
def Slight (r : Δ) : Prop := ∃ (u : Fin 128 → ℝ) (d : Tamper.Near), (∀ k, |u k| ≤ 64) ∧ r = fun k => u k + d.1 k
theorem tilts {E : Engine} (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) {k : Sign.Plain} (good : SetAt.Good k.pk.A) {r : Δ} (h : Slight r) :
    Tilts E (shift r k) := by
  obtain ⟨u, d, hu, rfl⟩ := h
  exact Tamper.Release.End.tilts cap (k := { k with r := u }) ⟨good, hu⟩ d
/-- The run names short vectors alone. -/
abbrev Shortly {Q α : Type} {R : Q → Type} (p : Prog (Q ⊕ Δ) (Named R Δ) α) : Prop :=
  Law.Calls (Sum.elim (fun _ => false) fun r => decide (¬ Slight r)) p 0
theorem upto_short {Q α : Type} {R : Q → Type} {a : (x : Q) → R x} {Φ Ψ Ψ' : Δ → Prog Q R α → ℝ≥0∞}
    (h : ∀ d q, Slight d → Φ d q ≤ Ψ d q + Ψ' d q) {p} (l : Shortly p) : upto a Φ p ≤ upto a Ψ p + upto a Ψ' p := by
  induction p with
  | ret b => exact zero_le
  | draw q f ih => exact (avg_le_avg fun b hb => ih b (l b hb)).trans_eq (Hyb.avg_add ..)
  | ask y f ih =>
    rcases y with x | d
    · exact ih _ (l.2 _)
    · exact h _ _ (by_contra fun n => absurd l.1 (by simp [n]))
/-- The simulated game and the forger, which both set r at the change. -/
def plain := game (Graupel.Release.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)) Sign.Call.isOra
  fun (d : Δ) s => (true, (shift d s.1.1, s.1.2), s.2)
def toForger := late (LastMessage.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Δ) s => pure (true, shift d s.1, s.2)

/-! ## The game with two tables, and the simulated game -/
def paired (new : Bool) := game (LastMessage.End.paired caps engine.toEngine new) Sign.Call.isOra
  fun (d : Δ) s => (true, shift d s.1, s.2)
/-- The two phases under the key k, on the oracles of the games. -/
def staged (rest : Sign.Plain → Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output → Prog Sign.Inner Inner.Ans Bool)
    (B : Caller) (k : Sign.Plain) := phases (early call) (fun d q => rest (shift d k) q) false (B k.given)
theorem paired_eq (new B) : (paired new).chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged (pairing new) B) (fun _ => none) true).toReal := by
  refine Tamper.Phase.chance_phases Inner.dist (sample (keys caps)) Sign.Plain.given (fun k => (k, Tries.start, fun _ => none, fun _ => none))
    (Sign.hosting caps (twin caps engine.toEngine new) (·.pk)) (fun o s => spared engine.toEngine s.1 o s.2) _
    (fun (d : Δ) s => (shift d s.1, s.2)) (early call) (fun k x hx => ?_) (early_rest _) B
  rcases x with z | _ | _ <;> try cases hx
  exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
theorem plain_eq (B) : plain.chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged listed B) (fun _ => none) true).toReal := by
  refine (Tamper.Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Freed.start))
    (Graupel.Release.noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) _
    (fun (d : Δ) s => ((shift d s.1.1, s.1.2), s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  rw [Core.lazy_sample, keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  rw [PMF.bind_bind]
  rfl
theorem fixed_staged (G : (z : Sign.Inner) → z.Ans) (rest B k) : fixed G (staged rest B k) true =
    upto (heard G) (fun d q => fixed G (rest (shift d k) q) true) (B k.given) := fixed_phases G (fixed_early fun _ => rfl) ..
theorem plain_le (B) (short : ∀ i, Shortly (B i)) : plain.chance B ≤ unseen * (paired true).chance B + looped.chance B + 1 / 2 ^ 198 := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [plain_eq, paired_eq, looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le (lazy_le bothLaw _ _ _ _ _ fun g => ?_) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) unseen_nonneg (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few caps rfl))
  rw [← avg_mul, ← avg_add, ← avg_add]
  refine (bind_true ..).trans_le (avg_le_avg fun k _ => ?_)
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_staged ..).trans_le ((upto_short (Ψ := fun d q => .ofReal unseen *
    fixed (inside g) (pairing true (shift d k) q) true) (fun d q slight => ?_) (short _)).trans (add_le_add
      (((upto_le _ fun _ _ => le_self_add).trans_eq (add_zero _)).trans_eq (congrArg _ (fixed_staged ..).symm))
      (fixed_phases g (fixed_early fun z => (yields_outer g z).fixed) ..).ge)))
  refine (fixed_noted caps (Sign.simulated caps engine.toEngine call) (·.pk) _
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) (shift d k) _
    ((.start, fun _ => none), .start)).trans_le ((avg_le_avg fun r _ => forges_le caps _ g _ r.1 r.2).trans ((avg_add ..).trans_le
      (add_le_add ((listing_le caps _ (tilts (fun l => (Gamma.capped engine.toEngine _ _ _ _ Head.certified l).imp_left le_of_lt)
        fine.1 slight) g fine.1 q).trans_eq (congrArg _ ?_))
        (looping_le caps _ g _ q))))
  exact (fixed_hosted caps _ _ (twin caps engine.toEngine true) (fun o s => spared engine.toEngine s.1 o s.2) _ _ _).symm

/-! ## From the game that reads the true hash to the forger -/
def forged (B : Caller) : Key.Mixed Bool := sample (keys caps) >>= fun k => split (fun k q =>
  run (sparing caps engine.toEngine Sign.outer k) caps k.pk (fun o _ => pure (o.getD spare)) q (.start, fun _ => none)) spare B k >>=
    fun f => accepting k.pk (some f)
theorem nma_forged (B) : World.rom.nma65 true (toForger.run B) = (lazy bothLaw (forged B) (fun _ => none) true).toReal := by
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
  · refine congrArg (· >>= _) ((Tamper.Phase.serve_early (LastMessage.toForger caps engine.toEngine) _ _ _ (fun (d : Δ) s => (shift d s.1, s.2))
      (ora := early Sign.outer) (fun x hx => ?_) (early_rest _) _).trans ?_)
    · rcases x with z | _ | _ <;> try cases hx
      exact (mm ..).trans (congrArg (_ <$> ·) (reading_none Sign.outer z))
    · refine congrArg (phases _ · spare _) (funext fun d => funext fun q => ?_)
      exact (congrArg (· >>= _) (serve_hosting ..)).trans (bm ..)
  · cases z <;> rfl
theorem paired_le (B) (few : ∀ i, Leaves Hinted (B i)) : (paired false).chance B ≤ World.rom.nma65 true (toForger.run B) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [paired_eq, nma_forged, ← lazy_outer]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [fixed_outer]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm)
  refine (fixed_staged ..).trans_le ((upto_leaves (fun d q l => ?_) (few _)).trans
    (le_phases g (fixed_early fun z => (yields_outer g z).fixed) ..))
  refine ((fixed_hosted caps _ _ (twin caps engine.toEngine false) (fun o s => spared engine.toEngine s.1 o s.2) _ _ _).trans_le
    (spared_le caps _ g (shift d k) q l)).trans_eq (congrArg (fixed g · true) (Eq.symm ?_))
  exact Law.bind_assoc ..

/-! ## Reading the true hash in place of fresh values costs one redraw -/
section
open Graupel.Proof.Sign.SetAt hiding boxed kept after left listed room serve_eq proj calls_opens serve_spends worth
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
variable (C : Caps) (E : Engine)
abbrev shifts {σ : Type} (d : Δ) (s : Sign.Plain × σ) : Sign.Plain × σ := (shift d s.1, s.2)
def boxed := late (toBox C E) Sign.Call.isOra any false fun (d : Δ) s => pure (true, shifts d s)
def pairedAt (new : Bool) : Game Sign.Given (Named InReply Δ) Sign.Output := lateOn Inner.dist
  ((fun k => (k.given, k, Tries.start, fun _ => none, fun _ => none)) <$> sample (keys C)) (Sign.hosting C (twin C E new) (·.pk))
  (fun o s => spared E s.1 o s.2) Sign.Call.isOra any shifts
theorem box_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((boxed C E).run B) = (pairedAt C E new).chance B := by
  rw [Core.Anew.game_eq, boxed, Tamper.box_late (toBox C E) shifts, pairedAt, ← lateOn_via (ν := Inner.dist)
    (ν' := laws Inner.dist fun _ : Bytes => unif Out) (fun z => back z <$> call (SetAt.place z))
    fun p => tools.tables.1 _ _ _ _ SetAt.Both.Ans _ _ SetAt.place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toBox C E).host (Hop.under Inner.Ans (SetAt.box C new)) x s) =
      (SetAt.down C g new s.2 ((boxing C E s.1.1).serve C s.1.1.pk x s.1.2)).map fun r => (r.1.1, (s.1.1, r.1.2), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) : fixed g ((Sign.hosting C (twin C E new) (·.pk) x s).via fun z => back z <$> call (SetAt.place z)) =
      (fixed (merged g) ((twin C E new s.1).serve C s.1.pk x s.2)).map fun r => (r.1, s.1, r.2) :=
    (fixed_route ..).trans (fixed_map ..)
  have last (g : SetAt.Table) (o) (s : (toBox C E).σ × ℕ × Cover) :
      fixed g (((toBox C E).last o s.1).serve (Hop.under Inner.Ans (SetAt.box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (tested (Sign.read SetAt.asking s.1.2.2) s.1.1.pk s.1.2.1.mus (s.1.2.2 · = none) o)).map
          fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine Tamper.late_live (Z := SetAt.Both) (V := SetAt.Both.Ans) (proj E) (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) (fun _ _ => rfl) fun _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E g new good.2 x t.2.1 t.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (down_of C g new (yields_tested (yields_read' C g new _ t.2.2) _ _ _ _))).trans ?_)
    rw [fixed_route, spared, ((yields_tested (yields_vis _ _) _ _ _ _).map _).fixed, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem near (B) (v : Gains) (bounds : v.Bounds ora B) : Common.Near ((pairedAt C E true).chance B) ((pairedAt C E false).chance B)
    (v.freshX 1 (Sign.own C) C.tries eCell) (v.freshE 1 (Sign.own C) C.tries eCell) := by
  have own : (boxed C E).Own ora SetAt.asks B (Sign.own C) := by
    refine own_late (L := toBox C E) (move := fun d s => pure (true, shifts d s)) (fun s => SetAt.left C E s.2.1) (fun _ k _ => ?_)
      (fun x s n hx h => Law.spends_map.2 (serve_spends C E x s.2 n hx h)) (fun _ _ _ l => l)
      (fun o s => Law.calls_map.2 (Law.calls_mono (calls_tested ..) (by unfold SetAt.left; omega))) B
    show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
    unfold Sign.own; omega
  have pass := Pass.bounds_layer (L := boxed C E) (none, (keys C).support_nonempty.some, .start, fun _ => none)
    (profile_late (LastMessage.End.profile C E)) own bounds
  have := tools.redraws Bytes Pair Out ((boxed C E).run B) (v.under (max · 1) (Sign.own C)) C.tries eCell true
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [box_eq C E true, box_eq C E (!true)] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
theorem paired_at (new B) : (paired new).chance B = (pairedAt caps engine.toEngine new).chance B := Tamper.late_on
end
theorem ending (B) (v : Gains) (b : v.Bounds ora B) (few : ∀ i, Leaves Key.Hinted (B i)) (short : ∀ i, Shortly (B i)) :
    plain.chance B ≤ unseen * (√(World.rom.nma65 true (toForger.run B) + v.freshE 1 (Sign.own caps) caps.tries eCell) +
      v.freshX 1 (Sign.own caps) caps.tries eCell) ^ 2 + (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + 1 / 2 ^ 198) := by
  have n := near caps engine.toEngine B v b
  rw [← paired_at, ← paired_at] at n
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (paired_le B few) _) le_rfl n)
  have c := plain_le B short
  have d := looped_le B v b
  have e := mul_le_mul_of_nonneg_left a Tamper.Release.End.unseen_nonneg
  linarith
end Graupel.Adaptive.After.Exact.Late
