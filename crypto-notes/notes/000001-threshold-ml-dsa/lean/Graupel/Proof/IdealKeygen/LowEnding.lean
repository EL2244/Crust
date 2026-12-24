import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Tamper.Release.Ending
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel after the ideal key generation: a valid signature on a value μ that was not released gives a key-only forgery -/
noncomputable section
namespace Graupel.IdealKeygen
namespace End
open Classical Function Graupel.Proof.Hops.Tool
open Common (Game Gains World)
open Graupel.Tamper (Named late game any ora mm bm upto upto_le own_late profile_late lateOn lateOn_via)
open Graupel.Tamper.Phase (phases early heard early_rest reading_none fixed_phases fixed_early le_phases upto_split)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
abbrev Caller := Sign.Given → Prog (Sign.Call Sign.Inner (Fin 8) ⊕ Drift) (Named InReply Drift) Sign.Output

/-! ## The search for a cycle of the hash -/
section
open Common.Stock Graupel.Key
open Common.Hop (Seen reads logger raise)
/-- The simulator's data with the vector r moved by the change. -/
def shift (d : Drift) (k : Sign.Plain) : Sign.Plain := { k with r := fun i => k.r i + (d.1.1 i + d.2.1 i) }
/-- The two phases under the key k, where rest gives the second. -/
def split {β : Type} (rest : Sign.Plain → Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output → Key.Mixed β) (lost : β)
    (B : Caller) (k : Sign.Plain) : Key.Mixed β := phases (early Sign.outer) (fun d q => rest (shift d k) q) lost (B k.given)
def cycled (B : Caller) : Key.Mixed Bool := sample (keys caps) >>= split (fun k q =>
  q.serve (noting caps engine.toEngine k) (begin engine.toEngine) >>= fun r => loops k.pk r.2.2) false B
def looped := game (Key.looped caps engine.toEngine) Sign.Call.isOra fun (d : Drift) s => (true, shift d s.1, s.2)
theorem looped_eq (B) : looped.chance B = (lazy bothLaw (cycled B) (fun _ => none) true).toReal := by
  have h := Tamper.Phase.chance_phases (R := InReply) (α := Sign.Output) bothLaw (sample (keys caps)) Sign.Plain.given
    (fun k => (k, begin engine.toEngine))
    (fun x (s : Sign.Plain × Noted engine.toEngine) => (fun r => (r.1, s.1, r.2)) <$> noting caps engine.toEngine s.1 x s.2)
    (fun _ s => loops s.1.pk s.2.2) Sign.Call.isOra (fun (d : Drift) s => (shift d s.1, s.2)) (early Sign.outer) (fun k x hx => by
      rcases x with z | _ | _ <;> try cases hx
      simp only [noting, serve_ora, Functor.map_map, named, List.nil_append, ite_self]
      exact congrArg (_ <$> ·) (reading_none Sign.outer z)) (early_rest _) B
  refine h.trans ?_
  refine congrArg (fun p => (lazy bothLaw p (fun _ => none) true).toReal) (bind_congr fun k => ?_)
  refine congrArg (phases _ · false _) (funext fun d => funext fun q => ?_)
  exact (congrArg (· >>= _) (serve_carry (noting caps engine.toEngine) ..)).trans (bm ..)
theorem looped_le (B) (v : Gains) (b : v.Bounds ora B) : looped.chance B ≤ max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) := by
  refine le_trans ?_ (((tools.collides _ _ _ _ looped ora Sum.isLeft B).2 v 1 (Sign.own caps)
    (profile_late (Key.profile caps engine.toEngine)) b).2 rare _ (by positivity) few ?_)
  · refine le_of_eq_of_le ((Rule.logged_same looped ora Sum.isLeft B tools.plays tools.fixes).symm.trans
      (Rule.chance_logged looped ora Sum.isLeft B tools.fixes fun b _ => b)) (le_of_le_of_eq ?_
      (Rule.chance_logged looped ora Sum.isLeft B tools.fixes fun _ l => ∃ a ∈ l, a.2 ∈ rare a.1).symm)
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le _ ?_ _)
    refine leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_true _) fun r _ => ?_
    obtain ⟨o, ⟨_ | b, s⟩, l⟩ := r
    · exact fun u => by simp at u
    have e : raise (looped.last o (some b, s)) = (if b then · else false) <$> loops s.1.pk s.2.2 :=
      (raise_map ..).trans (congrArg _ (raise_lower _))
    refine (congrArg (fun t => Leaves _ (Prog.serve (logger Sum.isLeft) t l)) e).mpr ?_
    refine (congrArg (Leaves _) (Common.serve_map ..)).mpr (leaves_bind (leaves_loops _ _ _) fun a h u => ?_)
    simp only [decide_eq_true_eq] at u ⊢
    cases b
    exacts [(Bool.false_ne_true u).elim, h u]
  · refine own_late (L := Key.looped caps engine.toEngine) (move := fun d s => pure (true, shift d s.1, s.2))
      (fun s => Key.left caps engine.toEngine s.2) (fun _ k _ => ?_)
      (fun x s n hx h => spends_lower (Law.spends_map.2 (noting_spends caps engine.toEngine s.1 x s.2 n hx h))) (fun _ _ _ h => h)
      (fun o s => calls_lower (calls_le (n := 1) (m := s.2.2.length) (calls_one _)
        (fun _ => Law.calls_map.2 (Law.calls_mono (calls_reads _) (List.length_map ..).le)) ?_)) B
    · show (caps.tries - 0) * 19 + 0 + 1 ≤ Sign.own caps
      unfold Sign.own; omega
    · simp only [Key.left]; omega
end
open Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind')
open Graupel.Key (bothLaw keys Hinted accepting spare)
open Graupel.Release (serving fixed_serving fixed_noted Freed)
open Graupel.Release.End (forges_le looping_le)
open Graupel.Tamper.Release.End (Tilts listing_le pairing listed unseen_nonneg upto_leaves)

/-! ## The rate of acceptance at the moved r -/
theorem tilts {E : Engine} (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) {k : Sign.Plain} (fine : Fine k) (d : Drift) :
    Tilts E (shift d k) := fun l c hc => by
  refine ⟨(cap l).1, ?_⟩
  have w (i) : |(autocorrelation c i : ℝ)| ≤ 12 := by
    by_cases h : i = 0
    · simp [autocorrelation, h]
    · exact_mod_cast hc.2.2.1 i h
  have pos : 0 < Rejection.slope := by norm_num [Rejection.slope]
  have a : |∑ i, (autocorrelation c i : ℝ) * k.r i| ≤ 128 * (12 * 64) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 64) fun i _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (w i) (fine.2 i) (abs_nonneg _) (by norm_num)
  have a' : |∑ i, (autocorrelation c i : ℝ) * d.1.1 i| ≤ 128 * (12 * 1) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 1) fun i _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (w i) (d.1.2 i) (abs_nonneg _) (by norm_num)
  have b : |∑ i, (autocorrelation c i : ℝ) * d.2.1 i| ≤ 136 * 11900 := by
    have near : ∑ i, (d.2.1 i : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.2.2
    have few : ∑ i, (autocorrelation c i : ℝ) ^ 2 ≤ 128 * 12 ^ 2 :=
      (Finset.sum_le_card_nsmul _ _ (12 ^ 2) fun i _ => sq_le_sq' (abs_le.1 (w i)).1 (abs_le.1 (w i)).2).trans_eq (by simp)
    refine abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_) (by norm_num)
    exact (mul_le_mul few near (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans (by norm_num)
  have sum : |∑ i, (autocorrelation c i : ℝ) * (shift d k).r i| ≤ 128 * (12 * 64) + (128 * (12 * 1) + 136 * 11900) := by
    simp only [shift, mul_add, Finset.sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add a ((abs_add_le ..).trans (add_le_add a' b)))
  have small : |-Rejection.slope * ∑ i, (autocorrelation c i : ℝ) * (shift d k).r i| ≤ 1 / 2 ^ 15 := by
    rw [abs_mul, abs_neg, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left sum pos.le).trans (by norm_num [Rejection.slope])
  have e := (abs_le.1 ((Real.abs_exp_sub_one_le (small.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left small zero_le_two))).2
  exact (mul_le_mul (cap l).2 (sub_le_iff_le_add.1 e) (Real.exp_pos _).le (by norm_num)).trans (by norm_num [most])

/-! ## The game with two tables, and the simulated game -/
def paired (new : Bool) := game (LastMessage.End.paired caps engine.toEngine new) Sign.Call.isOra
  fun (d : Drift) s => (true, shift d s.1, s.2)
/-- The two phases under the key k, on the oracles of the games. -/
def staged (rest : Sign.Plain → Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output → Prog Sign.Inner Inner.Ans Bool)
    (B : Caller) (k : Sign.Plain) := phases (early call) (fun d q => rest (shift d k) q) false (B k.given)
theorem paired_eq (new B) : (paired new).chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged (pairing new) B) (fun _ => none) true).toReal := by
  refine Tamper.Phase.chance_phases Inner.dist (sample (keys caps)) Sign.Plain.given (fun k => (k, Tries.start, fun _ => none, fun _ => none))
    (Sign.hosting caps (twin caps engine.toEngine new) (·.pk)) (fun o s => spared engine.toEngine s.1 o s.2) _
    (fun (d : Drift) s => (shift d s.1, s.2)) (early call) (fun k x hx => ?_) (early_rest _) B
  rcases x with z | _ | _ <;> try cases hx
  exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
theorem plain_eq (B) : plain.chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged listed B) (fun _ => none) true).toReal := by
  refine (Tamper.Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Freed.start))
    (Graupel.Release.noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) _
    (fun (d : Drift) s => ((shift d s.1.1, s.1.2), s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  rw [Core.lazy_sample, keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  rw [PMF.bind_bind]
  rfl
theorem fixed_staged (G : (z : Sign.Inner) → z.Ans) (rest B k) : fixed G (staged rest B k) true =
    upto (heard G) (fun d q => fixed G (rest (shift d k) q) true) (B k.given) := fixed_phases G (fixed_early fun _ => rfl) ..
theorem plain_le (B) : plain.chance B ≤ unseen * (paired true).chance B + looped.chance B + 1 / 2 ^ 198 := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [plain_eq, paired_eq, looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le (lazy_le bothLaw _ _ _ _ _ fun g => ?_) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) unseen_nonneg (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few caps rfl))
  rw [← avg_mul, ← avg_add, ← avg_add]
  refine (bind_true ..).trans_le (avg_le_avg fun k _ => ?_)
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_staged ..).trans_le ((upto_split (P := fun _ => True) (Ψ := fun d q => .ofReal unseen *
    fixed (inside g) (pairing true (shift d k) q) true) (fun d q _ => ?_) (leaves_true _)).trans (add_le_add
      (((upto_le _ fun _ _ => le_self_add).trans_eq (add_zero _)).trans_eq (congrArg _ (fixed_staged ..).symm))
      (fixed_phases g (fixed_early fun z => (yields_outer g z).fixed) ..).ge)))
  refine (fixed_noted caps (Sign.simulated caps engine.toEngine call) (·.pk) _
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) (shift d k) _
    ((.start, fun _ => none), .start)).trans_le ((avg_le_avg fun r _ => forges_le caps _ g _ r.1 r.2).trans ((avg_add ..).trans_le
      (add_le_add ((listing_le caps _ (tilts (fun l => (Gamma.capped engine.toEngine _ _ _ _ Head.certified l).imp_left le_of_lt)
        fine d) g fine.1 q).trans_eq (congrArg _ ?_))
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
  · refine congrArg (· >>= _) ((Tamper.Phase.serve_early (LastMessage.toForger caps engine.toEngine) _ _ _ (fun (d : Drift) s => (shift d s.1, s.2))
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
abbrev shifts {σ : Type} (d : Drift) (s : Sign.Plain × σ) : Sign.Plain × σ := (shift d s.1, s.2)
def boxed := late (toBox C E) Sign.Call.isOra any false fun (d : Drift) s => pure (true, shifts d s)
def pairedAt (new : Bool) : Game Sign.Given (Named InReply Drift) Sign.Output := lateOn Inner.dist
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
end End
theorem ending : Ending := fun B v _ b few => by
  have n := End.near caps engine.toEngine B v b
  rw [← End.paired_at, ← End.paired_at] at n
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (End.paired_le B few) _) le_rfl n)
  have c := End.plain_le B
  have d := End.looped_le B v b
  have e := mul_le_mul_of_nonneg_left a Tamper.Release.End.unseen_nonneg
  linarith
end Graupel.IdealKeygen
