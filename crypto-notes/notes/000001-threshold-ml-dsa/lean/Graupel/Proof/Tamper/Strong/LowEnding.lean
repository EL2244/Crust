import Graupel.Filter.Main
import Graupel.Proof.Tamper.Strong.LowEndingSplit
import Graupel.Proof.Tamper.Strong.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel after a steered key generation: a valid signature at a point that is not spent gives a key-only forgery -/
noncomputable section
namespace Graupel.Tamper.Strong
namespace Ends
open Classical Function Graupel.Proof.Hops.Tool
open Common (Game Gains World)
open Graupel.Tamper.Phase (phases early heard early_rest reading_none fixed_phases fixed_early le_phases upto_split chance_phases
  serve_early)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {D : Type} (shift : D → Fin 128 → ℝ)
abbrev Caller (D : Type) := Sign.Given → Prog (Sign.Call Sign.Inner (Fin 8) ⊕ D) (Named InReply D) Sign.Output
/-- The simulator's data with the vector r moved by the change. -/
def moved (d : D) (k : Sign.Plain) : Sign.Plain := { k with r := fun i => k.r i + shift d i }

/-! ## The search for a cycle of the hash -/
section
open Common.Stock Graupel.Key
open Common.Hop (Seen reads logger raise)
/-- The two phases under the key k, where rest gives the second. -/
def split {β : Type} (rest : Sign.Plain → Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output → Key.Mixed β) (lost : β)
    (B : Caller D) (k : Sign.Plain) : Key.Mixed β := phases (early Sign.outer) (fun d q => rest (moved shift d k) q) lost (B k.given)
def cycled (B : Caller D) : Key.Mixed Bool := sample (keys caps) >>= split shift (fun k q =>
  q.serve (noting caps engine.toEngine k) (begin engine.toEngine) >>= fun r => loops k.pk r.2.2) false B
def looped := game (Key.looped caps engine.toEngine) Sign.Call.isOra fun (d : D) s => (true, moved shift d s.1, s.2)
theorem looped_eq (B) : (looped shift).chance B = (lazy bothLaw (cycled shift B) (fun _ => none) true).toReal := by
  have h := chance_phases (R := InReply) (α := Sign.Output) bothLaw (sample (keys caps)) Sign.Plain.given
    (fun k => (k, begin engine.toEngine))
    (fun x (s : Sign.Plain × Noted engine.toEngine) => (fun r => (r.1, s.1, r.2)) <$> noting caps engine.toEngine s.1 x s.2)
    (fun _ s => loops s.1.pk s.2.2) Sign.Call.isOra (fun (d : D) s => (moved shift d s.1, s.2)) (early Sign.outer) (fun k x hx => by
      rcases x with z | _ | _ <;> try cases hx
      simp only [noting, serve_ora, Functor.map_map, named, List.nil_append, ite_self]
      exact congrArg (_ <$> ·) (reading_none Sign.outer z)) (early_rest _) B
  refine h.trans ?_
  refine congrArg (fun p => (lazy bothLaw p (fun _ => none) true).toReal) (bind_congr fun k => ?_)
  refine congrArg (phases _ · false _) (funext fun d => funext fun q => ?_)
  exact (congrArg (· >>= _) (serve_carry (noting caps engine.toEngine) ..)).trans (bm ..)
theorem looped_le (B) (v : Gains) (b : v.Bounds ora B) :
    (looped shift).chance B ≤ max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) := by
  refine le_trans ?_ (((tools.collides _ _ _ _ (looped shift) ora Sum.isLeft B).2 v 1 (Sign.own caps)
    (profile_late (Key.profile caps engine.toEngine)) b).2 rare _ (by positivity) few ?_)
  · refine le_of_eq_of_le ((Rule.logged_same (looped shift) ora Sum.isLeft B tools.plays tools.fixes).symm.trans
      (Rule.chance_logged (looped shift) ora Sum.isLeft B tools.fixes fun b _ => b)) (le_of_le_of_eq ?_
      (Rule.chance_logged (looped shift) ora Sum.isLeft B tools.fixes fun _ l => ∃ a ∈ l, a.2 ∈ rare a.1).symm)
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le _ ?_ _)
    refine leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_true _) fun r _ => ?_
    obtain ⟨o, ⟨_ | b, s⟩, l⟩ := r
    · exact fun u => by simp at u
    have e : raise ((looped shift).last o (some b, s)) = (if b then · else false) <$> loops s.1.pk s.2.2 :=
      (raise_map ..).trans (congrArg _ (raise_lower _))
    refine (congrArg (fun t => Leaves _ (Prog.serve (logger Sum.isLeft) t l)) e).mpr ?_
    refine (congrArg (Leaves _) (Common.serve_map ..)).mpr (leaves_bind (leaves_loops _ _ _) fun a h u => ?_)
    simp only [decide_eq_true_eq] at u ⊢
    cases b
    exacts [(Bool.false_ne_true u).elim, h u]
  · refine own_late (L := Key.looped caps engine.toEngine) (move := fun d s => pure (true, moved shift d s.1, s.2))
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
open Graupel.Key (bothLaw keys accepting spare)
open Graupel.Release.Marks (Points noting noting_eq fixed_noted)
open Graupel.Release.Marks.End (trial yields_trial beaten_le fixed_paired spot_le spends_shift)
open Graupel.Tamper.Release.End (Tilts unseen_nonneg upto_leaves)

/-! ## The rate of acceptance at the moved r -/
/-- The shift tilts the rate of acceptance by little. -/
abbrev Slight : Prop := ∀ d c, GoodChallenge c → |∑ k, (autocorrelation c k : ℝ) * shift d k| ≤ 128 * (12 * 1) + 136 * 11900
variable {shift} in
theorem tilts (slight : Slight shift) {E : Engine} (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) {k : Sign.Plain} (fine : Fine k) (d : D) :
    Tilts E (moved shift d k) := fun l c hc => by
  refine ⟨(cap l).1, ?_⟩
  have w (i) : |(autocorrelation c i : ℝ)| ≤ 12 := by
    by_cases h : i = 0
    · simp [autocorrelation, h]
    · exact_mod_cast hc.2.2.1 i h
  have pos : 0 < Rejection.slope := by norm_num [Rejection.slope]
  have a : |∑ i, (autocorrelation c i : ℝ) * k.r i| ≤ 128 * (12 * 64) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 64) fun i _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (w i) (fine.2 i) (abs_nonneg _) (by norm_num)
  have sum : |∑ i, (autocorrelation c i : ℝ) * (moved shift d k).r i| ≤ 128 * (12 * 64) + (128 * (12 * 1) + 136 * 11900) := by
    simp only [moved, mul_add, Finset.sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add a (slight d c hc))
  have small : |-Rejection.slope * ∑ i, (autocorrelation c i : ℝ) * (moved shift d k).r i| ≤ 1 / 2 ^ 15 := by
    rw [abs_mul, abs_neg, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left sum pos.le).trans (by norm_num [Rejection.slope])
  have e := (abs_le.1 ((Real.abs_exp_sub_one_le (small.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left small zero_le_two))).2
  exact (mul_le_mul (cap l).2 (sub_le_iff_le_add.1 e) (Real.exp_pos _).le (by norm_num)).trans (by norm_num [most])

/-! ## The game with two tables, and the simulated game -/
/-- The state with the moved data. -/
abbrev moves {σ : Type} (d : D) (s : (Sign.Plain × σ) × Points) : (Sign.Plain × σ) × Points := ((moved shift d s.1.1, s.1.2), s.2)
def paired (new : Bool) := game (Graupel.Release.Marks.End.paired caps engine.toEngine new) Sign.Call.isOra
  fun (d : D) s => (true, moves shift d s)
/-- The two phases under the key k, on the oracles of the games. -/
def staged (rest : Sign.Plain → Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output → Prog Sign.Inner Inner.Ans Bool)
    (B : Caller D) (k : Sign.Plain) := phases (early call) (fun d q => rest (moved shift d k) q) false (B k.given)
def pairing (new : Bool) (k : Sign.Plain) (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :=
  q.serve (noting caps (Once.twin caps engine.toEngine new) (·.pk)) ((k, .start, fun _ => none, fun _ => none), .start) >>=
    fun r => trial (Sign.read call (vis r.2.1.2.2)) r.2.1.1 r.2.1.2.1.mus r.2.1.2.2.1 r.2.2 r.1
def simulated (k : Sign.Plain) (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :=
  q.serve (noting caps (Sign.simulated caps engine.toEngine call) (·.pk)) ((k, .start, fun _ => none), .start) >>=
    fun r => Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk) r.1 r.2
theorem paired_eq (new B) : (paired shift new).chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged shift (pairing new) B) (fun _ => none) true).toReal := by
  refine chance_phases Inner.dist (sample (keys caps)) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none, fun _ => none), Points.start))
    (noting caps (Once.twin caps engine.toEngine new) (·.pk))
    (fun o s => trial (Sign.read call (vis s.1.2.2)) s.1.1 s.1.2.1.mus s.1.2.2.1 s.2 o) _
    (moves shift) (early call) (fun k x hx => ?_) (early_rest _) B
  rcases x with z | _ | _ <;> try cases hx
  exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
theorem plain_eq (B) : (plain shift).chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged shift simulated B) (fun _ => none) true).toReal := by
  refine (chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Points.start)) (noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk)) _
    (moves shift) (early call) (fun k x hx => ?_) (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  rw [Core.lazy_sample, keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  rw [PMF.bind_bind]
  rfl
theorem fixed_staged (G : (z : Sign.Inner) → z.Ans) (rest B k) : fixed G (staged shift rest B k) true =
    upto (heard G) (fun d q => fixed G (rest (moved shift d k) q) true) (B k.given) := fixed_phases G (fixed_early fun _ => rfl) ..
variable {shift} in
theorem plain_le (slight : Slight shift) (B) : (plain shift).chance B ≤
    unseen * (paired shift true).chance B + (looped shift).chance B + (1 / 2 ^ 198 + 1 / 2 ^ 300) := by
  rw [plain_eq, paired_eq, looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le ((Once.lazy_luck Filter.rate _ _ _ _ (.ofReal (1 / 2 ^ 198)) fun g luck => ?_).trans_eq (congrArg _
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) unseen_nonneg
    (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few caps rfl))
  rw [← avg_mul, ← avg_add, ← avg_add]
  refine (bind_true ..).trans_le (avg_le_avg fun k _ => ?_)
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_staged ..).trans_le ((upto_split (P := fun _ => True) (Ψ := fun d q => .ofReal unseen *
    fixed (inside g) (pairing true (moved shift d k) q) true) (fun d q _ => ?_) (leaves_true _)).trans (add_le_add
      (((upto_le _ fun _ _ => le_self_add).trans_eq (add_zero _)).trans_eq (congrArg _ (fixed_staged ..).symm))
      (fixed_phases g (fixed_early fun z => (yields_outer g z).fixed) ..).ge)))
  refine (fixed_noted caps (Sign.simulated caps engine.toEngine call) (·.pk) _
    (Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk)) (moved shift d k) _
    ((.start, fun _ => none), .start)).trans_le ((avg_le_avg fun r _ => beaten_le caps _ g _ r.1 r.2).trans ((avg_add ..).trans_le
      (add_le_add ((listing_le caps _ (tilts slight
        (fun l => (Gamma.capped engine.toEngine _ _ _ _ Head.certified l).imp_left le_of_lt) fine d) fine.1 g luck q).trans_eq
          (congrArg _ ?_)) (Graupel.Release.Marks.End.looping_le caps _ g _ q))))
  exact (fixed_paired caps _ _ _ true _).symm

/-! ## From the game that reads the true hash to the forger -/
/-- The forger's run after the change, up to its output. -/
def choosing (k : Sign.Plain) (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) : Key.Mixed (Bytes × Sig) :=
  q.serve (noting caps (OneMore.single caps engine.toEngine Sign.outer) (·.pk)) ((k, .start, fun _ => none), .start) >>=
    fun r => (·.getD spare) <$> r.2.2.choose (Sign.read Sign.outer r.2.1.2.2) r.2.1.1.pk r.1
def forged (B : Caller D) : Key.Mixed Bool := sample (keys caps) >>= fun k =>
  split shift choosing spare B k >>= fun f => accepting k.pk (some f)
theorem nma_forged (B) :
    World.rom.nma65 true ((toForger shift).run B) = (lazy bothLaw (forged shift B) (fun _ => none) true).toReal := by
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
  · refine congrArg (· >>= _) (serve_early (Graupel.Release.Marks.toForger caps engine.toEngine) _ _ _ (moves shift)
      (ora := early Sign.outer) (fun x hx => ?_) (early_rest _) _)
    rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none Sign.outer z)))
  · cases z <;> rfl
theorem paired_le (B) : (paired shift false).chance B ≤ World.rom.nma65 true ((toForger shift).run B) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [paired_eq, nma_forged, ← lazy_outer]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [fixed_outer]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm)
  refine (fixed_staged ..).trans_le ((upto_leaves (P := fun _ => True) (fun d q _ => ?_) (leaves_true _)).trans
    (le_phases g (fixed_early fun z => (yields_outer g z).fixed) ..))
  refine ((fixed_paired caps _ _ _ false _).trans_le (spot_le caps _ g (moved shift d k) q)).trans_eq
    (congrArg (fixed g · true) (Eq.symm ?_))
  exact (Graupel.Release.Marks.End.hosted caps engine.toEngine (moved shift d k) _ _ _).trans
    (congrArg _ (funext fun _ => bind_map_left ..))

/-! ## Reading the true hash in place of fresh values costs one redraw -/
section
open Graupel.Proof.Sign.SetAt (asking isAsk merged back place place_injective back_law fixed_under fixed_route down_of)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
variable (C : Caps) (E : Engine)
def boxed := late (Graupel.Release.Marks.End.toBox C E) Sign.Call.isOra any false fun (d : D) s => pure (true, moves shift d s)
def pairedAt (new : Bool) : Game Sign.Given (Named InReply D) Sign.Output := lateOn Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none, fun _ => none), Points.start)) <$> sample (keys C))
  (noting C (Once.twin C E new) (·.pk)) (fun o s => trial (Sign.read call (vis s.1.2.2)) s.1.1 s.1.2.1.mus s.1.2.2.1 s.2 o)
  Sign.Call.isOra any (moves shift)
theorem box_eq (new : Bool) (B) :
    (Redraw.game Out new C.tries eCell).chance ((boxed shift C E).run B) = (pairedAt shift C E new).chance B := by
  rw [Core.Anew.game_eq, boxed, box_late (Graupel.Release.Marks.End.toBox C E) (moves shift), pairedAt, ← lateOn_via (ν := Inner.dist)
    (ν' := laws Inner.dist fun _ : Bytes => unif Out) (fun z => back z <$> call (place z))
    fun p => tools.tables.1 _ _ _ _ SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) :
      fixed g (Law.nest (Graupel.Release.Marks.End.toBox C E).host (Hop.under Inner.Ans (SetAt.box C new)) x s) =
      (SetAt.down C g new s.2 ((Once.boxing C E s.1.1.1).serve C s.1.1.1.pk x s.1.1.2)).map fun r =>
        (r.1.1, ((s.1.1.1, r.1.2), s.1.2.next s.1.1.1.pk.A s.1.1.2.1 r.1.2.1 x r.1.1), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans ((congrArg (SetAt.down C g new s.2)
      (noting_eq C (Once.boxing C E) (·.pk) x s.1)).trans (with_map ..)))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) : fixed g ((noting C (Once.twin C E new) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((Once.twin C E new s.1.1).serve C s.1.1.pk x s.1.2)).map fun r =>
        (r.1, (s.1.1, r.2), s.2.next s.1.1.pk.A s.1.2.1 r.2.1 x r.1) := by rw [fixed_route, noting_eq, fixed_map]
  have last (g : SetAt.Table) (o) (s : (Graupel.Release.Marks.End.toBox C E).σ × ℕ × Cover) :
      fixed g (((Graupel.Release.Marks.End.toBox C E).last o s.1).serve (Hop.under Inner.Ans (SetAt.box C new)) s.2 >>=
        fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (s.1.2.choose (Sign.read asking s.1.1.2.2) s.1.1.1.pk o >>=
          tested (Sign.read asking s.1.1.2.2) s.1.1.1.pk s.1.1.2.1.mus (s.1.1.2.2 · = none))).map
          fun r => r.1 && decide (SetAt.Good s.1.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine late_live (Z := SetAt.Both) (V := SetAt.Both.Ans)
    (fun s => (((LastMessage.End.proj E s.1).1, s.2), (LastMessage.End.proj E s.1).2)) (fun s => SetAt.Good s.1.1.1.pk.A)
    (fun g => ?_) (fun g x t good => ?_) (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_)
    (fun g o s bad => ?_) (fun _ _ => rfl) fun _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · refine (host g x _).trans ((congrArg _ (Once.serve_eq C E g new good x t.1.2.1 t.1.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (down_of C g new (yields_trial (yields_read' C g new _ t.1.2.2) _ _ _ _ _))).trans ?_)
    rw [fixed_route, trial, ((yields_trial (yields_vis _ _) _ _ _ _ _).map _).fixed, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem owned (B) : (boxed shift C E).Own ora SetAt.asks B (OneMore.own C + 2) := by
  refine own_late (L := Graupel.Release.Marks.End.toBox C E) (move := fun d s => pure (true, moves shift d s))
    (fun s => Once.left C E s.1.2.1 + 2) (fun _ => Law.spends_map.2 fun k _ => ?_) (fun x s n hx h => Law.spends_map.2 ?_)
    (fun _ _ _ l => l) (fun o s => Law.calls_map.2 (calls_le (Graupel.Release.Marks.calls_choose (d := 1) s.2 _ (calls_read _) o)
      (fun _ => calls_tested ..) (by unfold Once.left; omega))) B
  · show (C.tries - 0) * 66 + 6 + 2 ≤ OneMore.own C + 2 - 0
    unfold OneMore.own; omega
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact Law.spends_map.2 (spends_shift 2 (Once.serve_spends C E x s.1.2 n hx (by omega)))
theorem near (B) (v : Gains) (bounds : v.Bounds ora B) :
    Common.Near ((pairedAt shift C E true).chance B) ((pairedAt shift C E false).chance B)
      (v.freshX 1 (OneMore.own C + 2) C.tries eCell) (v.freshE 1 (OneMore.own C + 2) C.tries eCell) := by
  have pass := Pass.bounds_layer (L := boxed shift C E)
    (none, ((keys C).support_nonempty.some, .start, fun _ => none), .start)
    (profile_late (Graupel.Release.Marks.pointed_profile (Once.profile C E))) (owned shift C E B) bounds
  have := tools.redraws Bytes Pair Out ((boxed shift C E).run B) (v.under (max · 1) (OneMore.own C + 2)) C.tries eCell true
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [box_eq shift C E true, box_eq shift C E (!true)] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
theorem paired_at (new B) : (paired shift new).chance B = (pairedAt shift caps engine.toEngine new).chance B := Tamper.late_on
end
end Ends
set_option exponentiation.threshold 400 in
theorem ending : Ending := fun _ _ shift turn B v b => by
  have n := Ends.near shift caps engine.toEngine B v b
  rw [← Ends.paired_at, ← Ends.paired_at] at n
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (Ends.paired_le shift B) _) le_rfl n)
  have c := Ends.plain_le turn.tilt B
  have d := Ends.looped_le shift B v b
  have e := mul_le_mul_of_nonneg_left a Tamper.Release.End.unseen_nonneg
  linarith
end Graupel.Tamper.Strong
