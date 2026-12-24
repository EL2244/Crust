import Graupel.Proof.LastMessage.NumSolvers
import Graupel.Proof.OneMore.Join
import Graupel.Statement.OneMore.Costs
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Solver
/-! # Graupel: the counts of the reductions for one-more unforgeability -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (onBelow)
open Common.Law (Calls)
open Graupel.Proof.Sign.Boxed (calls_read)
open Graupel.OneMore (single tallying Over sift drop Tally)
open Graupel.Proof.Solver (oracles messages)
attribute [local irreducible] Signer.least offsetPoint firstGood
theorem single_counts {Q : Type} {R : Q → Type} {mark : Q → Bool} {d : ℕ} {C : Caps} {E : Engine}
    {up : (z : Inner) → Prog Q R z.Ans} (h : ∀ z, Calls mark (up z) d) (k) : Counts (single C E up k) mark d (64 * d) (66 * d) :=
  have s := sparing_counts (C := C) (E := E) h k
  have up' {β : Type} {p : Prog Q R β} (c : Calls mark p (34 * d)) : Calls mark p (66 * d) := Law.calls_mono c (by omega)
  ⟨s.hash, fun _ _ _ => up' (s.more _ _ _), fun x b => up' (s.split x b), fun x mu b set => calls_le (m := 32 * d) (s.opens x mu b set)
    (fun _ => calls_le (m := 16 * d) (calls_each fun _ => h _) (fun _ => Law.calls_map.2
      (calls_each fun _ => Law.calls_map.2 (calls_read set h _))) (by omega)) (by omega),
    fun _ _ => up' (s.closes _ _), by omega, by omega⟩
theorem forger_shaped (C : Caps) (E : Two.Sign.Engine) :
    Shaped (OneMore.toForger C E) Call.isOra (fun _ => true) (·.2.2) (max · 1) (fun _ => True) 66 := by
  have out (z : Inner) : Calls (Sum.elim (fun _ => true) fun _ => true) (outer z) 1 := by
    rcases z with (_ | _) | _ <;> exact calls_one _
  obtain ⟨⟨ans, r⟩, -⟩ := LastMessage.forger_shaped C E
  refine ⟨⟨ans, fun s x hx => ?_, r.weigh⟩, fun _ _ _ => trivial, fun x s hx _ => Counts.hosting (code := single C E outer)
    (key := (·.pk)) (Inv := fun _ => True) (single_counts out) x hx s (leaves_true _), fun _ _ _ => trivial⟩
  rcases x with z | _ | _ <;> try cases hx
  exact r.host s (.ora z) rfl
variable {Z β ρ : Type} {V : Z → Type} (C : Caps) {hash : Bytes → Over V β ρ Out} {c : Call Z β ⊕ Empty → Bool} {d e : ℕ}
theorem calls_digest (h : ∀ y, Calls c (hash y) d) (pk m) : Calls c (digest hash pk m) (2 * d) :=
  calls_le (h _) (fun _ => calls_add (h _) fun _ => calls_pure (n := 0) _) (by omega)
theorem calls_tallying (h : ∀ y, Calls c (hash y) d) (x s) (one : (c (.inl x)).toNat ≤ e) : Calls c (tallying C hash x s) (e + 34 * d) := by
  refine calls_add (calls_call _ one) fun r => Law.calls_map.2 ?_
  unfold Tally.after
  split
  · refine calls_ite ?_ (calls_pure _)
    next y v => cases y.m; exacts [calls_pure _, calls_le (m := 32 * d) (calls_digest h ..) (fun _ => calls_le (m := 16 * d)
      (calls_each fun _ => h _) (fun _ => calls_le (m := 0) (calls_each fun _ => Law.calls_map.2 (h _)) (fun _ => calls_pure _)
        le_rfl) (by omega)) (by omega)]
  all_goals exact calls_pure _
theorem calls_recompute' (h : ∀ y, Calls c (hash y) d) (pk m s) : Calls c (recompute hash pk m s) (3 * d) :=
  calls_le (m := d) (calls_digest h ..) (fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _) (by omega)
theorem sift_counts (E : Engine) : (sift C E).Profile Call.isOra Call.isOra id ∧
    (sift C E).Steps Call.isOra (oracles Call.isOra) (fun _ => True) 34 ∧
    (sift C E).Steps Call.isOra (messages Call.isOra) (fun _ => True) 1 := by
  refine ⟨fun x s hx => ?_, Up.steps_of (fun _ => Law.calls_map.2 (Law.calls_mono (calls_one _) (by decide))) (fun x s hx =>
    calls_tallying C (d := 1) (e := 0) (fun _ => calls_one _) x s (by show x.isOra.toNat ≤ 0; simp [hx])) fun o s => ?_,
    Up.steps_of (fun _ => Law.calls_map.2 (calls_one _)) (fun x s hx =>
    calls_tallying C (d := 0) (e := 1) (fun _ => calls_call _ le_rfl) x s (Bool.toNat_le _)) fun o s => ?_⟩
  · rcases x with z | _ | _ <;> try cases hx
    exact ⟨_, rfl, fun _ => weigh_below rfl le_rfl⟩
  · cases o; exacts [calls_pure _, Law.calls_map.2 (Law.calls_mono (calls_digest (d := 1) (fun _ => calls_one _) ..) (by decide))]
  · cases o; exacts [calls_pure _, Law.calls_map.2 (Law.calls_mono (calls_digest (d := 0) (fun _ => calls_call _ le_rfl) ..) (by decide))]
theorem drop_counts : (drop C).Profile Call.isOra Call.isOra id ∧
    (drop C).Steps Call.isOra (oracles Call.isOra) (fun _ => True) 34 ∧
    (drop C).Steps Call.isOra (messages Call.isOra) (fun _ => True) 1 := by
  refine ⟨fun x s hx => ?_, Up.steps_of (fun _ => calls_pure _) (fun x s hx =>
    calls_tallying C (d := 1) (e := 0) (fun _ => calls_one _) x s (by show x.isOra.toNat ≤ 0; simp [hx])) fun o s => ?_,
    Up.steps_of (fun _ => calls_pure _) (fun x s hx =>
    calls_tallying C (d := 0) (e := 1) (fun _ => calls_call _ le_rfl) x s (Bool.toNat_le _)) fun o s => ?_⟩
  · rcases x with z | _ | _ <;> try cases hx
    exact ⟨_, rfl, fun _ => weigh_below rfl le_rfl⟩
  · cases o; exacts [calls_pure _, Law.calls_map.2 (Law.calls_mono (calls_recompute' (d := 1) (fun _ => calls_one _) ..) (by decide))]
  · cases o; exacts [calls_pure _, Law.calls_map.2 (Law.calls_mono (calls_recompute' (d := 0) (fun _ => calls_call _ le_rfl) ..) (by decide))]
end Graupel.Proof.Sign.Once
namespace Graupel.OneMore.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays byMark sided costs_call costs_map costs_via)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages lifts Lifts)
open Graupel.Solver (shaped_profile Counted)
open Graupel.Proof.Sign.Once (sift_counts drop_counts)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ) (A : ManyAdversary F T N)
theorem run_handed : (handed F T N C n).run A = OneMore.handed F T N C (packed F T N n A) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ ((composes ..).trans (composes ..)))))))))
theorem run_central : (central F T N C n).run A = OneMore.central F T N C (packed F T N n A) :=
  (composes ..).trans (congrArg _ (run_handed F T N C n A))
theorem run_tableless : (tableless F T N C n).run A = OneMore.tableless F T N C (packed F T N n A) :=
  (composes ..).trans (congrArg _ (run_central F T N C n A))
theorem run_fresh : (freshBlocks F T N C n).run A = OneMore.freshBlocks F T N C (packed F T N n A) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_tableless F T N C n A))))
theorem run_opening : (opening F T N C n).run A = LastMessage.toOpening.run (OneMore.central F T N C (packed F T N n A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C n A))
theorem run_circular : (circular F T N C n).run A = LastMessage.toCircular.run (OneMore.central F T N C (packed F T N n A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C n A))
theorem run_generator : (generator F T N C n).run A =
    (Sign.Blind.toBlocks caps engine).run (OneMore.tableless F T N C (packed F T N n A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C n A))
theorem run_lock (m) : (lock F T N C n m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (OneMore.freshBlocks F T N C (packed F T N n A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C n A))))
theorem run_forger : (forger F T N C n).run A = (toForger caps engine).run (OneMore.freshBlocks F T N C (packed F T N n A)) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C n A))
theorem run_keyed : (keyed F T N C n).run A = (toPrf F T N C).run (packed F T N n A) := composes ..
theorem run_collision : (collision F T N C n).run A = (toCollision F T N C).run (packed F T N n A) := composes ..
theorem named : Named := fun _ F T N C n A => by
  simp only [run_keyed, run_collision, run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem costs_marked {Q : Type} {R : Q → Type} {w : Q → ℕ} {hash : Bytes → Prog Q R Out} {d : ℕ}
    (h : ∀ y, Whole.Costs w (hash y) d) (pk a) : Whole.Costs w (marked n hash pk a) (d * (7 * 1 * n)) := by
  have e := Up.via_marked n hash (call (R := fun _ : Bytes => Out)) pk a
  simp only [Sign.Table.via_call] at e
  exact e ▸ costs_via (w := fun _ => d) h (Whole.costs_of_calls (c := fun _ => true)
    (calls_marked (j := 1) (fun _ => calls_one _) n pk a) fun _ => (mul_one d).ge)
theorem pays_packing {d k e : ℕ} : Pays (packing F T N n) (fun x => if x.isOracle then d else k) e
    (fun x => if x.isOracle then d else k) 0 (d * (7 * 1 * n)) :=
  ⟨fun _ => costs_pure, fun _ _ => costs_map (costs_call _ le_rfl), fun _ _ => costs_map (costs_marked n (fun _ => costs_call _ le_rfl) ..)⟩
theorem profile_packing : (packing F T N n).Profile Move.isOracle Move.isOracle id := fun _ _ h => ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
theorem pays_handed : Pays (handed F T N C n) (byMark Sign.Call.isOra 1 1) 1
    (fun x => if x.isOracle then max 2 1 else 16 * 2 + 112 * 50752 + 312 * 1)
    (134 + (265 + (396 + (50752 + (0 + (3 * 2 + 50752) + 0))))) (max 2 1 * (7 * 1 * n) + (0 + 2 * 2) + 50752 + 396 + 265 + 134) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have w := (pays_packing F T N n).comp (pays_counted (F := F) (T := T) (N := N) (C := C) (d := 2) (g := 50752) (e := 1))
  rw [show rateBelow (E := E) (T := T) (N := N) (C := C) 2 50752 = byMark Wide.Call.isOra 2 50752 from rfl] at w
  exact (((w.comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem profile_handed : (handed F T N C n).Profile Move.isOracle Sign.Call.isOra fun k => max (max k 2) 1 := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_packing F T N n)
    profile_counted) a.1) b.1) e.1) f.1
theorem profile_forger : (forger F T N C n).Profile Move.isOracle (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp
    (profile_handed F T N C n) (sift_counts caps _).1) (shaped_profile core.1)) (shaped_profile mid.1)) (drop_counts caps).1)
    (shaped_profile (Sign.Once.forger_shaped caps engine))) fun k => by simp only [id]; omega
theorem planted_costs {d : ℕ} (a z) : Whole.Costs (sided (fun _ : Bytes => 0) d) (planted a z) d := by
  cases z
  case expandA => exact Whole.costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
  all_goals exact costs_call _ le_rfl
theorem pays_toMsis {d : ℕ} : Pays (toMsis F T N C n) (fun _ => 0) d (fun x => if x.isOracle then d else 8960 * d + 14504 * 0)
    (d * 3) (d * (7 * 1 * n)) := by
  refine ⟨fun a => costs_map (costs_via (w := fun _ => d) (planted_costs a) (Whole.costs_of_calls (c := fun _ => true)
    (fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one d).ge)), fun x s => costs_map (costs_hosting F T N (planted_costs s.1) ?_ x s.2),
    fun _ s => costs_map (costs_marked n (fun _ => planted_costs s.1 _) ..)⟩
  rintro p (z | x | ⟨j, x⟩) u
  exacts [costs_map (costs_via (w := fun _ => d) (planted_costs s.1) (costs_call _ le_rfl)), trivial, trivial]
theorem profile_toMsis : (toMsis F T N C n).Profile Move.isOracle (fun _ => false) fun _ => 1 := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  refine ⟨planted s.1 z, by simp only [toMsis, hosting, Functor.map_map]; rfl, fun _ => ?_⟩
  cases z
  case expandA => simp only [planted]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem pays_toPrf {d e : ℕ} : Pays (toPrf F T N C) (fun _ => e) d (fun x => if x.isOracle then d else 8960 * d + 14504 * e) (d * 3) 0 :=
  ⟨(Graupel.pays_toPrf F T N .answered C).first, (Graupel.pays_toPrf F T N .answered C).host, fun _ _ => costs_pure⟩
theorem profile_toPrf : (toPrf F T N C).Profile Move.isOracle (fun _ => false) fun _ => 1 := Graupel.profile_toPrf F T N .answered C
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem asks_msis (x) : Asks ((toMsis F T N C n).run A x) 0 := by
  have silent {β : Type} (a) (p : Prog Oracle Oracle.Ans β) : Law.Calls (onBelow fun _ : Bytes => true) (p.via (planted a)) 0 := by
    induction p with
    | ret _ => trivial
    | draw q k ih => exact fun b _ => ih b
    | ask z k ih =>
      refine calls_add (n := 0) (m := 0) ?_ ih
      cases z
      case expandA => exact calls_ite (calls_pure _) (calls_call _ le_rfl)
      all_goals exact calls_call _ le_rfl
  rw [← Nat.zero_mul (M + 2)]
  refine Pass.sends_layer (profile_toMsis F T N C n) ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 (fun _ => True) 0
    (Up.steps_of (fun a => Law.calls_map.2 (silent ..)) (fun y s _ => Law.calls_map.2 ?_) fun a s =>
      Law.calls_map.2 (Law.calls_mono (calls_marked (j := 0) (fun _ => by exact calls_call _ le_rfl) n _ a) (by omega)))) x
  refine (costs_hosting F T N (w := Sum.elim (fun _ => 1) fun _ => 0) (d := 0) (e := 0) (fun z => ?_) ?_ y s.2 |>.mono
    (by split_ifs <;> rfl)).calls (by rintro (_ | _) <;> rfl)
  · cases z
    case expandA => exact Whole.costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    all_goals exact costs_call _ le_rfl
  · rintro p (z | x | ⟨j, x⟩) u
    rotate_left
    · trivial
    · trivial
    refine costs_map (costs_via (w := fun _ => 0) (fun z => ?_) (costs_call _ le_rfl))
    cases z
    case expandA => exact Whole.costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    all_goals exact costs_call _ le_rfl
theorem asks_prf : Asks ((toPrf F T N C).run (packed F T N n A) ()) (2 ^ 14 * (M + 2)) :=
  Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C (d := 0) (e := 1)).own (k := 2 ^ 14) (packs E F T N n A M sends).1
    (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)) ()
theorem counted_handed : Solver.Counted (handed F T N C n) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2) + 14 * n) :=
  ⟨⟨_, profile_handed F T N C n, rfl⟩, (pays_handed F T N C n).own sends (k := 6000000) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by rw [show max 2 1 = 2 from rfl]; omega)⟩
theorem told_handed : (handed F T N C n).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have first : (packing F T N n).Own Move.isOracle (messages Move.isOracle) A M :=
    (pays_packing F T N n (d := 0) (k := 1) (e := 0)).own sends (k := 1) (fun x hx => by simp [hx])
      (by rintro (y | y); exacts [by cases h : y.isOracle <;> simp [h], le_rfl]) (by omega)
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    (own_messages profile_counted (counts_counted (F := F) (T := T) (N := N) (C := C)).sends first))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_central : Solver.Counted (central F T N C n) Move.isOracle Sign.Call.isOra A 2
      (6000000 * (M + 2) + 14 * n + 34 * (14336 * (M + 2) + 262 + 2)) ∧
    (central F T N C n).Own Move.isOracle (messages Sign.Call.isOra) A (1 * (14336 * (M + 2) + 262 + 2)) :=
  have s := sift_counts caps engine.toEngine
  ⟨(counted_handed F T N C n sends).comp (told_handed F T N C n sends) s.1 rfl s.2.1, own_messages s.1 s.2.2 (told_handed F T N C n sends)⟩
theorem counted_fresh : Solver.Counted (freshBlocks F T N C n) Move.isOracle Sign.Call.isOra A 2
      (6000000 * (M + 2) + 14 * n + 34 * (14336 * (M + 2) + 262 + 2) + 34 * (14336 * (M + 2) + 262 + 2 + 2 + 2 + 2)) ∧
    (freshBlocks F T N C n).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 262 + 2 + 2 + 2 + 2) := by
  obtain ⟨core, mid, -⟩ := Sign.profiles caps engine
  obtain ⟨one, told⟩ := counted_central F T N C n sends
  have s := drop_counts caps
  have told2 := own_messages (shaped_profile core.1) core.2 told
  have told3 := own_messages (shaped_profile mid.1) mid.2 told2
  have three := ((one.comp told (shaped_profile core.1) rfl core.1.2).comp told2 (shaped_profile mid.1) rfl mid.1.2).comp told3
    s.1 rfl s.2.1
  have told4 := own_messages s.1 s.2.2 told3
  simp only [zero_mul, add_zero, one_mul] at three told4
  exact ⟨three, told4⟩
theorem counted_forger : Solver.Counted (forger F T N C n) Move.isOracle (fun _ => true) A 2
    (6000000 * (M + 2) + 14 * n + 34 * (14336 * (M + 2) + 262 + 2) + 34 * (14336 * (M + 2) + 262 + 2 + 2 + 2 + 2) +
      66 * (14336 * (M + 2) + 262 + 2 + 2 + 2 + 2 + 2)) :=
  (counted_fresh F T N C n sends).1.comp (counted_fresh F T N C n sends).2 (shaped_profile (Sign.Once.forger_shaped caps engine)) rfl
    (Sign.Once.forger_shaped caps engine).2
omit sends
attribute [local irreducible] Law.Calls
theorem _root_.Graupel.OneMore.costs : Costs := fun _ F T N C A qH M n b => by
  refine ⟨asks_msis F T N C n fun x => (b x).2, asks_prf F T N C n fun x => (b x).2, LastMessage.opening_asks _, LastMessage.circular_asks _,
    asks_blocks F T N C _, asks_lock F T N C _, fun x => ?_⟩
  rw [← run_forger]
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C n) (by decide) (Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F T N C n fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E F T N C B q d h M n caps' sends => by
  obtain ⟨pCore, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pGen := Sign.Blind.labelled_shaped caps engine (R := fun _ : Unit => Streams × PlainBlock) _ fun _ => calls_one ()
  have pLock := lock_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  obtain ⟨one, told⟩ := counted_central F T N C n sends
  have two : Solver.Counted (tableless F T N C n) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F T N C n).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F T N C n sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Solver.Counted (opening F T N C n) _ _ _ _ _ := one.comp told (shaped_profile LastMessage.opening_shaped.1) rfl LastMessage.opening_shaped.1.2
  have b : Solver.Counted (circular F T N C n) _ _ _ _ _ := one.comp told (shaped_profile LastMessage.circular_shaped.1) rfl LastMessage.circular_shaped.1.2
  have g : Solver.Counted (generator F T N C n) _ _ _ _ _ := two.comp told2 (shaped_profile pGen.1) rfl pGen.1.2
  have e (m) : Solver.Counted (lock F T N C n m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have s : Solver.Counted (toMsis F T N C n) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2) + 7 * n) :=
    ⟨⟨_, profile_toMsis F T N C n, rfl⟩, (pays_toMsis F T N C n (d := 1)).own (k := 2 ^ 14) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have u : Solver.Counted (keyed F T N C n) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2) + 7 * n) :=
    ⟨⟨_, Pass.profile_comp (profile_packing F T N n) (profile_toPrf F T N C), rfl⟩, ((pays_packing F T N n).comp
      (pays_toPrf F T N C (d := 1) (e := 0))).own (k := 2 ^ 14) sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  have v : Solver.Counted (collision F T N C n) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2) + 7 * n) :=
    ⟨⟨_, Pass.profile_comp (profile_packing F T N n) (profile_toCollision F T N C), rfl⟩, ((pays_packing F T N n).comp
      (pays_toCollision F T N C (d := 1))).own (k := 2 ^ 15) sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  refine ⟨s.row caps' (by omega) (asks_msis F T N C n sends), u.row caps' (by omega) ?_,
    v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    (counted_forger F T N C n sends).row caps' (by omega) fun _ => calls_none _, fun a k m => ?_⟩
  · rw [run_keyed F T N C n B.shadow]; exact fun _ => asks_prf F T N C n sends
  · rw [run_opening F T N C n B.shadow]; exact fun _ => LastMessage.opening_asks _
  · rw [run_circular F T N C n B.shadow]; exact fun _ => LastMessage.circular_asks _
  · rw [run_generator F T N C n B.shadow]; exact fun _ => asks_blocks F T N C _
  · rw [run_lock F T N C n B.shadow]; exact fun _ => asks_lock F T N C _ m
  · simpa only [one_mul] using Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 k m a (profile_forger F T N C n) caps' (by decide)
end Graupel.OneMore.Solver
