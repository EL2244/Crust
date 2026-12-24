import Graupel.Adaptive.Quantum.Proof.After.MirrorBelow
/-! # After influenced keys: from the real game to single attempts, with oracle calls that keep the state -/
noncomputable section
namespace Graupel.Adaptive.After.Steady.Lift
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After.Mirror (still beside_still keysOver checked idle rel_change picked_pair law_lower renamed moved mem_log real_moved
  runAt firstAt run_worth left_le play_worth early_still)
open Graupel.Falls.Mirror (Data Real World data)
open Graupel.Falls.Wide (Setting Memory Dealt Ground names)
open Graupel.Proof.Up (Fix beside)
open Common (Game)
open Graupel.Tamper (above)
open scoped ENNReal
variable {E : Evaluator} {α : Type} (S : Source) (F : Primitives E) (T N : ℕ) (rel : Bool) (D : Data)
attribute [local irreducible] deal Short

/-! ## Before the change -/
def waiting (b : Bool) (κ : Dealt) (C : Finset Party) : (floor D S F T N rel).σ := (.inl (b, κ, fresh C, .start), ())
/-- The answers of the real steps before the change. -/
def earlyHost (κ : Dealt) (x : Wide.Call E) (s : Falls.Mirror.Floor E) : PMF (x.Reply × Falls.Mirror.Floor E) :=
  let P : Setting E := ⟨F, T, N, .above κ.1.table⟩
  fixed D.low (before P (Wide.plain P κ (keyedTools fun _ => none)) (keyedExtra fun _ => none) x s)
theorem floor_early (b κ x s) : (floor D S F T N rel).host (.inl (.inl x)) (.inl (b, κ, s), ()) =
    (earlyHost F T N D κ x s).map fun r => (r.1, .inl (b, κ, r.2), ()) := by
  refine (congrArg (PMF.map _) ((congrArg (lawWith · _ _) (beside_still D)).trans (lawWith_flat ..))).trans ?_
  refine (PMF.map_comp ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ (fixed_map ..)))).trans ?_)
  exact (PMF.map_comp ..).trans (PMF.map_comp ..)
theorem early_ora (κ C z) : earlyHost F T N D κ (.ora z) (fresh C, .start) = .pure (D.query z, fresh C, .start) := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨k, x⟩
  case inr => simp only [earlyHost, before, Wide.Steady.Reads.oracle]; rw [if_neg nofun]; rfl
  all_goals rfl
variable (e : (z : Empty) → Common.Nothing z)
theorem law_ora (b κ C z) : lawWith (beside e (floor D S F T N rel).host) ((wide (.ora z)).via widen) (waiting S F T N rel D b κ C) =
    .pure (D.query z, waiting S F T N rel D b κ C) :=
  (lawWith_call ..).trans ((floor_early ..).trans ((congrArg _ (early_ora ..)).trans (PMF.pure_map ..)))
theorem law_mark (b κ) {C : Finset Party} {i} (h : i ∉ C ∧ #C + 1 < T) : lawWith (beside e (floor D S F T N rel).host)
    ((wide (.mark i)).via widen) (waiting S F T N rel D b κ C) = .pure (some (κ.2 i), waiting S F T N rel D b κ (insert i C)) := by
  have : earlyHost F T N D κ (.mark i) (fresh C, .start) = .pure (some (κ.2 i), fresh (insert i C), .start) := by
    unfold earlyHost; dsimp only [before]
    rw [before_mark, if_pos h]; rfl
  exact (lawWith_call ..).trans ((floor_early ..).trans ((congrArg _ this).trans (PMF.pure_map ..)))
theorem law_choice (κ C c) : lawWith (beside e (floor D S F T N rel).host) (call (Sum.inl (Sum.inr c))) (waiting S F T N rel D false κ C) =
    (S.draw c (above κ.1)).bind fun y => .pure (some y.1, waiting S F T N rel D true (put κ.1 y, κ.2) C) :=
  (lawWith_call ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..)))
attribute [local irreducible] Tamper.Change.passes in
theorem law_change (κ C d) : lawWith (beside e (floor D S F T N rel).host) (call (Sum.inl (Sum.inl (Sum.inr d))))
    (waiting S F T N rel D true κ C) = .pure ((), after D (picked d C) S F T N rel (handle F T N d (d.table (.above κ.1.table)))
      (d.low κ.1, κ.2 + d.shares) (d.passes κ.1)
      (fresh C (picked d C), { Falls.Gate.Record.start with read := fun e => (picked d C e.1).isSome }, 0)) :=
  (lawWith_call ..).trans (PMF.pure_map ..)
/-- The states of both sides before the change, where b says whether the choice was made. -/
def Pre (b : Bool) (s : Keys × Config (scheme F T N)) (w : Log (scheme F T N)) (u : Unit × (floor D S F T N rel).σ) : Prop :=
  ∃ κ C t h l, u.2 = waiting S F T N rel D b κ C ∧ s = (above κ.1, ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩) ∧ w.events = l ∧
    fill 0 t = fill 0 w.pub ∧ fill 0 w.pub = fill 0 (.above κ.1.table) ∧ (b → w.pub = .above κ.1.table) ∧ #C < T ∧
    (∀ e ∈ l, ∃ i, e = .corrupt i) ∧ ∀ j, j ∈ C ↔ .corrupt j ∈ l
theorem stages (p b s w u) (r : Pre S F T N rel D b s w ((), u)) :
    val (bottom.under (checked S F T N rel) D.query).host (bottom.under (checked S F T N rel) D.query).fin p (.inl (b, s), ()) ≤
      val ((floor D S F T N rel).under (front S F T N) e).host ((floor D S F T N rel).under (front S F T N) e).fin p (.inl (b, w), u) := by
  refine staged_val bottom D.query (floor D S F T N rel) e (Pre S F T N rel D) (fun _ => rfl) ?_ ?_ ?_ p b s w () u r
  · rintro b x _ ⟨pub, l⟩ ⟨⟨⟩, _⟩ ⟨κ, C, t, h, _, rfl, rfl, rfl, r⟩ G G' le
    refine ((congrArg (avg · G) (law_lower ..)).trans ((avg_map ..).trans ((congrArg (avg · _) (fixed_map ..)).trans (avg_map ..)))).trans_le ?_
    have same {y} := le ((y, _), ()) ((y, _), _) ⟨rfl, κ, C, t, h, l, rfl, rfl, rfl, r⟩
    rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · refine le_of_le_of_eq ?_ (congrArg (avg · G') ((congrArg (lawWith _ · _) (Common.via_map ..)).trans ((lawWith_map ..).trans
        ((congrArg _ (law_ora ..)).trans (PMF.pure_map ..))))).symm
      exact (avg_pure ..).trans_le (same.trans_eq (avg_pure ..).symm)
    · exact (avg_pure ..).trans_le (same.trans_eq (avg_pure ..).symm)
    · simp only [After.early, After.waiting, Model.answer]
      by_cases c : (model F T N).corruptible ⟨pub, l⟩ i ∧ ¬ Log.Corrupt (S := scheme F T N) ⟨pub, l⟩ i
      swap
      · erw [if_neg c, if_neg c]; exact (avg_pure ..).trans_le (same.trans_eq (avg_pure ..).symm)
      erw [if_pos c, if_pos c]
      obtain ⟨r1, r2, r3, few, falls, marked⟩ := r
      have room : i ∉ C ∧ #C + 1 < T := ⟨mt (marked i).1 c.2, by
        rw [show C = univ.filter (Log.Corrupt (S := scheme F T N) ⟨pub, l⟩) from Finset.ext fun j => by simp [marked, Log.Corrupt]]
        exact c.1⟩
      refine le_of_le_of_eq ?_ (congrArg (avg · G') ((congrArg (lawWith _ · _) (Common.via_map ..)).trans ((lawWith_map ..).trans
        ((congrArg _ (law_mark S F T N rel D e b κ room)).trans (PMF.pure_map ..))))).symm
      refine (avg_pure ..).trans_le ((le _ _ ⟨?_, κ, insert i C, t, h, .corrupt i :: l, rfl, rfl, rfl, r1, r2, r3, ?_,
        List.forall_mem_cons.2 ⟨⟨i, rfl⟩, falls⟩, fun j => by simp [marked]⟩).trans_eq (avg_pure ..).symm)
      · exact congrArg (fun t => some ((⟨⟨i, T, N, t, 0, κ.2 i, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), [])) r1
      · rw [card_insert_of_notMem room.1]; exact room.2
    · exact x.elim
  · rintro c _ ⟨pub, l⟩ ⟨⟨⟩, _⟩ ⟨κ, C, t, h, _, rfl, rfl, rfl, r1, r2, -, r⟩ G G' le
    refine le_of_le_of_eq ?_ (congrArg (avg · G') ((lawWith_map ..).trans (congrArg _ (law_choice S F T N rel D e κ C c)))).symm
    rw [avg_map, avg_bind]
    refine (avg_bind ..).trans_le (avg_le_avg fun y _ => (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm))
    have e : fill y.1 pub = .above (put κ.1 y).table := (congrArg (fill y.1) r2 : fill y.1 (fill 0 pub) = _)
    exact le _ _ ⟨rfl, (put κ.1 y, κ.2), C, t, h, l, rfl, rfl, rfl, r1, congrArg (fill 0) e, fun _ => e, r⟩
  · rintro d _ ⟨pub, l⟩ ⟨⟨⟩, _⟩ ⟨κ, C, t, h, _, rfl, rfl, rfl, -, -, r3, few, falls, marked⟩ G G' le
    obtain rfl : pub = _ := r3 rfl
    let K := picked d C; let k := handle F T N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
    let γ : Falls.Gate.Record := { Falls.Gate.Record.start with read := fun e => (K e.1).isSome }
    let v (y : Falls.Gate.Edge) : Key := if (K y.1).isSome then (keysOver D K).value y else 0
    refine le_of_le_of_eq ?_ (congrArg (avg · G') ((lawWith_map ..).trans ((congrArg _ (law_change S F T N rel D e κ C d)).trans
      (PMF.pure_map ..)))).symm
    refine (avg_pure ..).trans_le (le_of_le_of_eq (le _ _ fun pass => ⟨rfl, fun p => ?_⟩) (avg_pure ..).symm)
    have pass : d.passes κ.1 = true := pass
    rw [pass]
    refine le_trans ?_ (front_le D K S rel κ' e p _ (fresh C K, γ, v) (fresh C K, γ, 0) (fun _ => rfl)
      ⟨rfl, rfl, fun _ _ => id, fun _ => id, fun y => by split_ifs with c; exacts [if_pos c, if_neg c]⟩)
    let W : World E := ⟨named F k, T, N, rel, keysOver D K, κ'⟩
    have rel' := rel_change (G := W) (d := d) (l.map (renamed F _ T N)) few
      (List.forall_mem_map.2 fun x m => let ⟨i, u⟩ := falls x m; ⟨i, u ▸ rfl⟩)
      (fun j => (marked j).trans (mem_log ⟨t, l⟩ (e := .corrupt j)).symm) fun p k u => by simp only [W, keysOver, K, Option.mem_def.1 u]; rfl
    refine le_trans ?_ (Falls.Mirror.Steady.simulated (G := W) (v := v) rel' (fun _ c => if_pos c) (moved F _ T N p))
    have state : (changed F T N d (above κ.1) ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩).state =
        idle T N (Falls.Mirror.table κ') k κ'.2 (keysOver D K).K := funext fun i =>
      congrArg (fun v => ((⟨⟨i, T, N, _, k, _, v⟩, fun _ => .idle, fun _ => none⟩ : State E), [])) (funext fun j => picked_pair d marked D.K i j)
    refine le_trans ?_ ((real_moved (h := k) D.query rel (above κ'.1) p ⟨changed F T N d (above κ.1) ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩,
      [], [], []⟩ nofun).trans_eq (congrArg (fun v => val _ _ _ (⟨⟨_, v, ()⟩, [], [], []⟩ : Real _ T N)) state))
    refine val_le_rel (fun a b => a = ((above κ'.1, b), ())) ?_ ?_ p _ _ rfl
    · rintro f _ s rfl
      exact ((congrArg (avg · _) (law_lower ..)).trans ((avg_map ..).trans (avg_true _))).le
    · rintro x _ s H H' rfl u
      refine ((avg_map ..).trans ((congrArg (avg · _) (law_lower ..)).trans ((avg_map ..).trans ((congrArg (avg · _) (fixed_map ..)).trans
        (avg_map ..))))).trans_le (avg_le_avg fun r _ => u _ _ _ rfl)

/-! ## The two games -/
variable (A : Adversary S F T N)
theorem floor_first : (floor D S F T N rel).first = (fixed (fun z => D.ground (.top z)) (Two.Up.start engine)).bind fun k =>
    (unif (Fin (T - 1) → RQ)).map fun a => (blank k.table.toPublic, waiting S F T N rel D false (k, shares T (ringElement k.x') a) ∅) := by
  refine (PMF.pure_bind ..).trans ((congrArg (PMF.map _) ((congrArg (lawWith · _ _) (beside_still D)).trans (lawWith_flat ..))).trans ?_)
  refine (PMF.map_comp ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_bind ..).trans
    (congrArg (PMF.bind · _) (Falls.Mirror.fixed_route (g' := fun z => D.ground (.top z)) (fun _ => rfl) _)))))))).trans ?_)
  refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun k => ?_))))
  exact (PMF.map_bind (unif _) _ _).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
theorem front_first (κ : Dealt) (fit : Falls.Mirror.Fits D κ.1) : lawWith (beside e (floor D S F T N rel).host)
    ((front S F T N).first (blank κ.1.table.toPublic)) (waiting S F T N rel D false κ ∅) = .pure (((fill 0 (.above κ.1.table), fun _ => none),
      .inl (false, ⟨fill 0 (.above κ.1.table), []⟩)), waiting S F T N rel D false κ ∅) := by
  refine (lawWith_map ..).trans ((congrArg _ ?_).trans (PMF.pure_map _ (((fill 0 (.above κ.1.table), fun _ => none),
    (⟨fill 0 (.above κ.1.table), []⟩ : Log (scheme F T N))), waiting S F T N rel D false κ ∅)))
  have o (z v) (h : v = D.query z) := (law_ora S F T N rel D e false κ ∅ z).trans (congrArg (fun v => PMF.pure (v, _)) h.symm)
  simp only [Falls.front, Common.via_map, Common.via_bind, Common.via_pure, lawWith_map, lawWith_seq, lawWith_pure]
  erw [o (.inl (.expandA _)) _ fit.1, PMF.pure_bind, o (.inl (.halvesSk _)) _ fit.2.1, PMF.pure_bind, o (.inl (.halvesOk _)) _ fit.2.2,
    PMF.pure_bind, PMF.pure_map]
  rfl
theorem right_eq (G : (z : Falls.Mirror.Joint) → z.Ans) (B) : fixed G ((real S F T N rel).play B) true = (floor (data G) S F T N rel).worth B := by
  have e : Game.fix ((keyed S F T N rel).comp (Keyed.early names PrfInput.dist)) G = floor (data G) S F T N rel := by
    refine (Up.fix_comp (keyed S F T N rel) (Keyed.early names PrfInput.dist) G).trans ?_
    exact congrArg (Fix.under · (keyed S F T N rel) (data G).ground) (early_still G)
  unfold real
  exact e ▸ play_worth ((keyed S F T N rel).comp (Keyed.early names PrfInput.dist)) G B
theorem at_table (h1 : 1 ≤ T) : fixed D.query (runAt S F T N rel A D.K) true ≤ (floor D S F T N rel).worth ((front S F T N).run A) := by
  rw [run_worth, Fix.worth, floor_first, ← Falls.Mirror.keyGen_below, PMF.bind_map, avg_bind, firstAt, fixed_bind, avg_bind]
  refine avg_le_avg fun κ m => ?_
  have fit := Falls.Mirror.start_fits D (Falls.Mirror.below κ) (Falls.Mirror.keyGen_below D ▸ (PMF.mem_support_map_iff ..).2 ⟨κ, m, rfl⟩)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => (avg_pure ..).trans_le ?_) (avg_map ..).symm)
  let e (z : Empty) : Common.Nothing z := z.elim
  let κ' : Dealt := (Falls.Mirror.below κ, shares T (ringElement κ.ok) a)
  refine le_of_le_of_eq ?_ ((Mirror.front_run S F T N e A _ _ (waiting S F T N rel D false κ' ∅)).trans
    ((congrArg (avg · _) (front_first S F T N rel D e κ' fit)).trans (avg_pure ..))).symm
  exact (val_bottom ..).trans_le (stages S F T N rel D e _ _ _ _ _ ⟨κ', ∅, _, _, [], rfl, rfl, rfl, rfl, rfl, nofun, h1, nofun, by simp⟩)
end Graupel.Adaptive.After.Steady.Lift

namespace Graupel.Adaptive.After.Steady
open Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (data)
theorem mirrors : Mirrors := fun S E F T N rel A h1 _ _ => by
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (Falls.Mirror.lazy_le_at _ _ (.draw (unif (Party × Party → Key)) (Mirror.runAt S F T N rel A)) _ fun g _ =>
    Mirror.left_le S F T N rel A g).trans ?_
  refine le_of_le_of_eq ?_ (congrArg (· true) (Falls.Mirror.lazy_named ((real S F T N rel).play ((front S F T N).run A))))
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => ?_) (bind_true ..).symm)
  refine le_of_eq_of_le (congrArg (· true) (Falls.Mirror.lazy_left K _).symm) (Falls.Mirror.lazy_le_at _ _ _ _ fun G hG => ?_)
  obtain rfl : (data G).K = K := funext fun h => hG (.inr (.name h)) _ rfl
  rw [Falls.Mirror.fixed_left, Lift.right_eq]
  exact Lift.at_table S F T N rel (data G) A h1
end Graupel.Adaptive.After.Steady
