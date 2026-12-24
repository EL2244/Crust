import Graupel.Adaptive.Quantum.Proof.StrongAfter.MirrorBelow
/-! # The strong form after influenced keys: from the real game to single attempts -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Mirroring
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After.Mirror (still keysOver idle rel_change picked_pair law_lower moved mem_log firstAt first_eq play_worth early_still)
open Graupel.Adaptive.After.Steady.Lift (floor)
open Graupel.Adaptive.Strong (noted)
open Graupel.Falls.Mirror (Data Real World data)
open Graupel.Falls.Wide (Dealt names)
open Graupel.Proof.Up (Fix beside)
open Common (Game)
open Graupel.Tamper (above)
open scoped ENNReal
variable {E : Evaluator} {α : Type} (S : Source) (F : Primitives E) (T N : ℕ) (D : Data) (e : (z : Empty) → Common.Nothing z)
attribute [local irreducible] deal Short

/-- The checked game, lost if the packed signature has too many hints. -/
def strict : Game (Given E) (Reply S F T N) (Forgery types) :=
  staged (σ := Keys × Real F T N) Query.law (fun x s => Hop.lower ((fun r => (r.1, s.1, r.2)) <$> Mirror.host F T N s.1 x s.2))
    (fun f s => Hop.lower (strictLast F T N f s.2)) false (fun _ => Hop.lower (opening F T N))
    (fun x s => Hop.lower ((fun r => (r.1, s.1, r.2)) <$> After.early F T N x s.2))
    (fun c s => (fun y => (y.1, withParts s.1 y, s.2)) <$> sample (S.draw c s.1))
    fun d s => pure (decide (Short (d.moved s.1)), d.moved s.1, ⟨changed F T N d s.1 s.2, [], [], []⟩)

/-! ## Before the change -/
def pending (b : Bool) (t : Table) (κ : Dealt) (C : Finset Party) : (upper D S F T N e).σ := (.inl (b, t), Steady.Lift.waiting S F T N true D b κ C)
theorem law_early {x y b t u u'} (h : lawWith (beside e (floor D S F T N true).host) ((wide x).via widen) u = .pure (y, u')) :
    lawWith (beside e (upper D S F T N e).host) ((wide x).via widen) (.inl (b, t), u) = .pure (y, .inl (b, t), u') :=
  (lawWith_call ..).trans ((congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg _ ((congrArg (lawWith _ · _) (Common.via_map ..)).trans
    ((lawWith_map ..).trans ((congrArg _ h).trans (PMF.pure_map ..))))))).trans ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)))
theorem law_ora (b t κ C z) : lawWith (beside e (upper D S F T N e).host) ((wide (.ora z)).via widen) (pending S F T N D e b t κ C) =
    .pure (D.query z, pending S F T N D e b t κ C) := law_early S F T N D e (Steady.Lift.law_ora S F T N true D e b κ C z)
theorem law_mark (b t κ) {C : Finset Party} {i} (h : i ∉ C ∧ #C + 1 < T) : lawWith (beside e (upper D S F T N e).host)
    ((wide (.mark i)).via widen) (pending S F T N D e b t κ C) = .pure (some (κ.2 i), pending S F T N D e b t κ (insert i C)) :=
  law_early S F T N D e (Steady.Lift.law_mark S F T N true D e b κ h)
theorem law_choice (t κ C c) : lawWith (beside e (upper D S F T N e).host) (call (Sum.inl (Sum.inr c))) (pending S F T N D e false t κ C) =
    (S.draw c (above κ.1)).bind fun y => .pure (some y.1, pending S F T N D e true (fill y.1 t) (put κ.1 y, κ.2) C) := by
  refine (lawWith_call ..).trans ((congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg _ ((lawWith_map ..).trans
    (congrArg _ (Steady.Lift.law_choice S F T N true D e κ C c)))))).trans ?_)
  refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))))
attribute [local irreducible] Tamper.Change.passes in
theorem law_change (κ C d) : lawWith (beside e (upper D S F T N e).host) (call (Sum.inl (Sum.inl (Sum.inr d))))
    (pending S F T N D e true (.above κ.1.table) κ C) = .pure ((), settled D (picked d C) S F T N (handle F T N d (d.table (.above κ.1.table)))
      (d.low κ.1, κ.2 + d.shares) e (d.passes κ.1) ((d.table (.above κ.1.table), fun _ _ _ => none, []),
        fresh C (picked d C), { Falls.Gate.Record.start with read := fun e => (picked d C e.1).isSome }, 0)) :=
  (lawWith_call ..).trans ((congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg _ ((lawWith_map ..).trans
    ((congrArg _ (Steady.Lift.law_change S F T N true D e κ C d)).trans (PMF.pure_map ..)))))).trans
      ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)))
/-- The states of both sides before the change, where b says whether the choice was made. -/
def Pre (b : Bool) (s : Keys × Config (scheme F T N)) (w : Log (scheme F T N)) (u : Unit × (upper D S F T N e).σ) : Prop :=
  ∃ κ C t h l, u.2 = pending S F T N D e b w.pub κ C ∧ s = (above κ.1, ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩) ∧ w.events = l ∧
    fill 0 t = fill 0 w.pub ∧ fill 0 w.pub = fill 0 (.above κ.1.table) ∧ (b → w.pub = .above κ.1.table) ∧ #C < T ∧
    (∀ e ∈ l, ∃ i, e = .corrupt i) ∧ ∀ j, j ∈ C ↔ .corrupt j ∈ l
attribute [local irreducible] strictLast in
theorem stages (p b s w u) (r : Pre S F T N D e b s w ((), u)) :
    val (bottom.under (strict S F T N) D.query).host (bottom.under (strict S F T N) D.query).fin p (.inl (b, s), ()) ≤
      val ((upper D S F T N e).under (front S F T N) e).host ((upper D S F T N e).under (front S F T N) e).fin p (.inl (b, w), u) := by
  refine staged_val bottom D.query (upper D S F T N e) e (Pre S F T N D e) (fun _ => rfl) ?_ ?_ ?_ p b s w () u r
  · rintro b x _ ⟨pub, l⟩ ⟨⟨⟩, _⟩ ⟨κ, C, t, h, _, rfl, rfl, rfl, r⟩ G G' le
    refine ((congrArg (avg · G) (law_lower ..)).trans ((avg_map ..).trans ((congrArg (avg · _) (fixed_map ..)).trans (avg_map ..)))).trans_le ?_
    have same {y} := le ((y, _), ()) ((y, ⟨pub, l⟩), pending S F T N D e b pub κ C) ⟨rfl, κ, C, t, h, l, rfl, rfl, rfl, r⟩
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
        ((congrArg _ (law_mark S F T N D e b pub κ room)).trans (PMF.pure_map ..))))).symm
      refine (avg_pure ..).trans_le ((le _ _ ⟨?_, κ, insert i C, t, h, .corrupt i :: l, rfl, rfl, rfl, r1, r2, r3, ?_,
        List.forall_mem_cons.2 ⟨⟨i, rfl⟩, falls⟩, fun j => by simp [marked]⟩).trans_eq (avg_pure ..).symm)
      · exact congrArg (fun t => some ((⟨⟨i, T, N, t, 0, κ.2 i, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), [])) r1
      · rw [card_insert_of_notMem room.1]; exact room.2
    · exact x.elim
  · rintro c _ ⟨pub, l⟩ ⟨⟨⟩, _⟩ ⟨κ, C, t, h, _, rfl, rfl, rfl, r1, r2, -, r⟩ G G' le
    refine le_of_le_of_eq ?_ (congrArg (avg · G') ((lawWith_map ..).trans (congrArg _ (law_choice S F T N D e pub κ C c)))).symm
    rw [avg_map, avg_bind]
    refine (avg_bind ..).trans_le (avg_le_avg fun y _ => (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm))
    have e : fill y.1 pub = .above (put κ.1 y).table := (congrArg (fill y.1) r2 : fill y.1 (fill 0 pub) = _)
    exact le _ _ ⟨rfl, (put κ.1 y, κ.2), C, t, h, l, rfl, rfl, rfl, r1, congrArg (fill 0) e, fun _ => e, r⟩
  · rintro d _ ⟨pub, l⟩ ⟨⟨⟩, _⟩ ⟨κ, C, t, h, _, rfl, rfl, rfl, -, -, r3, few, falls, marked⟩ G G' le
    obtain rfl : pub = _ := r3 rfl
    let K := picked d C; let k := handle F T N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
    let γ : Falls.Gate.Record := { Falls.Gate.Record.start with read := fun e => (K e.1).isSome }
    let v (y : Falls.Gate.Edge) : Key := if (K y.1).isSome then (keysOver D K).value y else 0
    refine le_of_le_of_eq ?_ (congrArg (avg · G') ((lawWith_map ..).trans ((congrArg _ (law_change S F T N D e κ C d)).trans
      (PMF.pure_map ..)))).symm
    refine (avg_pure ..).trans_le (le_of_le_of_eq (le _ _ fun pass => ⟨rfl, fun p => ?_⟩) (avg_pure ..).symm)
    have pass : d.passes κ.1 = true := pass
    rw [pass]
    let W : World E := world D K F T N k κ'
    have rel' := rel_change (G := W) (d := d) (l.map (Mirror.renamed F _ T N)) few
      (List.forall_mem_map.2 fun x m => let ⟨i, u⟩ := falls x m; ⟨i, u ▸ rfl⟩)
      (fun j => (marked j).trans (mem_log ⟨t, l⟩ (e := .corrupt j)).symm) fun p k u => by simp only [W, keysOver, K, Option.mem_def.1 u]; rfl
    refine le_trans ?_ (front_le D K S κ' e p _ (fresh C K, γ, v) ((d.table (.above κ.1.table), fun _ _ _ => none, []), fresh C K, γ, 0)
      (fun _ => rfl) ⟨rfl, rfl, fun _ _ => id, fun _ => id, fun y => by split_ifs with c; exacts [if_pos c, if_neg c]⟩
      ⟨rfl, rel'.low.good, nofun, nofun⟩)
    have quiet {i r x o n} (m : .step i r x o n ∈ l.map (Mirror.renamed F (named F k) T N)) : False := by
      obtain ⟨y, a, b⟩ := List.mem_map.1 m
      obtain ⟨_, rfl⟩ := falls y a
      cases b
    refine le_trans ?_ (simulated (G := W) (v := v) rel' (fun _ c => if_pos c) ⟨fun _ _ u => (u rfl).elim, fun _ _ _ _ _ _ m => (quiet m).elim,
      fun _ _ _ _ m => (quiet m).elim, nofun, nofun, fun _ _ _ _ _ _ _ m => (quiet m).elim⟩ (moved F _ T N p))
    have state : (changed F T N d (above κ.1) ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩).state =
        idle T N (Falls.Mirror.table κ') k κ'.2 (keysOver D K).K := funext fun i =>
      congrArg (fun v => ((⟨⟨i, T, N, _, k, _, v⟩, fun _ => .idle, fun _ => none⟩ : State E), [])) (funext fun j => picked_pair d marked D.K i j)
    refine le_trans ?_ ((real_moved (h := k) D.query (above κ'.1) p ⟨changed F T N d (above κ.1) ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩,
      [], [], []⟩ nofun).trans_eq (congrArg (fun v => val _ _ _ (⟨⟨_, v, ()⟩, [], [], []⟩ : Real _ T N)) state))
    refine val_le_rel (fun a b => a = ((above κ'.1, b), ())) ?_ ?_ p _ _ rfl
    · rintro f _ s rfl
      exact ((congrArg (avg · _) (law_lower ..)).trans ((avg_map ..).trans (avg_true _))).le
    · rintro x _ s H H' rfl u
      refine ((avg_map ..).trans ((congrArg (avg · _) (law_lower ..)).trans ((avg_map ..).trans ((congrArg (avg · _) (fixed_map ..)).trans
        (avg_map ..))))).trans_le (avg_le_avg fun r _ => u _ _ _ rfl)

/-! ## The two games -/
variable (A : Adversary S F T N)
abbrev Stage := Bool × (Keys × Config (scheme F T N)) ⊕ Bool × Keys × Real F T N
/-- The run on the keys K of all pairs. -/
def runAt (K : Party × Party → Key) : Prog Query Query.Ans Bool := play (σ := Stage F T N) (firstAt S F T N true K)
  (fun x s => raise ((strict S F T N).host x s)) (fun f s => raise ((strict S F T N).last f s)) A
theorem run_worth (g K) : fixed g (runAt S F T N A K) true = avg (α := Given E × Stage F T N) (fixed g (firstAt S F T N true K)) fun y =>
    val ((strict S F T N).fix g).host ((strict S F T N).fix g).fin (A y.1) y.2 :=
  (Up.worth_on (σ := Stage F T N) g (firstAt S F T N true K) _ _ A).symm
theorem host_eq (g) (x) (s : Stage F T N) : Eq (α := PMF (Reply S F T N x × Stage F T N)) (((checked S F T N).fix g).host x s)
    (((strict S F T N).fix g).host x s) := by
  rcases x with (x | d) | c <;> rcases s with ⟨_ | _, s⟩ | s <;> rfl
attribute [local irreducible] strictLast in
theorem last_eq (f : Forgery types) (s) (c : Common.weight f.sig.h ≤ 55) :
    Eq (α := Prog (Empty ⊕ Query) (Two Common.Nothing Query.Ans) Bool) ((checked S F T N).last f (.inr (true, s)))
      ((strict S F T N).last f (.inr (true, s))) := by
  have a : (Adaptive.Strong.checked F T N).last f s.2 = Hop.lower (Adaptive.Strong.Mirroring.leftLast F T N f s.2) := rfl
  have b : strictLast F T N f s.2 = Adaptive.Strong.Mirroring.leftLast F T N f s.2 := by rw [strictLast, if_pos c]
  exact a.trans (congrArg Hop.lower b.symm)
attribute [local irreducible] strictLast in
theorem left_le (few : ∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (A x)) (g : (z : Query) → z.Ans) :
    fixed g ((checked S F T N).play A) true ≤ fixed g (.draw (unif (Party × Party → Key)) (runAt S F T N A)) true := by
  refine (play_worth (checked S F T N) g A).trans_le (le_of_le_of_eq ?_ (bind_true (unif _) fun K => fixed g (runAt S F T N A K)).symm)
  refine le_of_le_of_eq ?_ (congrArg (avg (unif (Party × Party → Key))) (funext fun K => run_worth S F T N A g K)).symm
  refine ((congrArg (avg · _) (first_eq S F T N true g)).trans (avg_bind ..)).trans_le (avg_le_avg fun K _ => avg_le_avg fun y _ => ?_)
  refine (Adaptive.Strong.Mirroring.val_leaves _ _ (few _) _).trans_le (val_le_rel (fun (s t : Stage F T N) => s = t) ?_ ?_ _ _ _ rfl)
  · rintro f s _ rfl
    split_ifs with c
    swap; · exact zero_le
    rcases s with _ | ⟨_ | _, s⟩
    · exact le_rfl
    · exact le_rfl
    · exact (congrArg (fun p => fixed g (raise p) true) (last_eq S F T N f s c)).le
  · rintro x s _ G G' rfl u
    exact (congrArg (avg · G) (host_eq S F T N g x s)).trans_le (avg_le_avg fun r _ => u _ _ _ rfl)
/-- The first step of the layer front, over a host that answers oracle calls by the tables. -/
def reading (y : Wide.Public engine) : Lower E (Given E × Holding F T N) := (Falls.front F T N).first y
theorem law_first {μ : Type} {H : (x : (Wide.Call E ⊕ Change) ⊕ S.Choice) → μ → PMF (Asked S E x × μ)} {u : μ} (κ : Dealt)
    (fit : Falls.Mirror.Fits D κ.1) (o : ∀ z, lawWith (beside e H) ((wide (.ora z)).via widen) u = .pure (D.query z, u)) {β : Type}
    (f : Given E → Log (scheme F T N) → β) :
    lawWith (beside e H) (((fun y => f y.1 y.2.log) <$> reading F T N (blank κ.1.table.toPublic)).via widen) u =
      .pure (f (fill 0 (.above κ.1.table), fun _ => none) ⟨fill 0 (.above κ.1.table), []⟩, u) := by
  have o (z v) (h : v = D.query z) := (o z).trans (congrArg (fun v => PMF.pure (v, u)) h.symm)
  simp only [reading, Falls.front, Common.via_map, Common.via_bind, Common.via_pure, lawWith_map, lawWith_seq, lawWith_pure]
  erw [o (.inl (.expandA _)) _ fit.1, PMF.pure_bind, o (.inl (.halvesSk _)) _ fit.2.1, PMF.pure_bind, o (.inl (.halvesOk _)) _ fit.2.2,
    PMF.pure_bind, PMF.pure_map]
  rfl
theorem noting_first (κ : Dealt) (fit : Falls.Mirror.Fits D κ.1) : lawWith (beside e (ground D S F T N).host)
    ((noting S F T N).first (blank κ.1.table.toPublic)) (Steady.Lift.waiting S F T N true D false κ ∅) =
      .pure ((blank κ.1.table.toPublic, .inl (false, fill 0 (.above κ.1.table))), Steady.Lift.waiting S F T N true D false κ ∅) :=
  (lawWith_map ..).trans ((congrArg _ ((congrArg (fun p => lawWith _ (Prog.via widen p) _) (Functor.map_map ..)).trans
    (law_first S F T N D e κ fit (Steady.Lift.law_ora S F T N true D e false κ ∅) fun _ w => (blank κ.1.table.toPublic, w.pub)))).trans
      (PMF.pure_map ..))
theorem noting_run (B : Asker S E) (i t) : val (ground D S F T N).host (ground D S F T N).fin ((noting S F T N).run B i) t =
    val (beside e (ground D S F T N).host) (fun r t => val (upper D S F T N e).host (upper D S F T N e).fin (B r.1) (r.2, t))
      ((noting S F T N).first i) t := by
  refine (Falls.Mirror.val_aside _ (beside e (ground D S F T N).host) ..).trans ((Falls.Mirror.val_seq ..).trans (congrArg (val _ · _ _) ?_))
  exact funext₂ fun _ _ => (Falls.Mirror.val_seq ..).trans (Falls.Mirror.val_served ..)
theorem right_eq (G : (z : Falls.Mirror.Joint) → z.Ans) (B) : fixed G ((real S F T N noted).play B) true = (ground (data G) S F T N).worth B := by
  have e : Game.fix ((keyed S F T N noted).comp (Keyed.early names PrfInput.dist)) G = ground (data G) S F T N := by
    refine (Up.fix_comp (keyed S F T N noted) (Keyed.early names PrfInput.dist) G).trans ?_
    exact congrArg (Fix.under · (keyed S F T N noted) (data G).ground) (early_still G)
  unfold real
  exact e ▸ play_worth ((keyed S F T N noted).comp (Keyed.early names PrfInput.dist)) G B
theorem at_table (h1 : 1 ≤ T) :
    fixed D.query (runAt S F T N A D.K) true ≤ (ground D S F T N).worth ((noting S F T N).run ((front S F T N).run A)) := by
  rw [run_worth, Fix.worth, show (ground D S F T N).first = _ from Steady.Lift.floor_first S F T N true D, ← Falls.Mirror.keyGen_below,
    PMF.bind_map]
  refine ((congrArg (avg · _) (fixed_bind ..)).trans (avg_bind ..)).trans_le (le_of_le_of_eq (avg_le_avg fun κ m => ?_) (avg_bind ..).symm)
  have fit := Falls.Mirror.start_fits D (Falls.Mirror.below κ) (Falls.Mirror.keyGen_below D ▸ (PMF.mem_support_map_iff ..).2 ⟨κ, m, rfl⟩)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => (avg_pure ..).trans_le ?_) (avg_map ..).symm)
  let e (z : Empty) : Common.Nothing z := z.elim
  let κ' : Dealt := (Falls.Mirror.below κ, shares T (ringElement κ.ok) a)
  let u := pending S F T N D e false (fill 0 (.above κ'.1.table)) κ' ∅
  refine le_of_le_of_eq ?_ ((noting_run S F T N D e _ _ (Steady.Lift.waiting S F T N true D false κ' ∅)).trans
    ((congrArg (avg · _) (noting_first S F T N D e κ' fit)).trans (avg_pure ..))).symm
  refine le_of_le_of_eq ?_ ((Mirror.front_run S F T N e A _ _ u).trans ((congrArg (avg · _) ((lawWith_map ..).trans ((congrArg _
    (law_first S F T N D e κ' fit (law_ora S F T N D e false _ κ' ∅) Prod.mk)).trans (PMF.pure_map ..)))).trans (avg_pure ..))).symm
  exact (val_bottom ..).trans_le (stages S F T N D e _ _ _ _ _ ⟨κ', ∅, _, _, [], rfl, rfl, rfl, rfl, rfl, nofun, h1, nofun, by simp⟩)
end Graupel.Adaptive.After.Strong.Mirroring

namespace Graupel.Adaptive.After.Strong
open Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (data)
theorem mirrors : Mirrors := fun S E F T N A _ h1 _ _ _ few => by
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (Falls.Mirror.lazy_le_at _ _ (.draw (unif (Party × Party → Key)) (Mirroring.runAt S F T N A)) _ fun g _ =>
    Mirroring.left_le S F T N A few g).trans ?_
  refine le_of_le_of_eq ?_ (congrArg (· true) (Falls.Mirror.lazy_named
    ((real S F T N Adaptive.Strong.noted).play ((noting S F T N).run ((front S F T N).run A)))))
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => ?_) (bind_true ..).symm)
  refine le_of_eq_of_le (congrArg (· true) (Falls.Mirror.lazy_left K _).symm) (Falls.Mirror.lazy_le_at _ _ _ _ fun G hG => ?_)
  obtain rfl : (data G).K = K := funext fun h => hG (.inr (.name h)) _ rfl
  rw [Falls.Mirror.fixed_left, Mirroring.right_eq]
  exact Mirroring.at_table S F T N (data G) A h1
end Graupel.Adaptive.After.Strong
