import Graupel.Adaptive.Keys.Proof.LiftBelow
import Graupel.Adaptive.Whole.Proof.MirrorLowBase
/-! # After influenced keys: from fixed tables to the games -/
noncomputable section
namespace Graupel.Adaptive.After.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (Data Floor Real World Joint data)
open Graupel.Falls.Wide (Setting Memory Dealt Ground names)
open Graupel.Proof.Up (Fix beside)
open Common (Game)
open Graupel.Tamper (above)
open scoped ENNReal
variable {E : Evaluator} {α : Type} (S : Source) (F : Primitives E) (T N : ℕ) (rel : Bool) (D : Data)
attribute [local irreducible] deal Short

/-! ## The relation at the change -/
/-- The states of all parties before any step. -/
def idle (t : Table) (h : Digest) (f : Party → RQ) (K : Party × Party → Key) (i : Party) : State E × List (State E) :=
  (⟨⟨i, T, N, t, h, f i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩, [])
variable {F T N}
theorem rel_change {G : World E} {C : Finset Party} {d : Change} (l : List (Event (scheme G.F G.T G.N))) (few : #C < G.T)
    (falls : ∀ e ∈ l, ∃ i, e = .corrupt i) (marked : ∀ j, j ∈ C ↔ .corrupt j ∈ l) (keys : ∀ p, ∀ k ∈ picked d C p, k = G.D.K p) :
    G.Rel ⟨⟨⟨Falls.Mirror.table G.κ, l⟩, idle G.T G.N (Falls.Mirror.table G.κ) G.P.handle G.κ.2 G.D.K, ()⟩, [], [], []⟩
      ⟨⟨Falls.Mirror.table G.κ, l⟩, fun i => ⟨⟨i, G.T, G.N, Falls.Mirror.table G.κ, G.P.handle, 0, 0⟩, fun _ => .idle, fun _ => none⟩,
        ⟨fun _ _ => none, fun _ => [], [], []⟩⟩ (fresh C (picked d C)) { Falls.Gate.Record.start with read := fun e => (picked d C e.1).isSome } := by
  have none {i r x o n} (e : .step i r x o n ∈ l) : False := let ⟨_, u⟩ := falls _ e; nomatch u
  have good := (good_fresh G.P few d).2
  refine ⟨rfl, rfl, ⟨good, nofun, nofun, nofun, nofun, nofun, ⟨[], .nil, rfl, nofun⟩, ⟨rfl, rfl, rfl⟩, nofun, keys, nofun, nofun, nofun,
      nofun, nofun, fun e u => (good.seals.keys _ u).imp_right .inl, nofun, nofun, nofun⟩, ⟨fun _ _ ⟨_, _, e⟩ => (nomatch e), nofun⟩, rfl, marked,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, Nat.zero_le _,
    ((congrArg Set.ncard (Set.eq_empty_of_forall_notMem (s := attempts G.F G.T G.N ⟨Falls.Mirror.table G.κ, l⟩)
      fun _ ⟨_, _, _, _, ⟨_, _, e⟩, _⟩ => none e)).trans (Set.ncard_empty _)).trans_le
      (Nat.zero_le _), nofun, nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩,
    nofun, nofun, fun _ _ _ _ _ e => (none e).elim, fun _ _ _ _ ⟨_, _, e⟩ => (none e).elim⟩
theorem picked_pair (d : Change) {C : Finset Party} {bad : Party → Prop} (h : ∀ j, j ∈ C ↔ bad j) (K : Party × Party → Key) (i j) :
    (if bad i ↔ bad j then K (min i j, max i j) else d.keys (min i j, max i j)) = (picked d C (min i j, max i j)).getD (K (min i j, max i j)) := by
  have e : (min i j ∈ C ↔ max i j ∈ C) ↔ (bad i ↔ bad j) := by
    rcases le_total i j with u | u
    · rw [min_eq_left u, max_eq_right u, h, h]
    · rw [min_eq_right u, max_eq_left u, h, h]; exact Iff.comm
  unfold picked; dsimp only
  by_cases c : bad i ↔ bad j
  · rw [if_pos c, if_pos (e.2 c)]; rfl
  · rw [if_neg c, if_neg (mt e.1 c)]; rfl

/-! ## Before the change -/
variable (F T N)
def before (b : Bool) (κ : Dealt) (C : Finset Party) : (floor D S F T N rel).σ := (.inl (b, κ, fresh C, .start), ())
/-- The answers of the real steps before the change. -/
def earlyHost (κ : Dealt) (x : Wide.Call E) (s : Floor E) : PMF (x.Reply × Floor E) := let P : Setting E := ⟨F, T, N, .above κ.1.table⟩
  fixed D.low (beforeChange P (Wide.plain P κ (keyedTools fun _ => none)) x s)
theorem floor_early (b κ x s) : (floor D S F T N rel).host (.inl (.inl x)) (.inl (b, κ, s), ()) =
    (earlyHost F T N D κ x s).map fun r => (r.1, .inl (b, κ, r.2), ()) := by
  refine (congrArg (PMF.map _) ((congrArg (lawWith · _ _) (beside_still D)).trans (lawWith_flat ..))).trans ?_
  refine (PMF.map_comp ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ (fixed_map ..)))).trans ?_)
  exact (PMF.map_comp ..).trans (PMF.map_comp ..)
theorem early_ora (κ C z) : earlyHost F T N D κ (.ora z) (fresh C, .start) = .pure (D.query z, fresh C, .start) := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨k, x⟩
  case inr => simp only [earlyHost, beforeChange, Wide.Code.serve, Wide.Code.oracle]; rw [if_neg nofun]; rfl
  all_goals rfl
variable (e : (z : Empty) → Common.Nothing z)
theorem law_ora (b κ C z) : lawWith (beside e (floor D S F T N rel).host) ((wide (.ora z)).via widen) (before S F T N rel D b κ C) =
    .pure (D.query z, before S F T N rel D b κ C) :=
  (lawWith_call ..).trans ((floor_early ..).trans ((congrArg _ (early_ora ..)).trans (PMF.pure_map ..)))
theorem law_mark (b κ) {C : Finset Party} {i} (h : i ∉ C ∧ #C + 1 < T) : lawWith (beside e (floor D S F T N rel).host)
    ((wide (.mark i)).via widen) (before S F T N rel D b κ C) = .pure (some (κ.2 i), before S F T N rel D b κ (insert i C)) := by
  have : earlyHost F T N D κ (.mark i) (fresh C, .start) = .pure (some (κ.2 i), fresh (insert i C), .start) := by
    unfold earlyHost; dsimp only
    rw [before_mark, if_pos h]; rfl
  exact (lawWith_call ..).trans ((floor_early ..).trans ((congrArg _ this).trans (PMF.pure_map ..)))
theorem law_choice (κ C c) : lawWith (beside e (floor D S F T N rel).host) (call (Sum.inl (Sum.inr c))) (before S F T N rel D false κ C) =
    (S.draw c (above κ.1)).bind fun y => .pure (some y.1, before S F T N rel D true (put κ.1 y, κ.2) C) :=
  (lawWith_call ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..)))
attribute [local irreducible] Tamper.Change.passes in
theorem law_change (κ C d) : lawWith (beside e (floor D S F T N rel).host) (call (Sum.inl (Sum.inl (Sum.inr d))))
    (before S F T N rel D true κ C) = .pure ((), after D (picked d C) S F T N rel (handle F T N d (d.table (.above κ.1.table)))
      (d.low κ.1, κ.2 + d.shares) (d.passes κ.1) (fresh C (picked d C), { Falls.Gate.Record.start with read := fun e => (picked d C e.1).isSome })) :=
  (lawWith_call ..).trans (PMF.pure_map ..)
theorem law_lower (g : (z : Query) → z.Ans) (p : Prog Query Query.Ans α) : lawWith (beside g bottom.host) (lower p) () = (fixed g p).map (·, ()) :=
  (lawWith_bottom ..).trans (congrArg (fun q => (fixed g q).map _) (raise_lower p))
/-- The states of both sides before the change, where b says whether the choice was made. -/
def Pre (b : Bool) (s : Keys × Config (scheme F T N)) (w : Log (scheme F T N)) (u : Unit × (floor D S F T N rel).σ) : Prop :=
  ∃ κ C t h l, u.2 = before S F T N rel D b κ C ∧ s = (above κ.1, ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩) ∧ w.events = l ∧
    fill 0 t = fill 0 w.pub ∧ fill 0 w.pub = fill 0 (.above κ.1.table) ∧ (b → w.pub = .above κ.1.table) ∧ #C < T ∧
    (∀ e ∈ l, ∃ i, e = .corrupt i) ∧ ∀ j, j ∈ C ↔ .corrupt j ∈ l
theorem stages (sim : Simulated) (h1 : 1 ≤ T) (h2 : T ≤ N) (h3 : N ≤ 128) (p b s w u) (r : Pre S F T N rel D b s w ((), u)) :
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
    · simp only [early, waiting, Model.answer]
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
    refine le_of_le_of_eq ?_ (congrArg (avg · G') ((lawWith_map ..).trans ((congrArg _ (law_change S F T N rel D e κ C d)).trans
      (PMF.pure_map ..)))).symm
    refine (avg_pure ..).trans_le (le_of_le_of_eq (le _ _ fun pass => ⟨rfl, fun p => ?_⟩) (avg_pure ..).symm)
    have pass : d.passes κ.1 = true := pass
    rw [pass]
    refine le_trans ?_ (front_le D K S rel κ' e p _ (fresh C K, γ) (fun _ => rfl) fun _ => id)
    let W : World E := ⟨named F k, T, N, rel, keysOver D K, κ'⟩
    have rel' := rel_change (G := W) (d := d) (l.map (renamed F _ T N)) few
      (List.forall_mem_map.2 fun x m => let ⟨i, u⟩ := falls x m; ⟨i, u ▸ rfl⟩)
      (fun j => (marked j).trans (mem_log ⟨t, l⟩ (e := .corrupt j)).symm) fun p k u => by simp only [W, keysOver, K, Option.mem_def.1 u]; rfl
    refine le_trans ?_ (sim E W _ _ _ _ (moved F _ T N p) h1 h2 h3 rel')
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
/-- The first step of the checked game on the keys K of all pairs, and its run. -/
def firstAt (K : Party × Party → Key) : Prog Query Query.Ans (Given E × (checked S F T N rel).σ) :=
  keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
    pure ((fill 0 κ.table, fun _ => none), .inl (false, κ, ⟨⟨κ.table, []⟩,
      idle T N κ.table (F.hash (.sharing κ.table.toPublished T N)) (shares T (ringElement κ.ok) a) K, ()⟩))
variable (A : Adversary S F T N)
def runAt (K : Party × Party → Key) : Prog Query Query.Ans Bool :=
  play (firstAt S F T N rel K) (fun x s => raise ((checked S F T N rel).host x s)) (fun f s => raise ((checked S F T N rel).last f s)) A
theorem first_eq (g) : fixed g (raise ((checked S F T N rel).first ())) = (unif _).bind fun K => fixed g (firstAt S F T N rel K) := by
  have s : raise ((checked S F T N rel).first ()) = keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ =>
      sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
        pure ((fill 0 κ.table, fun _ => none), .inl (false, κ, ⟨⟨κ.table, []⟩,
          idle T N κ.table (F.hash (.sharing κ.table.toPublished T N)) (shares T (ringElement κ.ok) a) K, ()⟩)) := by
    refine (raise_map ..).trans ((congrArg _ (raise_lower _)).trans ?_)
    simp only [opening, Tamper.dealer, Common.via_bind, Common.via_sample, Common.via_pure, _root_.map_bind, map_pure]
    rfl
  rw [s]
  refine (fixed_bind ..).trans (Eq.trans ?_ (congrArg (PMF.bind _) (funext fun K => (fixed_bind ..).symm)))
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun κ => PMF.bind_comm ..)
theorem play_worth {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (g A) : fixed g (Γ.play A) true = (Γ.fix g).worth A :=
  (Up.worth_on ..).symm
theorem run_worth (g K) : fixed g (runAt S F T N rel A K) true = avg (fixed g (firstAt S F T N rel K)) fun y =>
    val ((checked S F T N rel).fix g).host ((checked S F T N rel).fix g).fin (A y.1) y.2 :=
  (Up.worth_on g (firstAt S F T N rel K) _ _ A).symm
theorem left_le (g) :
    fixed g ((checked S F T N rel).play A) true ≤ fixed g (.draw (unif (Party × Party → Key)) (runAt S F T N rel A)) true := by
  refine (play_worth ..).trans_le (le_of_le_of_eq ?_ (bind_true (unif _) fun K => fixed g (runAt S F T N rel A K)).symm)
  refine le_of_le_of_eq ?_ (congrArg (avg (unif (Party × Party → Key))) (funext fun K => run_worth S F T N rel A g K)).symm
  exact ((congrArg (avg · _) (first_eq S F T N rel g)).trans (avg_bind ..)).le
theorem floor_first : (floor D S F T N rel).first = (fixed (fun z => D.ground (.top z)) (Two.Up.start engine)).bind fun k =>
    (unif (Fin (T - 1) → RQ)).map fun a => (blank k.table.toPublic, before S F T N rel D false (k, shares T (ringElement k.x') a) ∅) := by
  refine (PMF.pure_bind ..).trans ((congrArg (PMF.map _) ((congrArg (lawWith · _ _) (beside_still D)).trans (lawWith_flat ..))).trans ?_)
  refine (PMF.map_comp ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_bind ..).trans
    (congrArg (PMF.bind · _) (Falls.Mirror.fixed_route (g' := fun z => D.ground (.top z)) (fun _ => rfl) _)))))))).trans ?_)
  refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun k => ?_))))
  exact (PMF.map_bind (unif _) _ _).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
theorem front_run (M : Fix (Public engine) (Asked S E) Sign.Output) (i t) : val M.host M.fin ((front S F T N).run A i) t =
    val (beside e M.host) (fun r t => val (M.under (front S F T N) e).host (M.under (front S F T N) e).fin (A r.1) (r.2, t))
      ((front S F T N).first i) t := by
  refine (Falls.Mirror.val_aside _ (beside e M.host) ..).trans ((Falls.Mirror.val_seq ..).trans (congrArg (val _ · _ _) ?_))
  exact funext₂ fun _ _ => (Falls.Mirror.val_seq ..).trans (Falls.Mirror.val_served ..)
theorem front_first (κ : Dealt) (fit : Falls.Mirror.Fits D κ.1) : lawWith (beside e (floor D S F T N rel).host)
    ((front S F T N).first (blank κ.1.table.toPublic)) (before S F T N rel D false κ ∅) = .pure (((fill 0 (.above κ.1.table), fun _ => none),
      .inl (false, ⟨fill 0 (.above κ.1.table), []⟩)), before S F T N rel D false κ ∅) := by
  refine (lawWith_map ..).trans ((congrArg _ ?_).trans (PMF.pure_map _ (((fill 0 (.above κ.1.table), fun _ => none),
    (⟨fill 0 (.above κ.1.table), []⟩ : Log (scheme F T N))), before S F T N rel D false κ ∅)))
  have o (z v) (h : v = D.query z) := (law_ora S F T N rel D e false κ ∅ z).trans (congrArg (fun v => PMF.pure (v, _)) h.symm)
  simp only [Falls.front, Common.via_map, Common.via_bind, Common.via_pure, lawWith_map, lawWith_seq, lawWith_pure]
  erw [o (.inl (.expandA _)) _ fit.1, PMF.pure_bind, o (.inl (.halvesSk _)) _ fit.2.1, PMF.pure_bind, o (.inl (.halvesOk _)) _ fit.2.2,
    PMF.pure_bind, PMF.pure_map]
  rfl
theorem early_still (G : (z : Joint) → z.Ans) : (Keyed.early names PrfInput.dist).fix (fun z => G (.inr z)) = still (data G) := by
  refine (box_fix ..).trans ?_
  unfold still
  congr 1
  · funext x s; cases x <;> rfl
  · funext b s; simp
theorem right_eq (G : (z : Joint) → z.Ans) (B) : fixed G ((real S F T N rel).play B) true = (floor (data G) S F T N rel).worth B := by
  have e : Game.fix ((keyed S F T N rel).comp (Keyed.early names PrfInput.dist)) G = floor (data G) S F T N rel := by
    refine (Up.fix_comp (keyed S F T N rel) (Keyed.early names PrfInput.dist) G).trans ?_
    exact congrArg (Fix.under · (keyed S F T N rel) (data G).ground) (early_still G)
  unfold real
  exact e ▸ play_worth ((keyed S F T N rel).comp (Keyed.early names PrfInput.dist)) G B
theorem at_table (sim : Simulated) (h1 : 1 ≤ T) (h2 : T ≤ N) (h3 : N ≤ 128) :
    fixed D.query (runAt S F T N rel A D.K) true ≤ (floor D S F T N rel).worth ((front S F T N).run A) := by
  rw [run_worth, Fix.worth, floor_first, ← Falls.Mirror.keyGen_below, PMF.bind_map, avg_bind, firstAt, fixed_bind, avg_bind]
  refine avg_le_avg fun κ m => ?_
  have fit := Falls.Mirror.start_fits D (Falls.Mirror.below κ) (Falls.Mirror.keyGen_below D ▸ (PMF.mem_support_map_iff ..).2 ⟨κ, m, rfl⟩)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => (avg_pure ..).trans_le ?_) (avg_map ..).symm)
  let e (z : Empty) : Common.Nothing z := z.elim
  let κ' : Dealt := (Falls.Mirror.below κ, shares T (ringElement κ.ok) a)
  refine le_of_le_of_eq ?_ ((front_run S F T N e A _ _ (before S F T N rel D false κ' ∅)).trans
    ((congrArg (avg · _) (front_first S F T N rel D e κ' fit)).trans (avg_pure ..))).symm
  exact (val_bottom ..).trans_le (stages S F T N rel D e sim h1 h2 h3 _ _ _ _ _
    ⟨κ', ∅, _, _, [], rfl, rfl, rfl, rfl, rfl, nofun, h1, nofun, by simp⟩)
theorem lifted : Lifted := fun sim S E F T N rel A h1 h2 h3 => by
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (Falls.Mirror.lazy_le_at _ _ (.draw (unif (Party × Party → Key)) (runAt S F T N rel A)) _ fun g _ =>
    left_le S F T N rel A g).trans ?_
  refine le_of_le_of_eq ?_ (congrArg (· true) (Falls.Mirror.lazy_named ((real S F T N rel).play ((front S F T N).run A))))
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => ?_) (bind_true ..).symm)
  refine le_of_eq_of_le (congrArg (· true) (Falls.Mirror.lazy_left K _).symm) (Falls.Mirror.lazy_le_at _ _ _ _ fun G hG => ?_)
  obtain rfl : (data G).K = K := funext fun h => hG (.inr (.name h)) _ rfl
  rw [Falls.Mirror.fixed_left, right_eq]
  exact at_table S F T N rel (data G) A sim h1 h2 h3
end Graupel.Adaptive.After.Mirror
