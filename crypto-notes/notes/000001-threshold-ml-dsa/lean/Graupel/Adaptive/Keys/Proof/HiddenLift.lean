import Graupel.Adaptive.Keys.Proof.HiddenOuter
import Graupel.Adaptive.Keys.Proof.Lift
/-! # Hidden keys: from fixed tables to the game on late keys -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (Data Floor Real World Joint data begin closing pure_le)
open Graupel.Falls.Wide (Setting Memory Dealt Ground names pair)
open Graupel.Adaptive.After.Mirror (idle renamed)
open Graupel.Proof.Up (Fix beside)
open Common (Game)
open Graupel.Tamper (above)
open scoped ENNReal
attribute [local irreducible] deal Tamper.Short

section
variable {I I' Q Q' α α' C D Z σ τ μ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
  {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'} {lost : α'}
  {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
  {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)}
/-- Any host below a layer in three stages, from related states before the change. -/
theorem right_val (M : Fix I' R' α') (g : (z : Z) → V z) {H : (x : (Q ⊕ D) ⊕ C) → μ → PMF (Staged R D C x × μ)} {fin : α → μ → ℝ≥0∞}
    (Pre : μ → Bool → τ → M.σ → Prop) (zero : ∀ a s b t u, Pre s b t u → fin a s = 0)
    (e : ∀ x s b t u, Pre s b t u → Sim (fun a c => a.1 = c.1.1 ∧ Pre a.2 b c.1.2 c.2) (H (.inl (.inl x)) s) (lawWith (beside g M.host) (early x t) u))
    (c0 : ∀ y s t u, Pre s true t u → H (.inr y) s = .pure (none, s))
    (c1 : ∀ y s t u, Pre s false t u → Sim (fun a c => a.1 = some c.1.1 ∧ Pre a.2 true c.1.2 c.2) (H (.inr y) s) (lawWith (beside g M.host) (choose y t) u))
    (m0 : ∀ d s t u, Pre s false t u → H (.inl (.inr d)) s = .pure ((), s))
    (m1 : ∀ d s t u, Pre s true t u → ∃ s' a u', H (.inl (.inr d)) s = .pure ((), s') ∧ lawWith (beside g M.host) (move d t) u = .pure ((true, a), u') ∧
      ∀ p, val H fin p s' ≤ rest (beside g M.host) M.fin host last (drop p) a u') (p s b t u) (r : Pre s b t u) :
    val H fin p s ≤ val (M.under (staged ν host last lost first early choose move) g).host
      (M.under (staged ν host last lost first early choose move) g).fin p (.inl (b, t), u) := by
  let L := staged ν host last lost first early choose move
  refine val_le_rest (H' := (M.under L g).host) (fun s s' => ∃ b t, s'.1 = .inl (b, t) ∧ Pre s b t s'.2) ?_ ?_ p _ _ ⟨b, t, rfl, r⟩
  · rintro a s _ ⟨b, t, -, r⟩; exact (zero a s b t _ r).trans_le zero_le
  rintro x s ⟨_, u⟩ k ⟨b, t, rfl, r⟩ ih
  refine le_of_le_of_eq ?_ (Up.avg_under M L g ..).symm
  have same {y} := ih y s (.inl (b, t), u) ⟨b, t, rfl, r⟩
  rcases x with (x | d) | y
  · refine le_of_le_of_eq (e x s b t u r _ _ fun a c l => ?_) ((congrArg (avg · _) (lawWith_map ..)).trans (avg_map ..)).symm
    rw [l.1]; exact ih _ _ _ ⟨b, _, rfl, l.2⟩
  · cases b
    · rw [m0 d s t u r, avg_pure]; exact same.trans_eq (Eq.symm (val_ret ..))
    obtain ⟨s', a, u', e1, e2, l⟩ := m1 d s t u r
    refine le_of_le_of_eq ?_ ((congrArg (avg · _) ((lawWith_map ..).trans ((congrArg _ e2).trans (PMF.pure_map ..)))).trans (avg_pure ..)).symm
    rw [e1, avg_pure]; exact (l _).trans_eq (under_after M g _ true a u').symm
  · cases b
    swap; · rw [c0 y s t u r, avg_pure]; exact same.trans_eq (Eq.symm (val_ret ..))
    refine le_of_le_of_eq (c1 y s t u r _ _ fun a c l => ?_) ((congrArg (avg · _) (lawWith_map ..)).trans (avg_map ..)).symm
    rw [l.1]; exact ih _ _ _ ⟨true, _, rfl, l.2⟩
end
variable {E : Evaluator} {α : Type} (D : Data) (own : Party × Party → (x : PrfInput) → x.Ans) (S : Source) (F : Primitives E) (T N : ℕ) (rel : Bool)

/-! ## Before the change -/
def before (b : Bool) (κ : Dealt) (C : Finset Party) : (floor D own S F T N rel).σ := (.inl (b, κ, fresh C, .start), [])
variable (e : (z : Empty) → Common.Nothing z)
theorem law_early (b κ C x r C') (h : let P : Setting E := ⟨F, T, N, .above κ.1.table⟩
      lawWith (beside D.ground (boxed D own).host) (beforeChange P (Wide.plain P κ (keyedTools fun _ => none)) x (fresh C, .start)) [] =
        .pure ((r, fresh C', .start), [])) :
    lawWith (beside e (floor D own S F T N rel).host) ((wide x).via widen) (before D own S F T N rel b κ C) =
      .pure (r, before D own S F T N rel b κ C') := by
  refine (lawWith_call ..).trans ((congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg _ ((lawWith_map ..).trans (congrArg _ h))))).trans ?_)
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.pure_map ..))
theorem law_ora (b κ C z) : lawWith (beside e (floor D own S F T N rel).host) ((wide (.ora z)).via widen) (before D own S F T N rel b κ C) =
    .pure (D.query z, before D own S F T N rel b κ C) := by
  refine law_early D own S F T N rel e b κ C _ _ _ ?_
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨k, x⟩
  case inr =>
    simp only [beforeChange, Wide.Code.serve, Wide.Code.oracle]; rw [if_neg nofun]
    exact (congrArg (PMF.bind · _) (boxed_ask D own k x (l := []) fun _ m => nomatch m)).trans (PMF.pure_bind ..)
  all_goals exact PMF.pure_bind ..
theorem law_mark (b κ) {C : Finset Party} {i} (h : i ∉ C ∧ #C + 1 < T) : lawWith (beside e (floor D own S F T N rel).host)
    ((wide (.mark i)).via widen) (before D own S F T N rel b κ C) = .pure (some (κ.2 i), before D own S F T N rel b κ (insert i C)) :=
  law_early D own S F T N rel e b κ C _ _ _ (by dsimp only; rw [before_mark, if_pos h]; rfl)
theorem law_choice (κ C c) : lawWith (beside e (floor D own S F T N rel).host) (call (Sum.inl (Sum.inr c))) (before D own S F T N rel false κ C) =
    (S.draw c (above κ.1)).bind fun y => .pure (some y.1, before D own S F T N rel true (put κ.1 y, κ.2) C) :=
  (lawWith_call ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..)))
attribute [local irreducible] Tamper.Change.passes in
theorem law_change (κ C d) : lawWith (beside e (floor D own S F T N rel).host) (call (Sum.inl (Sum.inl (Sum.inr d))))
    (before D own S F T N rel true κ C) = .pure ((), after D own (picked d C) S F T N rel (handle F T N d (d.table (.above κ.1.table)))
      (d.low κ.1, κ.2 + d.shares) (d.passes κ.1)
      ((fresh C (picked d C), { Falls.Gate.Record.start with read := fun e => (picked d C e.1).isSome }), [])) :=
  (lawWith_call ..).trans (PMF.pure_map ..)
/-- The states of both sides before the change. -/
def Pre (s : Now F T N) (b : Bool) (w : Log (scheme F T N)) (u : (floor D own S F T N rel).σ) : Prop :=
  ∃ κ C t h l C₀, u = before D own S F T N rel b κ C ∧ s = (⟨b, false, above κ.1, begin F T N ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩⟩, C₀) ∧
    w.events = l ∧ fill 0 t = fill 0 w.pub ∧ fill 0 w.pub = fill 0 (.above κ.1.table) ∧ (b → w.pub = .above κ.1.table) ∧ #C < T ∧
    (∀ e ∈ l, ∃ i, e = .corrupt i) ∧ ∀ j, j ∈ C ↔ .corrupt j ∈ l
theorem ending_le (f) (u : Now F T N) : fixed (table D own) (ending F T N (Sound F T N rel) f u) true ≤
    if u.1.changed ∧ Short u.1.κ then fixed D.query (Falls.Mirror.last F T N rel f u.1.s) true else 0 := by
  rw [ending, fixed_shared]
  split_ifs with c
  · simp only [closing, Falls.Mirror.last, Falls.Mirror.mu, Text.then_map, fixed_bind, bind_true]
    exact avg_le_avg fun _ _ => avg_le_avg fun _ _ => avg_le_avg fun _ _ => pure_le fun h => ⟨h.1.2.2.2, h.1.2.2.1, h.2⟩
  · have no (r) : ¬ Sound F T N rel (u.1, r) := fun h => c ⟨h.1.1, h.1.2.1⟩
    simp only [no, decide_false, fixed_map, map_true]; simp [indB, avg]
theorem stages (p s b w u) (r : Pre D own S F T N rel s b w u) :
    val (fun x s => fixed (table D own) (serving S F T N x s)) (fun f s => fixed (table D own) (ending F T N (Sound F T N rel) f s) true) p s ≤
      val ((floor D own S F T N rel).under (front S F T N) e).host ((floor D own S F T N rel).under (front S F T N) e).fin p (.inl (b, w), u) := by
  refine right_val (floor D own S F T N rel) e (Pre D own S F T N rel) ?_ ?_ ?_ ?_ ?_ ?_ p s b w u r
  · rintro a _ b w _ ⟨κ, C, t, h, l, C₀, rfl, rfl, -⟩
    exact le_antisymm ((ending_le ..).trans_eq (if_neg fun c => nomatch c.1)) zero_le
  · rintro x _ b ⟨pub, l⟩ _ ⟨κ, C, t, h, _, C₀, rfl, rfl, rfl, r⟩ G G' le
    erw [serving_before, fixed_shared, fixed_map, avg_map]
    have same {y} := le (y, _) ((y, _), _) ⟨rfl, κ, C, t, h, l, C₀, rfl, rfl, rfl, r⟩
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
        ((congrArg _ (law_mark D own S F T N rel e b κ room)).trans (PMF.pure_map ..))))).symm
      refine (avg_pure ..).trans_le ((le _ _ ⟨?_, κ, insert i C, t, h, .corrupt i :: l, C₀, rfl, rfl, rfl, r1, r2, r3, ?_,
        List.forall_mem_cons.2 ⟨⟨i, rfl⟩, falls⟩, fun j => by simp [marked]⟩).trans_eq (avg_pure ..).symm)
      · exact congrArg (fun t => some ((⟨⟨i, T, N, t, 0, κ.2 i, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), [])) r1
      · rw [card_insert_of_notMem room.1]; exact room.2
    · exact x.elim
  · rintro y _ w _ ⟨κ, C, t, h, l, C₀, rfl, rfl, -⟩; rfl
  · rintro c _ ⟨pub, l⟩ _ ⟨κ, C, t, h, _, C₀, rfl, rfl, rfl, r1, r2, -, r⟩ G G' le
    refine le_of_le_of_eq ?_ (congrArg (avg · G') ((lawWith_map ..).trans (congrArg _ (law_choice D own S F T N rel e κ C c)))).symm
    rw [avg_map, avg_bind]
    refine (avg_bind ..).trans_le (avg_le_avg fun y _ => (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm))
    have e : fill y.1 pub = .above (put κ.1 y).table := (congrArg (fill y.1) r2 : fill y.1 (fill 0 pub) = _)
    exact le _ _ ⟨rfl, (put κ.1 y, κ.2), C, t, h, l, C₀, rfl, rfl, rfl, r1, congrArg (fill 0) e, fun _ => e, r⟩
  · rintro d _ w _ ⟨κ, C, t, h, l, C₀, rfl, rfl, -⟩; rfl
  rintro d _ ⟨pub, l⟩ _ ⟨κ, C, t, h, _, C₀, rfl, rfl, rfl, -, -, r3, few, falls, marked⟩
  obtain rfl : pub = _ := r3 rfl
  let K := picked d C; let k := handle F T N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
  let γ : Falls.Gate.Record := { Falls.Gate.Record.start with read := fun e => (K e.1).isSome }
  let s : Real F T N := begin F T N (changed F T N d (above κ.1) ⟨⟨t, l⟩, idle T N t h κ.2 D.K, ()⟩)
  have set : univ.filter (Log.Corrupt (S := scheme F T N) ⟨t, l⟩) = C := Finset.ext fun j => by simp [marked, Log.Corrupt]
  refine ⟨(⟨true, true, above κ'.1, s⟩, C), _, _, congrArg (fun c => PMF.pure ((), ((⟨true, true, above κ'.1, s⟩, c) : Now F T N))) set,
    (lawWith_map ..).trans ((congrArg _ (law_change D own S F T N rel e κ C d)).trans (PMF.pure_map ..)), fun p => ?_⟩
  refine (val_after (H := fun x s => fixed (table D own) (serving S F T N x s)) (H₁ := fun x s => fixed (table D own) (hosts F T N C (above κ'.1) x s)) 
    (fun s => ((⟨true, true, above κ'.1, s⟩, C) : Now F T N))
    (fun x s => fixed_map ..) (fun _ _ => rfl) (fun _ _ => rfl) _ p s).trans_le ?_
  by_cases ok : Short (above κ'.1)
  swap
  · exact (Up.val_lost (fun _ => True) (fun _ _ _ _ _ => trivial) (fun f s _ => le_antisymm ((ending_le ..).trans_eq (if_neg fun c => ok c.2))
      zero_le) _ _ trivial).trans_le zero_le
  rw [show d.passes κ.1 = true from decide_eq_true ok]
  refine (avg_le_avg fun y _ => (ending_le ..).trans_eq (if_pos ⟨rfl, ok⟩)).trans (after_le D own S F T N rel k κ' C d e _ s _ _
    ⟨nofun, fun _ => rfl, ?_, rfl, ⟨nofun, fun _ _ u => u⟩, Subset.refl _, nofun, fun i m n => (n m).elim, fun p u c => ?_⟩)
  · have rel' := Mirror.rel_change (G := world D own F T N rel k κ' C d) (d := d) (l.map (renamed F _ T N)) few
      (List.forall_mem_map.2 fun x m => let ⟨i, u⟩ := falls x m; ⟨i, u ▸ rfl⟩)
      (fun j => (marked j).trans (Mirror.mem_log ⟨t, l⟩ (e := .corrupt j)).symm) fun p k u => by
        simp only [merged, Option.mem_def.1 u]; rfl
    have state : s.g.state = idle T N (Falls.Mirror.table κ') k κ'.2 (merged D own K).K := funext fun i =>
      congrArg (fun v => ((⟨⟨i, T, N, _, k, _, v⟩, fun _ => .idle, fun _ => none⟩ : State E), [])) (funext fun j => Mirror.picked_pair d marked D.K i j)
    exact (congrArg (fun v => (world D own F T N rel k κ' C d).Rel ⟨⟨_, v, ()⟩, [], [], []⟩ _ _ _) state).mpr rel'
  · rw [show (fresh (E := E) C K).keys p = none from if_pos c] at u; cases u

/-! ## The two games -/
/-- The first step on the keys K of all pairs, and the run. -/
def firstAt (K : Party × Party → Key) : Prog Query Query.Ans (Given E × Now F T N) :=
  keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
    pure ((fill 0 κ.table, fun _ => none), ⟨false, false, κ, begin F T N ⟨⟨κ.table, []⟩,
      idle T N κ.table (F.hash (.sharing κ.table.toPublished T N)) (shares T (ringElement κ.ok) a) K, ()⟩⟩, ∅)
variable (A : Adversary S F T N)
def runAt (K : Party × Party → Key) : Prog Cell Cell.Ans Bool :=
  play ((firstAt F T N K).via shared) (serving S F T N) (ending F T N (Sound F T N rel)) A
theorem first_eq (g) : fixed g (starting F T N) = (unif _).bind fun K => fixed g ((firstAt F T N K).via shared) := by
  have s : starting F T N = (keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ =>
      sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
        pure ((fill 0 κ.table, fun _ => none), ⟨false, false, κ, begin F T N ⟨⟨κ.table, []⟩,
          idle T N κ.table (F.hash (.sharing κ.table.toPublished T N)) (shares T (ringElement κ.ok) a) K, ()⟩⟩, ∅)).via shared := by
    refine (Common.via_map ..).symm.trans (congrArg _ ?_)
    simp only [opening, Tamper.dealer, Common.via_bind, Common.via_sample, Common.via_pure, _root_.map_bind, map_pure]
    rfl
  simp only [s, fixed_shared]
  refine (fixed_bind ..).trans (Eq.trans ?_ (congrArg (PMF.bind _) (funext fun K => (fixed_bind ..).symm)))
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun κ => PMF.bind_comm ..)
theorem floor_first : (floor D own S F T N rel).first = (fixed (fun z => D.ground (.top z)) (Two.Up.start engine)).bind fun k =>
    (unif (Fin (T - 1) → RQ)).map fun a => (blank k.table.toPublic, before D own S F T N rel false (k, shares T (ringElement k.x') a) ∅) := by
  refine (PMF.pure_bind ..).trans ?_
  have s : lawWith (beside D.ground (boxed D own).host) ((Two.Up.start engine).via fun z => call (Sum.inr (Ground.top z))) [] =
      (fixed (fun z => D.ground (.top z)) (Two.Up.start engine)).map (·, []) := by
    refine Eq.trans ?_ (congrArg _ (Falls.Mirror.fixed_route (g := D.ground) (r := fun z => call (Ground.top z)) (fun _ => rfl) _))
    rw [← lawWith_side, via_via]; rfl
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg _ ((lawWith_map ..).trans (congrArg _ ((lawWith_seq ..).trans
    ((congrArg (PMF.bind · _) s).trans (PMF.bind_map ..)))))))).trans ?_
  refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun k => ?_))))
  exact (PMF.map_bind (unif _) _ _).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
theorem front_first (κ : Dealt) (fit : Falls.Mirror.Fits D κ.1) : lawWith (beside e (floor D own S F T N rel).host)
    ((front S F T N).first (blank κ.1.table.toPublic)) (before D own S F T N rel false κ ∅) = .pure (((fill 0 (.above κ.1.table), fun _ => none),
      .inl (false, ⟨fill 0 (.above κ.1.table), []⟩)), before D own S F T N rel false κ ∅) := by
  refine (lawWith_map ..).trans ((congrArg _ ?_).trans (PMF.pure_map _ (((fill 0 (.above κ.1.table), fun _ => none),
    (⟨fill 0 (.above κ.1.table), []⟩ : Log (scheme F T N))), before D own S F T N rel false κ ∅)))
  have o (z v) (h : v = D.query z) := (law_ora D own S F T N rel e false κ ∅ z).trans (congrArg (fun v => PMF.pure (v, _)) h.symm)
  simp only [Falls.front, Common.via_map, Common.via_bind, Common.via_pure, lawWith_map, lawWith_seq, lawWith_pure]
  erw [o (.inl (.expandA _)) _ fit.1, PMF.pure_bind, o (.inl (.halvesSk _)) _ fit.2.1, PMF.pure_bind, o (.inl (.halvesOk _)) _ fit.2.2,
    PMF.pure_bind, PMF.pure_map]
  rfl
theorem at_table (h1 : 1 ≤ T) : fixed (table D own) (runAt S F T N rel A D.K) true ≤ (floor D own S F T N rel).worth ((front S F T N).run A) := by
  rw [runAt, ← Up.worth_on, Fix.worth, Fix.worth, floor_first, ← Falls.Mirror.keyGen_below, PMF.bind_map, avg_bind]
  refine (congrArg (avg · _) ((fixed_shared ..).trans (fixed_bind ..))).trans_le ((avg_bind ..).trans_le (avg_le_avg fun κ m => ?_))
  have fit := Falls.Mirror.start_fits D (Falls.Mirror.below κ) (Falls.Mirror.keyGen_below D ▸ (PMF.mem_support_map_iff ..).2 ⟨κ, m, rfl⟩)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => (avg_pure ..).trans_le ?_) (avg_map ..).symm)
  let e (z : Empty) : Common.Nothing z := z.elim
  let κ' : Dealt := (Falls.Mirror.below κ, shares T (ringElement κ.ok) a)
  refine le_of_le_of_eq ?_ ((Mirror.front_run S F T N e A _ _ (before D own S F T N rel false κ' ∅)).trans
    ((congrArg (avg · _) (front_first D own S F T N rel e κ' fit)).trans (avg_pure ..))).symm
  exact stages D own S F T N rel e _ _ _ _ _ ⟨κ', ∅, _, _, [], ∅, rfl, rfl, rfl, rfl, rfl, nofun, h1, nofun, by simp⟩
theorem left_le (g) : fixed g (play (starting F T N) (serving S F T N) (ending F T N (Sound F T N rel)) A) true ≤
    fixed g (.draw (unif (Party × Party → Key)) (runAt S F T N rel A)) true := by
  have run (K) : fixed g (runAt S F T N rel A K) true = avg (fixed g ((firstAt F T N K).via shared)) fun y =>
      val (fun x s => fixed g (serving S F T N x s)) (fun f s => fixed g (ending F T N (Sound F T N rel) f s) true) (A y.1) y.2 :=
    (Up.worth_on g ((firstAt F T N K).via shared) _ _ A).symm
  refine (Up.worth_on ..).symm.trans_le (le_of_le_of_eq ?_ (bind_true (unif _) fun K => fixed g (runAt S F T N rel A K)).symm)
  refine le_of_le_of_eq ?_ (congrArg (avg (unif (Party × Party → Key))) (funext run)).symm
  exact ((congrArg (avg · _) (first_eq F T N g)).trans (avg_bind ..)).le
/-- The cells of the game with hidden keys in the joint family. -/
def place : Cell → Joint | .inl y => .inr (.own (pair y) y) | .inr z => Falls.Mirror.place z
def reading : (z : Cell) → (place z).Ans → z.Ans | .inl _, v => v | .inr z, v => Falls.Mirror.reading z v
theorem lifted (h1 : 1 ≤ T) : (event S F T N (Sound F T N rel)).chance A ≤
    (Keyed.late names PrfInput.dist).chance ((keyed S F T N rel).run ((front S F T N).run A)) := by
  rw [← listed_eq, ← chance_comp, event, chance_on, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (Falls.Mirror.lazy_le_at _ _ (.draw (unif (Party × Party → Key)) (runAt S F T N rel A)) _ fun g _ => ?_).trans ?_
  · exact left_le S F T N rel A g
  refine le_of_le_of_eq ?_ (congrArg (· true) (Falls.Mirror.lazy_named
    (Game.play ((keyed S F T N rel).comp (listed names PrfInput.dist)) ((front S F T N).run A))))
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => ?_) (bind_true ..).symm)
  have inj : Injective place := by
    rintro (a | a) (b | b) h
    · exact congrArg _ (Keyed.Cell.own.inj (Sum.inr.inj h)).2
    · rcases b with b | ⟨_, _⟩ <;> (try cases b) <;> cases h
    · rcases a with a | ⟨_, _⟩ <;> (try cases a) <;> cases h
    · exact congrArg _ (Falls.Mirror.place_inj h)
  have left : lazy Joint.law ((runAt S F T N rel A K).via fun z => reading z <$> call (place z)) (Falls.Mirror.named K) =
      lazy law (runAt S F T N rel A K) fun _ => none := (congrArg (lazy Joint.law · _) (Moment.via_renamed place reading _)).trans
    (lazy_renamed inj (fun | .inl _ => PMF.map_id _ | .inr z => Falls.Mirror.place_law z) _ _ _ fun z => by
      rcases z with _ | z | ⟨_, _⟩ <;> (try cases z) <;> rfl)
  refine le_of_eq_of_le (congrArg (· true) left.symm) (Falls.Mirror.lazy_le_at _ _ _ _ fun G hG => ?_)
  obtain rfl : (data G).K = K := funext fun h => hG (.inr (.name h)) _ rfl
  let own (h : Party × Party) (x : PrfInput) : x.Ans := G (.inr (.own h x))
  rw [Falls.Mirror.fixed_route (g' := table (data G) own) fun z => by rcases z with _ | z | ⟨_, _⟩ <;> (try cases z) <;> rfl]
  have e : Game.fix ((keyed S F T N rel).comp (listed names PrfInput.dist)) G = floor (data G) own S F T N rel :=
    (Up.fix_comp (keyed S F T N rel) (listed names PrfInput.dist) G).trans (congrArg (fun g =>
      ((listed names PrfInput.dist).fix g).under (keyed S F T N rel) (data G).ground) (funext fun z => by cases z <;> rfl))
  exact (at_table (data G) own S F T N rel A h1).trans_eq
    (e ▸ Mirror.play_worth ((keyed S F T N rel).comp (listed names PrfInput.dist)) G ((front S F T N).run A)).symm
end Graupel.Adaptive.After.Hidden
