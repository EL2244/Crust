import Graupel.Resets.Keys.Proof.MirrorFloor
/-! # Graupel under copies, after influenced keys: from the game on random functions to single attempts -/
noncomputable section
namespace Graupel.Resets.After.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Adaptive.After (drop val_after val_le_rest under_after)
open Graupel.Falls.Mirror (fixed_route lazy_le_at val_seq val_served val_aside keyGen_below)
open Graupel.Proof.Up (Fix beside)
open Graupel.Resets.Mirror (Data Scene data)
open Graupel.Resets.Wide (Dealt Memory Handed)
open Graupel.Tamper (above)
open scoped ENNReal
variable {E : Evaluator} (S : Source) (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) (D : Data)
attribute [local irreducible] Short Tamper.Change.passes

/-! ## The left side -/
/-- The states that the dealer gave, on the table t and the handle h. -/
def idle (t : Table) (h : Digest) (κ : Dealt) (i : Party) : State E :=
  ⟨⟨i, T, N, t, h, κ.share i, fun j => κ.K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
/-- The state before the change, where b says whether the choice was made. -/
def waiting (b : Bool) (t : Table) (h : Digest) (κ : Dealt) : Real E := ⟨⟨b, false, above κ.keys, ⟨t, idle T N t h κ, []⟩⟩, ⟨[], [], []⟩, []⟩
/-- What the adversary is shown. -/
def shown (κ : Dealt) : Given E := let t := fill 0 (.above κ.keys.table)
  (t, fun i => if i ∈ C then some ⟨⟨i, T, N, t, 0, κ.share i, 0⟩, fun _ => .idle, fun _ => none⟩ else none)
/-- The game on random functions at fixed tables. -/
abbrev left : Fix (Given E) (Reply S) (Bytes × Sig) :=
  .on D.cell ((fun y => (y.1, (⟨y.2, ⟨[], [], []⟩, []⟩ : Real E))) <$> opening F T N C ora) (host S F N C T) (last F C (rule F C k.late))
theorem left_first : (left S F T N C k D).first = (Resets.Mirror.dealer T D).map fun κ => (shown T N C κ,
    waiting T N false (.above κ.keys.table) (F.hash (.sharing (Table.above κ.keys.table).toPublished T N)) κ) := by
  have e : fixed D.top (Two.Up.start engine) = (fixed D.oracle keyGen).map Falls.Mirror.below :=
    (keyGen_below D.ground).symm.trans (congrArg _ (fixed_route (fun z => by cases z <;> rfl) _))
  show fixed _ _ = _
  rw [opening, fixed_map, fixed_map, fixed_route (g' := D.oracle) fun _ => rfl, Resets.Mirror.dealer, e, Tamper.dealer, fixed_bind]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
  refine congrArg _ (funext fun κ => ?_)
  simp only [sample, fixed_bind, fixed, fixed_pure, PMF.map_bind, PMF.pure_map, PMF.bind_pure, PMF.map_comp, comp_def]
  rfl
/-- The answer to a move before the change. -/
def unmoved : (x : Move) → x.Reply | .oracle z => D.oracle z | .start _ | .copy _ | .feed .. => .refused
theorem left_early (b t h κ x) : (left S F T N C k D).host (.inl (.inl x)) (waiting T N b t h κ) = .pure (unmoved D x, waiting T N b t h κ) := by
  rcases x with _ | _ | _ | ⟨_, _, x⟩
  any_goals rfl
  cases x <;> rfl
theorem left_choice (t h κ c) : (left S F T N C k D).host (.inr c) (waiting T N false t h κ) =
    (S.draw c (above κ.keys)).bind fun y => .pure (some y.1, waiting T N true t h { κ with keys := put κ.keys y }) := rfl
theorem left_change (t h₀ κ d) : let h := handle F T N d (d.table (.above κ.keys.table))
    (left S F T N C k D).host (.inl (.inr d)) (waiting T N true t h₀ κ) =
      .pure ((), late (above (moved C d κ).keys) (scene F C h T N k D (moved C d κ)).leftStart) := by
  intro h
  have e : changed F T N C d (above κ.keys) ⟨t, idle T N t h₀ κ, []⟩ = (scene F C h T N k D (moved C d κ)).leftStart.world := by
    refine congrArg (World.mk _ · []) (funext fun i => congrArg (fun v => (⟨⟨i, T, N, _, h, _, v⟩, _, _⟩ : State E)) (funext fun j => ?_))
    refine if_congr ?_ rfl rfl
    rcases le_total i j with u | u
    · rw [min_eq_left u, max_eq_right u]
    · rw [min_eq_right u, max_eq_left u]; exact Iff.comm
  rw [late, ← e]
  simp only [left, Fix.on, host, answering, waiting, and_self, not_false_eq_true, Bool.false_eq_true, if_true]
  rfl
theorem left_late (h κ p s) : let G := scene F C h T N k D κ
    val (left S F T N C k D).host (left S F T N C k D).fin p (late (above κ.keys) s) =
      val (fun x s => .pure (G.left x s)) (fun f s => indB (leftEnd F C k D κ f s)) (drop p) s := by
  refine (val_after (late (above κ.keys)) (fun x s => ?_) (fun d s => ?_) (fun c s => rfl) _ p s).trans
    (congrArg (val _ · _ _) (funext₂ fun f s => ?_))
  · show fixed _ _ = _
    rw [host_late, ← host_named (h := h), fixed_map, fixed_eval _ (Resets.Mirror.noDraw_host ..)]; rfl
  · simp only [left, Fix.on, host, answering, late, not_true, and_false, if_false]; rfl
  · have mu (pk m) : NoDraw (digest (fun x => ora (.H x)) pk m) := fun _ _ => trivial
    have mus (pk) (l : List Bytes) : NoDraw (l.mapM (digest (fun x => ora (.H x)) pk)) := by
      induction l with
      | nil => trivial
      | cons b l ih => rw [List.mapM_cons]; exact noDraw_bind (mu _ _) fun _ => noDraw_bind ih fun _ => trivial
    have n : NoDraw (last F C (rule F C k.late) f (late (above κ.keys) s)) :=
      noDraw_bind (noDraw_map _ (noDraw_bind (Resets.Mirror.noDraw_verify (fun _ => noDraw_call _) ..) fun _ => trivial)) fun _ =>
        noDraw_bind (mu _ _) fun _ => noDraw_bind (mus _ _) fun _ => trivial
    show fixed _ _ true = _
    rw [fixed_eval _ n, ← avg_true, avg_pure]; rfl
/-- With no change, the game is lost. -/
theorem left_lost (b t h κ f) : (left S F T N C k D).fin f (waiting T N b t h κ) = 0 := by
  show fixed _ _ true = _
  simp only [last, verdict, waiting, Bool.false_eq_true, false_and, decide_false, fixed_bind, fixed_map, bind_true, avg_map, fixed_pure]
  simp [avg]

/-! ## The right side -/
variable (e : (z : Empty) → Common.Nothing z)
/-- The layer front over the layer on the gate. -/
abbrev right := (floor S F T N C k D).under (front S F T N C) e
/-- A call with a sure answer. -/
theorem law_ask {Q α σ : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} {x a s t} (u : H x s = .pure (a, t))
    (f : R x → Prog Q R α) : lawWith H (.ask x f) s = lawWith H (f a) t := (congrArg (PMF.bind · _) u).trans (PMF.pure_bind ..)
theorem right_early (b) (t : Table) (κ x) : (right S F T N C k D e).host (.inl (.inl x)) (.inl (b, t), before b κ) =
    .pure (unmoved D x, .inl (b, t), before b κ) := by
  cases x
  case oracle z =>
    exact (congrArg (PMF.map _) (law_ask (H := beside e (floor S F T N C k D).host) (x := .inl _) (floor_oracle ..) _)).trans
      (PMF.pure_map ..)
  all_goals exact PMF.pure_map ..
theorem right_choice (t : Table) (κ c) : (right S F T N C k D e).host (.inr c) (.inl (false, t), before false κ) =
    (S.draw c (above κ.keys)).bind fun y => .pure (some y.1, .inl (true, fill y.1 t), before true { κ with keys := put κ.keys y }) := by
  refine (congrArg _ ((congrArg (PMF.bind · _) (floor_choice S F T N C k D κ c)).trans (PMF.bind_bind ..))).trans ((PMF.map_bind ..).trans ?_)
  exact congrArg _ (funext fun y => (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..))
theorem right_change (κ d) : let t := d.table (.above κ.keys.table); let h := handle F T N d t
    (right S F T N C k D e).host (.inl (.inr d)) (.inl (true, .above κ.keys.table), before true κ) =
      .pure ((), .inr (true, (h, t), []), after (d.passes κ.keys) h (moved C d κ) .start) :=
  (congrArg (PMF.map _) (law_ask (H := beside e (floor S F T N C k D).host) (x := .inl _) (floor_change ..) _)).trans (PMF.pure_map ..)
theorem front_run (M : Fix Handed (Asked S E) Wide.Output) (A : Adversary S E) (i t) : val M.host M.fin ((front S F T N C).run A i) t =
    val (beside e M.host) (fun r t => val (M.under (front S F T N C) e).host (M.under (front S F T N C) e).fin (A r.1) (r.2, t))
      ((front S F T N C).first i) t := by
  refine (val_aside _ (beside e M.host) ..).trans ((val_seq ..).trans (congrArg (val _ · _ _) ?_))
  exact funext₂ fun _ _ => (val_seq ..).trans (val_served ..)
theorem front_first (κ : Dealt) (fit : Falls.Mirror.Fits D.ground κ.keys) : lawWith (beside e (floor S F T N C k D).host)
    ((front S F T N C).first (blank (κ.handed C).1, (κ.handed C).2)) (before false κ) =
      .pure ((shown T N C κ, .inl (false, fill 0 (.above κ.keys.table))), before false κ) := by
  have o (z v) (h : v = D.oracle z) : beside e (floor S F T N C k D).host (.inl (.inl (.inl (.ora z)))) (before false κ) =
      .pure (v, before false κ) := h ▸ floor_oracle ..
  refine (law_ask (o (.expandA _) _ fit.1) _).trans ((law_ask (o (.halvesSk _) _ fit.2.1) _).trans
    ((law_ask (o (.halvesOk _) _ fit.2.2) _).trans ?_))
  refine congrArg (fun v => PMF.pure (((_, v), _), _)) (funext fun i => ?_)
  by_cases c : i ∈ C <;> simp only [Dealt.handed, c, if_true, if_false] <;> rfl

/-! ## The three stages -/
theorem sure {α : Type} {p : PMF α} {a : α} (u : p = .pure a) (φ : α → ℝ≥0∞) : avg p φ = φ a := u ▸ avg_pure ..
theorem stages (h1 : #C < T) (h2 : T ≤ N) (h3 : N ≤ 128) (p t h κ) : val (left S F T N C k D).host (left S F T N C k D).fin p
    (waiting T N false t h κ) ≤ val (right S F T N C k D e).host (right S F T N C k D e).fin p
      (.inl (false, fill 0 (.above κ.keys.table)), before false κ) := by
  refine val_le_rest (H := (left S F T N C k D).host) (H' := (right S F T N C k D e).host)
    (fun s u => ∃ b κ, s = waiting T N b t h κ ∧ u = (.inl (b, if b then .above κ.keys.table else fill 0 (.above κ.keys.table)), before b κ))
    ?_ ?_ p _ _ ⟨false, κ, rfl, rfl⟩
  · rintro f _ _ ⟨b, κ, rfl, rfl⟩
    exact (left_lost ..).trans_le zero_le
  rintro x _ _ f ⟨b, κ, rfl, rfl⟩ ih
  have same (r) := ih r _ _ ⟨b, κ, rfl, rfl⟩
  rcases x with (x | d) | c
  · exact (sure (left_early ..) _).trans_le (le_of_le_of_eq (same _) (Eq.symm (sure (right_early ..) _)))
  · cases b
    · exact (avg_pure ..).trans_le ((same _).trans_eq (Eq.symm ((avg_map ..).trans (avg_pure ..))))
    refine (sure (left_change ..) _).trans_le (le_of_le_of_eq ?_ (Eq.symm (sure (right_change ..) _)))
    refine le_of_le_of_eq ?_ (under_after (floor S F T N C k D) e _ true ..).symm
    have pass : Short (above (moved C d κ).keys) → d.passes κ.keys := fun u => by unfold Tamper.Change.passes; exact decide_eq_true u
    exact (left_late S F T N C k D _ (moved C d κ) ..).trans_le ((simulated ⟨h1, h2, h3⟩ _).trans (front_late S F T N C k D e _ _ pass ..))
  · cases b
    swap; · exact (avg_pure ..).trans_le ((same _).trans_eq (Eq.symm ((avg_map ..).trans (avg_pure ..))))
    refine ((congrArg (avg · _) (left_choice ..)).trans (avg_bind ..)).trans_le
      (le_of_le_of_eq (avg_le_avg fun y _ => ?_) ((congrArg (avg · _) (right_choice ..)).trans (avg_bind ..)).symm)
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (avg_pure ..)))
    exact ih _ _ _ ⟨true, { κ with keys := put κ.keys y }, rfl, rfl⟩
theorem started (A : Adversary S E) (h1 : #C < T) (h2 : T ≤ N) (h3 : N ≤ 128) (t h κ) (fit : Falls.Mirror.Fits D.ground κ.keys) :
    val (left S F T N C k D).host (left S F T N C k D).fin (A (shown T N C κ)) (waiting T N false t h κ) ≤
      val (floor S F T N C k D).host (floor S F T N C k D).fin ((front S F T N C).run A (blank (κ.handed C).1, (κ.handed C).2))
        (before false κ) := by
  let e (z : Empty) : Common.Nothing z := z.elim
  refine (stages S F T N C k D e h1 h2 h3 (A (shown T N C κ)) t h κ).trans_eq (Eq.symm ?_)
  refine (front_run S F T N C e (floor S F T N C k D) A _ (before false κ)).trans ?_
  exact sure (front_first S F T N C k D e κ fit) _
theorem at_table (A : Adversary S E) (h1 : #C < T) (h2 : T ≤ N) (h3 : N ≤ 128) :
    (left S F T N C k D).worth A ≤ (floor S F T N C k D).worth ((front S F T N C).run A) := by
  rw [Fix.worth, Fix.worth, left_first, floor_first]
  refine (avg_map ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (avg_map ..)))
  exact avg_le_avg fun κ m => started S F T N C k D A h1 h2 h3 _ _ κ (Resets.Mirror.dealer_fits T D m).1
theorem _root_.Graupel.Resets.After.mirrors : Mirrors := fun S E F T N C A rel h1 h2 h3 => by
  obtain ⟨k, rfl⟩ : ∃ k : Count, k.late = rel := by cases rel; exacts [⟨.opened, rfl⟩, ⟨.released, rfl⟩]
  rw [checked, chance_on, loose_eq, ← Resets.Mirror.lazy_left]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_at _ _ _ _ fun G _ => ?_)
  rw [Resets.Mirror.fixed_left]
  exact (Up.worth_on ..).symm.trans_le ((at_table S F T N C k (data G) A h1 h2 h3).trans (le_joint ..))
end Graupel.Resets.After.Mirror
