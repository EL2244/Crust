import Graupel.Turns.Keys.Proof.FormZero.Follow
import Graupel.Turns.Keys.Strong.Proof.Zero.FollowEnds
import Graupel.Turns.Keys.Strong.Proof.Zero.Keyed
/-! # After key generation, the strong forms of form 0 by turns: the wrapper in Graupel's game follows the last game -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew hiding Primitives placed late tabled Aim goal chance wrapped wrapping random advCollision
open Graupel.Turns.Crew.Follow hiding leftVal rightVal right_one run_le around random_eq collision_eq tied_first lowGame
open Graupel.Turns.Crew.Pass (Farther)
open FormZero (dealt noting aware turning routed moved Hits)
open FormZero.Wrap hiding leftRun won found jointRun leftVal rightVal left_ask right_ask right_one run_le after_change judge
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Opens)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_then pure_then serve_along lazy_of_fixed)
open scoped ENNReal
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) (form : Form) {α : Type}

/-! ## Graupel's game with the record of entries -/
def judge {Q : Type} {R : Q → Type} (ora : (z : Graupel.Oracle) → Prog Q R z.Ans) (a : Graupel.Many) (s : Ground F Z) : Prog Q R Bool :=
  (fun b => decide b) <$> (Plain.goal F.toPrimitives (Z.f + 1) Z.N form (marksOf s.2) a s.1.2.1).via ora
theorem unlisted (x g l) : (fun r => (r.1, r.2.1, ())) <$> hashing F Z C Out.cell Out.tabled x (g, l) =
    Graupel.hosting F.toPrimitives (Z.f + 1) Z.N Out.cell
      (fun p x (u : Unit) => (·, u) <$> Out.route F.toPrimitives C Out.cell Out.tabled p x) x (g, ()) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact map_twice ..
  · rw [hashing, Out.hosting_step, Out.hosting_step]
    split_ifs
    · rw [← Out.serve_onto (H := Graupel.listing F.toPrimitives C Out.cell Out.tabled (g.state i : State E).secrets) (fun _ => ()) ?_ _ l,
        map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
theorem low_le (B) : (lowGame F Z o C (judge F Z form Out.cell)).chance B ≤ (prf F.toPrimitives false).chance fun _ =>
    (Plain.toPrf F.toPrimitives (Z.f + 1) Z.N o C (Plain.goal F.toPrimitives (Z.f + 1) Z.N form)).run B () := by
  refine (chance_on ..).trans_le ?_
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure]
  erw [Back.toPrf_run]
  rw [Out.lazy_side, ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _]
  erw [Back.run_via]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_le_of_eq (lazy_of_fixed _ (p' := Back.run _ _ _ o C _ Out.cell
    (Out.route F.toPrimitives C Out.cell Out.tabled) B) fun g => ?_) (congrArg (fun a => lazy _ (Back.run _ _ _ o C _ _ a B) _ true) ?_))
  swap
  · funext p x
    cases x
    exacts [rfl, rfl, by simp only [Out.route, Out.keyed_via]; rfl]
  refine (FormZero.Runs.fixed_run (below F Z C) o C g Out.cell [] _ _ (fun a l s => (fun b => decide b) <$>
    (Plain.goal F.toPrimitives (Z.f + 1) Z.N form (marksOf l) a s.1).via Out.cell) _ B).trans_le
    (le_of_le_of_eq ?_ (FormZero.Runs.fixed_run ..).symm)
  refine avg_le_avg fun y _ => ?_
  rw [fixed_run, fixed_run, FormZero.Runs.closing, FormZero.Runs.closing, funext₂ (fixed_ended g _), funext₂ (fixed_ended g _)]
  let R (s : Ground F Z) (s' : Dealt.Held (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) Unit Release.Marks.Mark) :=
    ∃ k c l n, s = ((k, c, l), n.map (·.1)) ∧ s' = ((k, c, ()), n)
  have step (x s s') (G G' : _ → ℝ≥0∞) (r : R s s') (le : ∀ r t t', R t t' → G (r, t) ≤ G' (r, t')) :
      avg (fixed g (Dealt.kept (hashing F Z C Out.cell Out.tabled) (lowNote F Z) x s)) G ≤ avg (fixed g (Dealt.kept
        (Graupel.hosting F.toPrimitives (Z.f + 1) Z.N Out.cell fun p x (u : Unit) => (·, u) <$>
          Out.route F.toPrimitives C Out.cell Out.tabled p x) (Plain.noting F.toPrimitives (Z.f + 1) Z.N Opens) x s')) G' := by
    obtain ⟨k, c, l, n, rfl, rfl⟩ := r
    rw [Dealt.kept, Dealt.kept, ← unlisted F Z C x c l, map_twice, fixed_map, fixed_map, avg_map, avg_map]
    refine avg_le_avg fun r _ => le _ _ _ ⟨_, _, r.2.2, _, congrArg (_, ·) ?_, rfl⟩
    simp [Plain.noting, Release.Marks.marked, comp_def]
  refine staged_le R R (fun x s s' G G' _ => step x s s' G G') ?_ (fun x s s' G G' _ => step x s s' G G') ?_ _ _ _ ⟨_, _, _, [], rfl, rfl⟩
  · rintro c _ _ ⟨k, _, _, _, rfl, rfl⟩
    exact ⟨rfl, fun _ _ => ⟨rfl, _, _, _, _, rfl, rfl⟩⟩
  rintro d _ _ q ⟨k, _, _, _, rfl, rfl⟩ pass
  refine ⟨pass, val_le_rel R ?_ step q _ _ ⟨_, _, _, _, rfl, rfl⟩⟩
  rintro a _ _ ⟨k, _, _, _, rfl, rfl⟩
  rw [fixed_map, fixed_map, fixed_low _ _ _ (fun z => g (.inl z)) (fun _ => rfl), fixed_low _ _ _ (fun z => g (.inl z)) (fun _ => rfl),
    PMF.pure_map, PMF.pure_map]
  exact Proof.Hops.Core.pure_le fun u => @decide_eq_true _ (propDecidable _) (@of_decide_eq_true _ (propDecidable _) u).marked

/-! ## After the change -/
/-- The wrapper's last step. -/
abbrev moving (a : Listed) (g : Conf F Z × Crew.Side E) : Crew.Below F Z Graupel.Many := (fun f => (f.origin, f.msg, a.2.2)) <$>
  (Crew.toGraupel F Z C).last ⟨a.1, a.2.1, ⟨[], 0, fun _ => false⟩⟩ g
abbrev leftRun (g : (c : Cells) → c.Ans) := val (fun x s => fixed g (Dealt.kept (aware (leftHost F Z C)) (noting F Z Opens) x s))
  fun a s => fixed g (if Apart F.toPrimitives s.1.2.2.1.2.hashed then deciding F Z (goal F Z form) a s.2 s.1.2.1 else pure true) true
abbrev won := FormZero.Wrap.ending F Z C (moving F Z C) fun a s => (judge F Z form Out.cell a s).via up
abbrev found := FormZero.Wrap.ending F Z C (fun (_ : Listed) g => pure ((g.2.hashed ×ˢ g.2.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))
  fun a _ => pure (hit F a)
abbrev jointRun (g : (c : Cells) → c.Ans) := val (fun x s => fixed g (Law.nest (upper F Z C) (ground F Z C) x s))
  fun a s => fixed g (won F Z C form a s) true + fixed g (found F Z C a s) true
abbrev Rest := Prog (Move (Crew.scheme F Z)) (Crew.Moves F Z) Listed
variable (g : (c : Cells) → c.Ans) (l : List Mask) (k : Keys)
abbrev leftVal (p : Rest F Z) (s : Left F Z × Pass.Noted) : ℝ≥0∞ := leftRun F Z C form g p ((k, s.1.1, s.1.2, true, l), s.2)
abbrev rightVal (p : Rest F Z) (t : Farther F Z) : ℝ≥0∞ := jointRun F Z C form g p ((t.1, true, l), (k, t.2.1), t.2.2)
theorem left_ask (x f s) : leftVal F Z C form g l k (.ask x f) s =
    avg (fixed (shifted l g) (leftAt F Z C k x s)) fun y => leftVal F Z C form g l k (f y.1) y.2 := by
  have late := (congrFun (congrFun (aware_eq (leftHost F Z C)) x) (s.1.1, s.1.2, true, l)).trans (listed_late ..)
  refine (val_ask ..).trans ?_
  rw [Dealt.kept, late, map_twice, leftAt, fixed_map, fixed_map, avg_map, avg_map, fixed_routed]
  rfl
theorem right_ask (x f t) : rightVal F Z C form g l k (.ask x f) t =
    avg (fixed (shifted l g) (rightAt F Z C k x t)) fun y => rightVal F Z C form g l k (f y.1) y.2 := by
  obtain ⟨f, a, b, late⟩ : ∃ f : (y : _ ⊕ Private) → Crew.Below F Z (Two Move.Reply Private.Ans y), (∀ y, f (.inl y) = call (Sum.inl y)) ∧
      (∀ z, f (.inr z) = moved Crew.read l z) ∧ upper F Z C x (t.1, true, l) = (fun r => (r.1, r.2, true, l)) <$>
        (Crew.hosting F Z (Crew.answer C) (fun r x s _ => act C r x s) x t.1).via f := by
    rcases x with (_ | _) | _ | _ | _ <;> refine ⟨_, ?_, ?_, rfl⟩ <;> exact fun _ => rfl
  refine (val_ask ..).trans ?_
  rw [Law.nest, late, Proof.Text.serve_map, Proof.Text.serve_via, serve_along (h := fun y t => (lowAt F Z C k y t).via (routed l))
    (fun t : Pass.Lower F Z => ((k, t.1), t.2)) ?_ _ t.2, ← Hop.via_serve, map_twice, map_twice, rightAt, fixed_map, fixed_map, avg_map,
    avg_map, fixed_routed]
  · rfl
  rintro (m | _ | _ | ⟨x, n⟩) t <;> simp only [a, b]
  · refine (serve_call ..).trans (Eq.symm ((congrArg _ (Hop.via_map ..)).trans ((map_twice ..).trans ?_)))
    exact congrArg _ (hashing_via ..)
  · rfl
  · rfl
  · show (moved Crew.read l (.own x n)).serve _ _ = _ <$> (_ <$> ownCell (.own x n)).via (routed l)
    rw [Hop.via_map, ownCell, via_call]
    simp only [FormZero.routed, FormZero.moved]
    cases l.find? _ <;> rfl
theorem right_one (p : Rest F Z) : ∀ t : Farther F Z, ¬ Apart F.toPrimitives t.1.2.hashed → 1 ≤ rightVal F Z C form g l k p t := by
  induction p with
  | ret f =>
    refine fun t h => le_of_le_of_eq ?_ (val_ret ..).symm
    exact le_add_left ((congrArg (PMF.pure · true) (hit_true F h)).trans (PMF.pure_apply_self _)).ge
  | draw q f ih => exact fun t h => le_of_le_of_eq ((avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b t h)) (val_draw ..).symm
  | ask x f ih =>
    intro t h
    rw [right_ask]
    refine (avg_const _ 1).ge.trans (avg_le_avg fun r m => ih r.1 r.2 fun a => h ?_)
    have sub := mem_fixed (kept_grows F Z C k x t) _ r m
    exact fun x hx y hy => a x (sub hx) y (sub hy)
variable {F Z C g l} {table : Table} {handle : Digest}
theorem run_le (p : Rest F Z) :
    ∀ s t, More C (shifted l g) table handle s t → leftVal F Z C form g l k p s ≤ rightVal F Z C form g l k p t := by
  induction p with
  | ret a =>
    intro s t h
    refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm)
    refine le_add_right ?_
    have tied := h.both.tied
    rw [if_pos (apart_of tied.hashed.2 tied.hashed.1), deciding, fixed_map, fixed_goal F Z _ (t := oraOf g) (fun _ => rfl), PMF.pure_map]
    refine le_of_le_of_eq ?_ (congrArg (· true) (show fixed g _ = fixed g ((judge F Z form Out.cell (lowHolding Z a.1.key,
      movedTo t.1.2.seen (muOf g t.1.1.log.pub.pk a.2.1) a.2.1, a.2.2) ((k, t.2.1), t.2.2)).via up) from rfl)).symm
    rw [judge, Hop.via_map, via_twice, fixed_map, fixed_low _ _ _ (oraOf g) (fun _ => rfl), PMF.pure_map]
    exact Proof.Hops.Core.pure_le fun u => @decide_eq_true _ (propDecidable _) (wins oneSet h (@of_decide_eq_true _ (propDecidable _) u))
  | draw q f ih => exact fun s t h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s t h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro s t h
    rw [left_ask, right_ask]
    exact sim_more (sim_all Follow.oracles openings approvings others pure_step keeps oneSet x) s t _ _ h (fun r s' t' h' => ih r s' t' h')
      (fun _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le) fun r t' no => right_one F Z C form g l k (f r) t' no
theorem after_change (d : Change) (p) {s t} (h : Before F Z C id s t) :
    leftRun F Z C form g p ((dealt F Z C).moved (turning F Z C fun t u => ({ u.1 with touched := t }, u.2)) d s).2 ≤
      jointRun F Z C form g p (turned F Z C d t.1, ((below F Z C).moved (fun _ u => u) d t.2).2) := by
  obtain ⟨k, table, p', q, l, u, rfl, rfl⟩ := h
  have copies (i) (hi : i ∉ C) : (turned F Z C d ((early F Z C table q, .start), false, l)).1.1.state i =
      bare C (((dealt F Z C).changed d k (early F Z C table p')).state i) := by
    refine congrArg₂ (fun x y => (⟨⟨i, Z.f + 1, Z.N, d.table table, handleAt F Z d table, x, y⟩, fun _ => .idle, fun _ => none⟩ : State E))
      ((add_zero _).trans (u i).1) (funext fun j => ?_)
    by_cases m : j ∈ C
    · exact (if_pos (.inr m)).trans ((if_pos m).trans (if_pos (.inr m))).symm
    · exact (if_neg (not_or.2 ⟨hi, m⟩)).trans (((u i).2 j m).trans (if_neg m).symm)
  have same := congrArg (fun P : Mask → Prop => l.filter fun x => decide (P x))
    (funext fun x => propext (hits_bare (F := F) (fun _ => rfl) copies x))
  refine (run_le form _ p (_, []) (_, (_, []), []) ⟨⟨tied_first (table := d.table table) (p := fun _ => (_, _, _))
    (q := fun _ => (_, _, _)) _ (sound_early F Z C d k table p' l) copies, fun _ _ => rfl, nofun⟩, fun _ _ _ _ _ _ _ _ m => ?_, ?_⟩).trans_eq ?_
  · obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  · exact (List.filterMap_map ..).trans (Eq.symm (List.filterMap_map ..))
  exact congrArg (fun n : List Mask => jointRun F Z C form g p
    (((_, { Crew.Side.start with touched := n.map fun q => (q.session, q.attempt) }), true, n), _)) same.symm
theorem _root_.Graupel.Turns.Keys.Strong.Zero.follows : Follows := fun form E F Z o C A => by
  refine le_trans ?_ (add_le_add ((collision_eq ..).trans (around ..)).ge ((around ..).ge.trans (low_le F Z o C form _)))
  rw [add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine (Dealt.chance_playing ..).trans_le (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_)
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  refine key (lazy_le Cells.dist _ _ _ 1 0 fun g => ?_)
  rw [one_mul, add_zero, Hop.play, begun_eq, map_then, fixed_bind, bind_true]
  refine le_trans ?_ (add_le_add (joint_le ..) (joint_le ..))
  rw [← Key.avg_add]
  refine avg_le_avg fun y m => le_of_le_of_eq ?_ (worth_add ..)
  obtain ⟨p, e⟩ := mem_fixed (leaves_dealer F Z _) _ _ m
  obtain ⟨k, s⟩ := y
  obtain rfl : s = idle Z k.table p := e
  refine ((fixed_run ..).trans (congrArg (val _ · _ _) (funext fun a => funext fun s => fixed_ended ..))).trans_le
    (staged_le (Before F Z C (IdealKeygen.fill 0)) (Before F Z C id) (before_oracle _) ?_ (before_oracle _) ?_ _ _ _
      ⟨_, _, p, fun _ => (_, 0, _), [], fun i => ⟨rfl, fun j m => by simp only [Dealt.hide, if_neg m]; rfl⟩, rfl, rfl⟩)
  · rintro c _ _ ⟨k, table, p, q, l, u, rfl, rfl⟩
    exact ⟨rfl, fun _ _ => ⟨rfl, _, _, p, q, l, u, rfl, rfl⟩⟩
  · rintro d s t q h pass
    exact ⟨by obtain ⟨k, table, p, q, l, u, rfl, rfl⟩ := h; exact pass, after_change form d q h⟩
end Graupel.Turns.Keys.Strong.Zero.Wrap
