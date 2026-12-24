import Graupel.Turns.Keys.Proof.Tokens.Split
import Graupel.Turns.Whole.Proof.Pass.Mus
import Graupel.Turns.Whole.Proof.Pass.Outer
/-! # After key generation, Graupel with tokens: the PRF, collisions of the hash, and repeated strings -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Upper
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (serve_kept serve_then map_twice map_then then_map pure_then lazy_of_fixed fixed_sample)
open Graupel.Out (serve_onto lazy_side note freshen read_once left left_zero left_anti avg_serve)
open Graupel.Turns.Whole (Conf PairCall Hashed stepping withKeys pairPrf listed cell hosting_via hosting_step routed_via
  approving_via listing_via)
open Graupel.Turns.Whole.Coins (cellKey note_cell risk risk_falls owes Good)
open Graupel.Turns.Whole.Pass.Twice (last1)
open Graupel.Turns.Keys.FormZero
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
attribute [local irreducible] Tamper.Short
variable {Q α β : Type} {R : Q → Type} {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

/-! ## The keys of honest pairs -/
/-- The logs agree, and the states agree but for the stored keys of honest parties. -/
def Alike (K : Party × Party → Key) (c c' : Conf F Z × Unit) : Prop := Whole.Pass.Outside.Alike F Z C K (c, []) (c', [])
theorem alike_move (K : Party × Party → Key) (g) (x c c') (G G' : _ → ℝ≥0∞) (h : Alike F Z C K c c')
    (le : ∀ r d d', Alike F Z C K d d' → G (r, d) ≤ G' (r, d')) :
    avg (fixed g (Whole.hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z fun p => Whole.primitives F p.keys) x c)) G ≤
      avg (fixed g (Whole.hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z (withKeys F C K)) x c')) G' := by
  have := Whole.Pass.Outside.alike_step F Z C K g x (c, []) (c', []) (fun r => G (r.1, r.2.1)) (fun r => G' (r.1, r.2.1)) h
    fun r s t u => le _ _ _ ⟨u.1, u.2.1, rfl⟩
  rwa [Whole.Pass.keeping, Whole.Pass.keeping, fixed_map, fixed_map, avg_map, avg_map] at this
section
variable {F Z C} {K : Party × Party → Key} {c c' : Conf F Z × Unit} (h : Alike F Z C K c c')
include h
theorem Alike.noting (κ) : noting F Z Opens κ c.1 = noting F Z Opens κ c'.1 := by
  have same (j) : ∃ k, c.1.state j = { (c'.1.state j : Whole.State E) with
      secrets := { (c'.1.state j : Whole.State E).secrets with keys := k } } := by
    by_cases m : j ∈ C
    · exact ⟨_, h.2.1 j m⟩
    · obtain ⟨p, k, s1, run, batch, et, es, -⟩ := h.1.2.2 j m
      exact ⟨k, es.trans (by rw [show c'.1.state j = _ from et])⟩
  choose k e using same
  obtain ⟨⟨w, st, _⟩, _⟩ := c
  obtain rfl : st = _ := funext e
  funext x r
  unfold WithTokens.noting Whole.Pass.meeting
  split <;> rfl
theorem Alike.filled (b) : Alike F Z C K ((dealt F Z C).filled b c.1, c.2) ((dealt F Z C).filled b c'.1, c'.2) := by
  let new := (dealt F Z C).secrets fun p => { p with table := IdealKeygen.fill b p.table }
  refine ⟨⟨congrArg (fun w : Log (Whole.scheme F Z) => { w with pub := IdealKeygen.fill b w.pub }) h.1.1, h.1.2.1, fun i m => ?_⟩,
    fun j m => congrArg new (h.2.1 j m), rfl⟩
  obtain ⟨p, k, s1, run, batch, et, es, ans⟩ := h.1.2.2 i m
  refine ⟨{ p with table := IdealKeygen.fill b p.table }, k, s1, run, batch, congrArg new et, congrArg new es, fun y => (ans y).trans ?_⟩
  rcases y with (_ | _ | _) | (_ | _ | _ | _) <;> rfl
theorem Alike.changed (d κ) : Alike F Z C K ((dealt F Z C).changed d κ c.1, c.2) ((dealt F Z C).changed d κ c'.1, c'.2) := by
  refine ⟨⟨congrArg (fun w : Log (Whole.scheme F Z) => { w with pub := d.table w.pub }) h.1.1, h.1.2.1, fun i m => ?_⟩,
    fun j m => congrArg ((dealt F Z C).change d κ j) (h.2.1 j m), rfl⟩
  obtain ⟨p, k, s1, run, batch, et, es, ans⟩ := h.1.2.2 i m
  let new := d.state F Z C (ringElement κ.ok) i
  refine ⟨(new ⟨p, s1, run, batch⟩).secrets, fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else k j, _, run, batch,
    congrArg new et, congrArg new es, fun y => ?_⟩
  have := ans y
  rcases y with (_ | _ | ⟨j, y⟩) | (_ | _ | ⟨j, y⟩ | ⟨j, y⟩) <;> try rfl
  all_goals simp only [new, Whole.primitives, withKeys, Whole.routed, Whole.keyed, Shift.state, m, false_or] at this ⊢
  all_goals split_ifs at this ⊢
  exacts [rfl, this, rfl, this, rfl, this]
end
theorem avg_opening (g) (φ : _ → ℝ≥0∞) : avg (fixed g (((dealt F Z C).opening C).via call)) φ =
    avg (fixed g Whole.Pass.keys) fun κ => avg (unif _) fun a => avg (unif _) fun K => avg (unif _) fun b =>
      let s := Whole.Pass.dealt F Z κ a K b
      φ ((κ.table, fun i => if i ∈ C then some (s i) else none), κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩) := by
  rw [via_self, Dealt.opening, fixed_map, avg_map]
  refine (congrArg (avg · _) (fixed_bind ..)).trans ?_
  iterate 4 refine (Hyb.avg_bind' ..).trans (congrArg _ (funext fun _ => ?_))
  exact avg_pure ..
variable (win : Whole.Pass.Aim F Z α)
theorem run_le_keys (log : ∀ l a g g', g.log = g'.log → win l a g = win l a g') (A : Caller F Z o α) :
    lazy Whole.Oracle.dist (run F Z o C Opens win call (fun p => Whole.primitives F p.keys) A) (fun _ => none) true ≤
      avg (unif (Party × Party → Key)) fun K =>
        lazy Whole.Oracle.dist (run F Z o C Opens win call (withKeys F C K) A) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Whole.Oracle Whole.Oracle.Ans Bool) :
      avg q (fun b => lazy Whole.Oracle.dist (f b) (fun _ => none) true) =
      lazy Whole.Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  simp only [run, fixed_bind _ (sample _), fixed_sample, bind_true, Runs.fixed_run, avg_opening]
  iterate 2 refine le_of_le_of_eq (avg_le_avg fun _ _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => avg_le_avg fun b _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  refine Runs.hosted_le o (Rel := Alike F Z C K) (fun _ _ _ h => h.noting _) (alike_move F Z C K g) (fun _ _ _ h => h.filled _)
    (fun _ _ _ _ h => h.changed ..) (fun a l s t h => by rw [judge, log l a _ _ h.1.1]; rfl)
    (congrArg (fun f => A ((dealt F Z C).hide (_, f))) (funext fun i => ?_)) _ _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, _, rfl, rfl, fun y => ?_⟩⟩,
      fun i h => ?_, rfl⟩
  · by_cases h : i ∈ C
    · simp only [Whole.Pass.dealt, pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with (_ | _ | ⟨j, y⟩) | (_ | _ | ⟨j, y⟩ | ⟨j, y⟩) <;> try rfl
    all_goals
      simp only [Whole.primitives, withKeys, Whole.routed, Whole.keyed, Whole.approving, pair, h, false_or]
      split_ifs <;> rfl
  · simp only [Whole.Pass.dealt, pair, h, true_or, if_true]; rfl
theorem pair_run (A : Caller F Z o α) : (toPairPrf F Z o C win).run A () = aside Whole.Oracle.dist
    (run F Z o C Opens win (fun z => call (Sum.inr z)) (Whole.routed F C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c))
      (Whole.approving F fun c => call (Sum.inl c))) A) := Runs.playing_run ..
theorem le_pair (log : ∀ l a g g', g.log = g'.log → win l a g = win l a g') (A : Caller F Z o α) :
    chance F Z o C Opens win A ≤ (pairPrf F true).chance fun _ => (toPairPrf F Z o C win).run A () := by
  rw [chance_run, Whole.pair_true, pair_run]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)) ((run_le_keys F Z o C win log A).trans_eq ?_)
  simp only [Out.fixed_side, run_via, routed_via, approving_via, via_call, Out.settle]
  rfl
theorem pair_false (A : Caller F Z o α) : (pairPrf F false).chance (fun _ => (toPairPrf F Z o C win).run A ()) =
    (lazy Whole.Cell.dist (run F Z o C Opens win cell (Whole.routed F C cell Whole.tabled (Whole.approving F Whole.tabled)) A)
      (fun _ => none) true).toReal := by
  rw [pairPrf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, pair_run,
    lazy_side, ← Moment.tables.1 _ _ _ _ Whole.Cell.Ans _ Whole.Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _]
  simp only [run_via, routed_via, approving_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
/-- The run with the list of hashed inputs. -/
abbrev listing (hidden : (c : PairCall) → Prog Whole.Cell Whole.Cell.Ans c.Ans)
    (last : α → List Whole.Pass.Entry → Conf F Z × Whole.Seen E → Prog Whole.Cell Whole.Cell.Ans β) (lost : β) (A : Caller F Z o α) :=
  Runs.run (dealt F Z C) o C cell [] (listed F Z C cell hidden) (noting F Z Opens) last lost (fun _ u => u) A
theorem run_listing (hidden) (A : Caller F Z o α) : run F Z o C Opens win cell (Whole.routed F C cell hidden (Whole.approving F hidden)) A =
    listing F Z o C hidden (judge F Z win cell) false A := by
  refine run_onto _ o C cell [] _ _ (fun _ => ()) id ?_ rfl (fun _ _ _ _ _ => rfl) ..
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · refine Eq.symm ((map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_)))
    exact map_twice ..
  · rw [listed, hosting_step, hosting_step]
    split_ifs
    swap; · rfl
    cases Whole.input Z (g.state i : Whole.State E).secrets x
    · rfl
    simp only [Option.elim, stepping]
    rw [← serve_kept (h := fun x u => (·, u) <$> Whole.routed F C cell hidden (Whole.approving F hidden) _ x) fun _ => rfl,
      ← serve_onto (H := Whole.listing F C cell hidden (g.state i : Whole.State E).secrets) (fun _ => ()) ?_ _ l]
    · refine (map_twice ..).trans (Eq.symm ?_)
      exact map_twice ..
    exact fun _ _ => map_twice ..
  · rfl
  · exact x.elim
/-- The verdict, lost at a collision among the hashed inputs. -/
def checked (a : α) (l : List Whole.Pass.Entry) (g : Conf F Z × Whole.Seen E) : Prog Whole.Cell Whole.Cell.Ans Bool :=
  (· && decide (Whole.Apart F g.2)) <$> judge F Z win cell a l g
theorem hashes (win) (A : Forger F Z o) :
    (lazy Whole.Cell.dist (listing F Z o C Whole.tabled (judge F Z win cell) false A) (fun _ => none) true).toReal ≤
    (lazy Whole.Cell.dist (listing F Z o C Whole.tabled (checked F Z win) false A) (fun _ => none) true).toReal +
      Whole.collision F ((toCollision F Z o C).run A ()) := by
  have e : fixed (fun e => e.elim) ((toCollision F Z o C).run A ()) = lazy Whole.Cell.dist (listing F Z o C Whole.tabled
      (fun _ _ g => pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) none A) fun _ => none := by
    refine (congrArg _ (Runs.playing_run ..)).trans ((fixed_aside ..).trans (congrArg (lazy _ · _) ((Runs.run_via ..).trans ?_)))
    simp only [Whole.toCollision, hosting_via, Hop.via_map, Hop.via_serve, listing_via]
    rfl
  rw [Whole.collision, odds, fixed_map, e, ← lazy_map, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Whole.Cell.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [run_reached, then_map, fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg ?_
  rintro ⟨f, t, _ | _ | _, ⟨κ, c, l⟩, n⟩ -
  · exact le_self_add
  · exact ((fixed_ended ..).trans (if_neg nofun)).trans_le zero_le
  by_cases h : Whole.Apart F l
  · refine le_add_right ((fixed_ended ..).trans (Eq.trans ?_ (fixed_ended ..).symm)).le
    simp only [worth, checked, h, decide_true, Bool.and_true, id_map']
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Whole.Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem freshen_run (A : Caller F Z o α) : (listing F Z o C Whole.tabled (checked F Z win) false A).via
    (freshen Whole.Cell.dist cellKey) = listing F Z o C Whole.freshly (checked F Z win) false A := by
  have e₁ : (fun z => (cell z).via (freshen Whole.Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (Whole.tabled c).via (freshen Whole.Cell.dist cellKey)) = Whole.freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, (_ | _ | _) | (_ | _ | _)⟩ <;> rfl)
  refine (Runs.run_via ..).trans ?_
  simp only [listed, hosting_via, Hop.via_serve, listing_via, checked, Hop.via_map, judge_via, e₁, e₂]
  rfl
/-- The bound on repeats reads the runs, the batches and the count of blocks alone. -/
theorem risk_le {c c' : Conf F Z × Whole.Seen E} (l) (same : ∀ π, owes F Z c'.1 π = owes F Z c.1 π)
    (count : Whole.blocks F Z c'.1.log = Whole.blocks F Z c.1.log) : risk F Z (c', l) ≤ risk F Z (c, l) := by
  by_cases h : ∃ W, Good F Z W c.1 l
  swap; · exact (Whole.Coins.risk_le_one ..).trans_eq (if_neg h).symm
  refine ((if_pos (h.imp fun _ h => ?_)).trans ((congrArg left count).trans (if_pos h).symm)).le
  exact ⟨by simpa only [same] using h.single, by simpa only [same] using h.unread, h.nodup, by simpa only [same] using h.strings,
    h.few.trans_eq count.symm⟩
theorem repeats (g) (A : Caller F Z o α) : avg (fixed g ((reached (dealt F Z C) o C cell [] (listed F Z C cell Whole.tabled)
    (noting F Z Opens) A).serve (note cellKey) [])) (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  have first : ((dealt F Z C).begun (N := Whole.Pass.Entry) C cell ([] : Whole.Seen E)).serve (note cellKey) [] =
      (·, []) <$> (dealt F Z C).begun C cell [] := by
    rw [Dealt.begun, Proof.Text.serve_map, note_cell, map_twice, map_twice]
  rw [reached, serve_then, first, map_then, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e := avg_serve g (Law.nest ((dealt F Z C).hosted o (listed F Z C cell Whole.tabled) (noting F Z Opens) fun _ u => u)
    (note cellKey)) (fun r => indB !decide r.2.2.Nodup) (A y.1) (y.2, [])
  rw [Law.serve_serve, fixed_map, avg_map] at e
  refine (le_of_eq e).trans ((val_le_falls (fun s => risk F Z (s.1.2.2.1.2, s.2)) (fun a s => ?_) (fun x s => ?_) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · obtain ⟨W, h⟩ := h; simp [h.nodup, indB]
    · exact Hyb.ind_le _
  · rcases x with (x | d) | c <;> simp only [Law.nest, staged] <;> split_ifs
    · refine le_of_eq_of_le ?_ (risk_falls F C Z g x (s.1.2.2.1.2, s.2))
      simp only [Whole.Coins.noting, Dealt.kept, Law.nest, Proof.Text.serve_map, fixed_map, avg_map, Function.comp_def]
    · exact (avg_pure ..).le
    · exact (avg_pure ..).trans_le (risk_le F Z _ (fun ⟨_, π⟩ => by cases π <;> rfl) rfl)
    · exact (avg_pure ..).le
    · refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg fun κ _ => (avg_pure ..).trans_le ?_).trans_eq (avg_const ..))
      exact risk_le F Z _ (fun ⟨_, π⟩ => by cases π <;> rfl) rfl
    · exact (avg_pure ..).le
  · obtain ⟨κ, c, ⟨-, h, idle⟩, e⟩ := Crew.mem_fixed (Barred.leaves_begun cell []) g y m
    have none (π t) : ¬ owes F Z c π t := by
      rcases π with ⟨i, r | b⟩ <;> simp only [owes, idle i] <;> exact id
    rw [e]
    exact (if_pos ⟨∅, fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
      fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
theorem coins_le (A : Caller F Z o α) :
    (lazy Whole.Cell.dist (listing F Z o C Whole.tabled (checked F Z win) false A) (fun _ => none) true).toReal ≤
      (lazy Whole.Cell.dist (listing F Z o C Whole.freshly (checked F Z win) false A) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Whole.Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Whole.Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have last (a s l) : (Runs.closing false (checked F Z win) a s).serve (note cellKey) l =
      (·, l) <$> Runs.closing false (checked F Z win) a s := by
    obtain ⟨t, _ | b, s⟩ := s
    · rfl
    simp only [Runs.closing, ended, Option.elim, checked, judge, Proof.Text.serve_map, note_cell, map_twice]
  rw [listing, run_reached]
  conv_lhs => rw [← Whole.Pass.Outside.serve_note (reached ..), map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F Z o C g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
theorem chance_ideal (strict) (A : Forger F Z o) : (ideal F Z o C strict).chance A = (lazy Whole.Cell.dist
    (listing F Z o C Whole.freshly (fun f l g => last1 F Z strict f (g, l)) false A) (fun _ => none) true).toReal := by
  unfold ideal
  exact (dealt F Z C).chance_playing o C _ [] _ _ cell (listed F Z C cell Whole.freshly) (fun f l g => last1 F Z strict f (g, l)) A
theorem checked_le (A : Forger F Z o) : (lazy Whole.Cell.dist (listing F Z o C Whole.freshly (checked F Z (Whole.Pass.clean F Z)) false A)
    (fun _ => none) true).toReal ≤ (ideal F Z o C false).chance A := by
  rw [chance_ideal]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  simp only [run_reached, Runs.closing, fixed_bind, bind_true, fixed_ended]
  refine congrArg _ (funext fun r => congrArg (worth · _ _) (funext₂ fun f s => ?_))
  simp only [last1, Whole.Mu.last0, Whole.Mu.closing, Whole.verdict, fixed_bind, bind_true, checked, judge, Bool.false_eq_true,
    false_imp_iff, and_true, avg_const, fixed_map, map_true, avg_map]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Whole.Apart F s.1.2.2)) = PMF.pure (decide b && decide (Whole.Apart F s.1.2.2)) true
  cases (decide b && decide (Whole.Apart F s.1.2.2)) <;> simp [indB]
end Upper
open Common Upper Whole in
theorem outer_le : Outer := fun _ F Z o C A _ _ => by
  have real := le_pair F Z o C (Pass.clean F Z)
    (fun _ _ _ _ e => by simp only [Pass.clean, Pass.goal, Threshold.Model.forged, Whole.barred, e]) A
  have swap := sub_le_iff_le_add'.1 (le_abs_self ((pairPrf F true).chance (fun _ => (toPairPrf F Z o C (Pass.clean F Z)).run A ()) -
    (pairPrf F false).chance fun _ => (toPairPrf F Z o C (Pass.clean F Z)).run A ()))
  have random := Upper.pair_false F Z o C (Pass.clean F Z) A
  have hash := Upper.hashes F Z o C (Pass.clean F Z) A
  have coins := coins_le F Z o C (Pass.clean F Z) A
  have last := Upper.checked_le F Z o C A
  rw [run_listing] at random
  unfold outer advantage
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Turns.Keys.WithTokens
