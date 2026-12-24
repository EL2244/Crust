import Graupel.Proof.IdealKeygen.Outer
import Graupel.Proof.Strong.Release.Mus
import Graupel.Proof.Strong.Release.Outer
import Graupel.Turns.Keys.Proof.Tokens.Split
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
/-! # After key generation, the strong forms of Graupel: the PRF, collisions of the hash, and repeated strings -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain.Upper
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (via_twice serve_kept serve_then map_twice map_then then_map pure_then lazy_of_fixed fixed_sample leaves_then leaves_via)
open Graupel.Out (Conf Keyed cell cellKey direct route tabled serve_onto note freshen read_once left_zero left_anti avg_serve hosting_via
  hosting_step keyed_via listing_via note_cell risk owes leaves_fixed)
open Graupel.Release.Marks (Mark beyondGoal)
open Graupel.Release.Marks.Up (last1)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Keys.FormZero
open WithTokens.Upper (reached run_reached run_onto)
open scoped ENNReal
attribute [local irreducible] Tamper.Short
variable {Q Q' σ M α β : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin)
  (C : Finset Party) (win : Aim F T N α)

/-! ## The real game -/
theorem opening_eq : (graupel F T N C).opening C = Tamper.opening F T N C := map_twice ..
/-- No run has begun, and the log holds the corruptions alone. -/
theorem leaves_begun (ora : (z : Oracle) → Prog Q R z.Ans) (u : σ) : Leaves (fun y => let g := y.2.2.2.1.2.1
    g.log.events = C.toList.map (Event.corrupt (S := scheme F T N)) ∧ ∀ i, (∀ r, (g.state i : State E).run r = .idle) ∧ ∀ b, (g.state i : State E).batch b = none)
    ((graupel F T N C).begun (N := M) C ora u) := by
  obtain ⟨X, pre, keys, own, -, deal⟩ := Tamper.Top.opening_eq F T N C
  rw [Dealt.begun, opening_eq, deal]
  exact leaves_then (leaves_via (leaves_bind (leaves_true _) fun _ _ => leaves_map (P := fun d : Given E × Keys × Conf F T N =>
    d.2.2.log.events = C.toList.map (Event.corrupt (S := scheme F T N)) ∧ ∀ i, (∀ r, (d.2.2.state i : State E).run r = .idle) ∧
      ∀ b, (d.2.2.state i : State E).batch b = none) _ fun _ => ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩) _) fun _ h => h
/-- The verdict of the goal. -/
def judge (ora : (z : Oracle) → Prog Q R z.Ans) (a : α) (l : List Mark) (g : Conf F T N × σ) : Prog Q R Bool :=
  (fun b => decide b) <$> (win l a g.1).via ora
theorem judge_via (f : (x : Q) → Prog Q' R' (R x)) (ora a l) (g : Conf F T N × σ) :
    (judge F T N win ora a l g).via f = judge F T N win (fun z => (ora z).via f) a l g := by simp only [judge, Hop.via_map, via_twice]
/-- The run of the game with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Oracle) → Prog Q R z.Ans) (answer : Secrets → (x : Call E) → Prog Q R x.Ans) (A : Caller F T N o α) : Prog Q R Bool :=
  Runs.run (graupel F T N C) o C ora () (hosting F T N ora fun p x u => (·, u) <$> answer p x) (noting F T N Opens)
    (judge F T N win ora) false (fun _ u => u) A
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer A) : (run F T N o C win ora answer A).via f =
    run F T N o C win (fun z => (ora z).via f) (fun p x => (answer p x).via f) A := by
  simp only [run, Runs.run_via, Hop.via_map, hosting_via, judge_via]
theorem route_via (f : (x : Q) → Prog Q' R' (R x)) (ora hidden p x) :
    (route F C ora hidden p x).via f = route F C (fun z => (ora z).via f) (fun c => (hidden c).via f) p x := by
  cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem chance_run (A : Caller F T N o α) : chance F T N o C Opens win A ≤
    (lazy Oracle.dist (run F T N o C win call (fun p => primitives F p.keys) A) (fun _ => none) true).toReal := by
  rw [chance, Runs.chance_eq, run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  rw [Runs.fixed_run, Runs.fixed_run]
  refine avg_le_avg fun y _ => Runs.hosted_le o (Rel := Eq) (fun _ _ _ e => by rw [e]) ?_ (fun _ _ _ e => by rw [e])
    (fun _ _ _ _ e => by rw [e]) (fun _ _ _ _ e => by rw [e, judge, via_self]) rfl _ _ _ rfl
  rintro x ⟨c, _⟩ _ G G' rfl le
  refine le_of_le_of_eq ?_ (congrArg (avg · G') (Out.answer_eq F T N g x c)).symm
  rw [fixed_map]
  exact avg_le_avg fun y _ => le _ _ _ rfl

/-! ## The keys of honest pairs -/
/-- The logs agree, and the states agree but for the stored keys of honest parties. -/
def Alike (K : Party × Party → Key) (c c' : Conf F T N × Unit) : Prop := Release.Marks.Up.Alike F T N C K (c, []) (c', [])
theorem alike_move (K : Party × Party → Key) (g) (x c c') (G G' : _ → ℝ≥0∞) (h : Alike F T N C K c c')
    (le : ∀ r d d', Alike F T N C K d d' → G (r, d) ≤ G' (r, d')) : avg (fixed g (hosting F T N call (direct F) x c)) G ≤
      avg (fixed g (hosting F T N call (fun p x u => (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x c')) G' := by
  have := Release.Marks.Up.alike_step F T N C K g x (c, []) (c', []) (fun r => G (r.1, r.2.1)) (fun r => G' (r.1, r.2.1)) h
    fun r s t u => le _ _ _ ⟨u.1, u.2.1, rfl⟩
  rwa [Release.Marks.Up.keeping, Release.Marks.Up.keeping, fixed_map, fixed_map, avg_map, avg_map] at this
section
variable {F T N C} {K : Party × Party → Key} {c c' : Conf F T N × Unit} (h : Alike F T N C K c c')
include h
theorem Alike.noting (κ) : noting F T N Opens κ c.1 = noting F T N Opens κ c'.1 := by
  funext x r
  rw [Plain.noting, Tamper.Release.Top.entries_keys F T N C h.1 h.2.1]
  refine List.map_congr_left fun e _ => congrArg (e, ·) ?_
  by_cases m : e.1 ∈ C
  · exact congrArg (Release.Marks.hashAt · _ _) (h.2.1 _ m)
  · obtain ⟨p, k, run, batch, et, es, -⟩ := h.1.2.2 _ m
    exact (congrArg (Release.Marks.hashAt · _ _) es).trans (congrArg (Release.Marks.hashAt · _ _) et).symm
theorem Alike.filled (b) : Alike F T N C K ((graupel F T N C).filled b c.1, c.2) ((graupel F T N C).filled b c'.1, c'.2) := by
  refine ⟨⟨congrArg (fun w : Log (scheme F T N) => { w with pub := IdealKeygen.fill b w.pub }) h.1.1, h.1.2.1, fun i m => ?_⟩,
    fun j m => congrArg (IdealKeygen.fillState b) (h.2.1 j m), rfl⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := h.1.2.2 i m
  refine ⟨{ p with table := IdealKeygen.fill b p.table }, k, run, batch, congrArg (IdealKeygen.fillState _) et,
    congrArg (IdealKeygen.fillState _) es, fun y => ?_⟩
  rcases y with _ | _ | y
  exacts [rfl, rfl, ans _]
theorem Alike.changed (d κ) : Alike F T N C K ((graupel F T N C).changed d κ c.1, c.2) ((graupel F T N C).changed d κ c'.1, c'.2) :=
  ⟨Tamper.Top.keyed_change F T N C K d κ c c' h.1, fun j m => congrArg (d.state F T N C _ j) (h.2.1 j m), rfl⟩
end
theorem prf_run (A : Caller F T N o α) : (toPrf F T N o C win).run A () = aside Oracle.dist
    (run F T N o C win (fun z => call (Sum.inr z)) (route F C (fun z => call (Sum.inr z)) fun c => call (Sum.inl c)) A) := by
  refine (Runs.playing_run ..).trans ?_
  unfold run Graupel.toPrf
  dsimp only
  congr 3
theorem le_prf (log : ∀ l a g g', g.log = g'.log → win l a g = win l a g') (A : Caller F T N o α) :
    chance F T N o C Opens win A ≤ (prf F true).chance fun _ => (toPrf F T N o C win).run A () := by
  refine (chance_run ..).trans ?_
  rw [Out.prf_true, prf_run]
  simp only [Out.fixed_side, run_via, route_via, via_call, Out.settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, keys, own, id, deal⟩ := Tamper.Top.opening_eq F T N C
  have start (φ) := (congrArg (avg · φ) ((congrArg (fixed g) ((via_self _).trans ((opening_eq F T N C).trans deal))).trans
    (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun _ =>
      (congrArg (avg · φ) ((fixed_map ..).trans (congrArg _ (fixed_sample ..)))).trans (avg_map ..))))
  simp only [run, fixed_bind _ (sample _), fixed_sample, bind_true, Runs.fixed_run, start]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  refine Runs.hosted_le o (Rel := Alike F T N C K) (fun _ _ _ h => h.noting _) (alike_move F T N C K g) (fun _ _ _ h => h.filled _)
    (fun _ _ _ _ h => h.changed ..) (fun a l s t h => by rw [judge, log l a _ _ h.1.1]; rfl)
    (congrArg (fun f => A ((graupel F T N C).hide (_, f))) (funext fun i => ?_)) _ _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩, fun i h => ?_, rfl⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, Graupel.keyed, pair, id, h, false_or]
    split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
theorem prf_false (A : Caller F T N o α) : (prf F false).chance (fun _ => (toPrf F T N o C win).run A ()) =
    (lazy Cell.dist (run F T N o C win cell (route F C cell tabled) A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, prf_run, Out.lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _]
  simp only [run_via, route_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
/-- The run with the list of hashed inputs. -/
abbrev listed (hidden : (c : PrfCall) → Prog Cell Cell.Ans c.Ans)
    (last : α → List Mark → Conf F T N × Seen E → Prog Cell Cell.Ans β) (lost : β) (A : Caller F T N o α) :=
  Runs.run (graupel F T N C) o C cell [] (hosting F T N cell (Graupel.listing F C cell hidden)) (noting F T N Opens) last lost (fun _ u => u) A
theorem run_listed (hidden) (A : Caller F T N o α) :
    run F T N o C win cell (route F C cell hidden) A = listed F T N o C hidden (judge F T N win cell) false A := by
  refine run_onto _ o C cell [] _ _ (fun _ => ()) id (fun x s => Eq.symm ?_) rfl (fun _ _ _ _ _ => rfl) ..
  obtain ⟨g, l⟩ := s
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact map_twice ..
  · rw [hosting_step, hosting_step]
    split_ifs
    · rw [← serve_onto (H := Graupel.listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l, map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
/-- The verdict, lost at a collision among the hashed inputs. -/
def checked (a : α) (l : List Mark) (g : Conf F T N × Seen E) : Prog Cell Cell.Ans Bool :=
  (· && decide (Apart F g.2)) <$> judge F T N win cell a l g
theorem hashes (win) (A : Forger F T N o) :
    (lazy Cell.dist (listed F T N o C tabled (judge F T N win cell) false A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (listed F T N o C tabled (checked F T N win) false A) (fun _ => none) true).toReal +
      collision F ((toCollision F T N o C).run A ()) := by
  have e : fixed (fun e => e.elim) ((toCollision F T N o C).run A ()) = lazy Cell.dist (listed F T N o C tabled
      (fun _ _ g => pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) none A) fun _ => none := by
    refine (congrArg _ (Runs.playing_run ..)).trans ((fixed_aside ..).trans (congrArg (lazy _ · _) ((Runs.run_via ..).trans ?_)))
    simp only [Graupel.toCollision, hosting_via, listing_via]
    rfl
  rw [collision, odds, fixed_map, e, ← lazy_map, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [run_reached, then_map, fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg ?_
  rintro ⟨f, t, _ | _ | _, ⟨κ, c, l⟩, n⟩ -
  · exact le_self_add
  · exact ((fixed_ended ..).trans (if_neg nofun)).trans_le zero_le
  by_cases h : Apart F l
  · refine le_add_right ((fixed_ended ..).trans (Eq.trans ?_ (fixed_ended ..).symm)).le
    simp only [worth, checked, h, decide_true, Bool.and_true, id_map']
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem freshen_run (A : Caller F T N o α) : (listed F T N o C tabled (checked F T N win) false A).via (freshen Cell.dist cellKey) =
    listed F T N o C freshly (checked F T N win) false A := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  refine (Runs.run_via ..).trans ?_
  simp only [hosting_via, listing_via, checked, Hop.via_map, judge_via, e₁, e₂]
  rfl
theorem repeats (g) (A : Caller F T N o α) : avg (fixed g ((reached (graupel F T N C) o C cell []
    (hosting F T N cell (Graupel.listing F C cell tabled)) (noting F T N Opens) A).serve (note cellKey) []))
    (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  have first : ((graupel F T N C).begun (N := Mark) C cell ([] : Seen E)).serve (note cellKey) [] =
      (·, []) <$> (graupel F T N C).begun C cell [] := by
    rw [Dealt.begun, Proof.Text.serve_map, note_cell, map_twice, map_twice]
  have same (c c' : Conf F T N × Seen E) (l) (a : ∀ π, owes F T N c'.1 π = owes F T N c.1 π) (b) :=
    (IdealKeygen.Top.risk_eq F T N (s := (c, l)) (s' := (c', l)) a b rfl).le
  rw [reached, serve_then, first, map_then, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e := avg_serve g (Law.nest ((graupel F T N C).hosted o (hosting F T N cell (Graupel.listing F C cell tabled))
    (noting F T N Opens) fun _ u => u) (note cellKey)) (fun r => indB !decide r.2.2.Nodup) (A y.1) (y.2, [])
  rw [Law.serve_serve, fixed_map, avg_map] at e
  refine (le_of_eq e).trans ((val_le_falls (fun s => risk F T N (s.1.2.2.1.2, s.2)) (fun a s => ?_) (fun x s => ?_) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · obtain ⟨W, h⟩ := h; simp [h.nodup, indB]
    · exact Hyb.ind_le _
  · rcases x with (x | d) | c <;> simp only [Law.nest, staged] <;> split_ifs
    · refine le_of_eq_of_le ?_ (Out.risk_falls F C T N g x (s.1.2.2.1.2, s.2))
      simp only [Out.noting, Dealt.kept, Law.nest, Proof.Text.serve_map, fixed_map, avg_map, Function.comp_def]
    · exact (avg_pure ..).le
    · exact (avg_pure ..).trans_le (same _ _ _ (fun ⟨_, π⟩ => by cases π <;> rfl) rfl)
    · exact (avg_pure ..).le
    · refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg fun κ _ => (avg_pure ..).trans_le ?_).trans_eq (avg_const ..))
      exact (same _ _ _ (fun ⟨_, π⟩ => by cases π <;> rfl) rfl)
    · exact (avg_pure ..).le
  · obtain ⟨-, h⟩ := leaves_fixed g (leaves_begun F T N C cell []) y m
    have none (π t) : ¬ owes F T N y.2.2.2.1.2.1 π t := by
      rcases π with ⟨i, r | b⟩ <;> simp only [owes, (h i).1, (h i).2] <;> exact id
    exact (if_pos ⟨∅, fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
      fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
theorem coins_le (A : Caller F T N o α) :
    (lazy Cell.dist (listed F T N o C tabled (checked F T N win) false A) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (listed F T N o C freshly (checked F T N win) false A) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have last (a s l) : (Runs.closing false (checked F T N win) a s).serve (note cellKey) l =
      (·, l) <$> Runs.closing false (checked F T N win) a s := by
    obtain ⟨t, _ | b, s⟩ := s
    · rfl
    simp only [Runs.closing, ended, Option.elim, checked, judge, Proof.Text.serve_map, note_cell, map_twice]
  rw [listed, run_reached]
  conv_lhs => rw [← Release.Up.serve_note (reached ..), map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F T N o C g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
theorem chance_ideal (strict) (A : Forger F T N o) : (ideal F T N o C strict).chance A = (lazy Cell.dist
    (listed F T N o C freshly (fun f l g => last1 F T N strict f (g, l)) false A) (fun _ => none) true).toReal := by
  unfold ideal
  exact (graupel F T N C).chance_playing o C _ [] _ _ cell (hosting F T N cell (Graupel.listing F C cell freshly))
    (fun f l g => last1 F T N strict f (g, l)) A
theorem checked_le (A : Forger F T N o) : (lazy Cell.dist (listed F T N o C freshly (checked F T N (beyondGoal F T N)) false A)
    (fun _ => none) true).toReal ≤ (ideal F T N o C false).chance A := by
  rw [chance_ideal]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  simp only [run_reached, Runs.closing, fixed_bind, bind_true, fixed_ended]
  refine congrArg _ (funext fun r => congrArg (worth · _ _) (funext₂ fun f s => ?_))
  simp only [last1, Out.Mu.closing, fixed_bind, bind_true, checked, judge, Bool.false_eq_true, false_imp_iff, and_true, avg_const,
    fixed_map, map_true, avg_map]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Apart F s.1.2.2)) = PMF.pure (decide b && decide (Apart F s.1.2.2)) true
  cases (decide b && decide (Apart F s.1.2.2)) <;> simp [indB]
end Upper
open Common Upper Release.Marks in
theorem outer_le : Outer := fun _ F T N o C A _ _ _ => by
  have real := le_prf F T N o C (beyondGoal F T N) (fun _ _ _ _ e => by simp only [beyondGoal, e]) A
  have swap := sub_le_iff_le_add'.1 (le_abs_self ((prf F true).chance (fun _ => (Plain.toPrf F T N o C (beyondGoal F T N)).run A ()) -
    (prf F false).chance fun _ => (Plain.toPrf F T N o C (beyondGoal F T N)).run A ()))
  have random := prf_false F T N o C (beyondGoal F T N) A
  have hash := hashes F T N o C (beyondGoal F T N) A
  have coins := coins_le F T N o C (beyondGoal F T N) A
  have last := checked_le F T N o C A
  rw [run_listed] at random
  unfold advantage
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Turns.Keys.Strong.Plain
