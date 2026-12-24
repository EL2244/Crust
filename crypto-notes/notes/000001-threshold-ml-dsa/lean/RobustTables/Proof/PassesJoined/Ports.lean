import RobustTables.Proof.PassesJoined.Kept

/-! # The calls of the simulator under fixed functions -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Knitting (true_extra tower_prove talked statedOf)
open RobustTables.Sworn (foldl_masks law_foldlM law_byFun)
open RobustTables.Knitting (proved)
set_option linter.unusedSectionVars false
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)

/-! ## The game below -/
section Below
variable (a : Under J C) (s : Low J C)
theorem below_hash (z : Bytes) : fixed a (below U w Q key (.inl z) s) = .pure (a (.inl (.inl (.inl (.inl z)))), s) := rfl
theorem below_move (x : X.Move) : fixed a (below U w Q key (.inr (.inl x)) s) =
    (fixed a.low (Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1.1)).map fun r => (r.1, ((r.2, s.1.1.2), s.1.2), s.2) := by
  rw [below, fixed_map, Pairs.fixed_lift]; rfl
/-- One step of a run, with the record of calls on chains. -/
def trailed (c : Links J C) (x : J.R.Turn C) : PMF (((x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight)) × Seats J C) × Trail J) :=
  fixed c ((stepping U w s.1.1.1.1 (opened s.1.1.1) s.1.1.2.1 s.1.2 x).serve trailing s.2)
theorem below_turn (x : J.R.Turn C) : fixed a (below U w Q key (.inr (.inr x)) s) =
    (trailed U w s a.links x).map fun r => (r.1.1.1, (Knitting.passed s.1 r.1.1.2.1 r.1.1.2.2, r.1.2), r.2) := by
  rw [below, fixed_map, fixed_via a _ a.links (fun _ => rfl)]; rfl
/-- The record after a call. -/
def trod (c : Links J C) : J.R.Extra C → Trail J → Trail J | .inl z, T => update T z (T z <|> some (c (.inl z))) | .inr _, T => T
theorem fixed_trailing (c : Links J C) (z T) : fixed c (trailing z T) = .pure (c z, trod c z T) := by cases z <;> rfl
theorem fixed_trailed {α : Type} (c : Links J C) (x : Prog (J.R.Extra C) Course.Extra.Val α) (T : Trail J) : (fixed c (x.serve trailing T)).map Prod.fst = fixed c x := by
  induction x generalizing T with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => exact (PMF.map_bind ..).trans (congrArg l.bind (funext fun b => ih b T))
  | ask z k ih =>
    show (fixed c (trailing z T >>= fun r => (k r.1).serve trailing r.2)).map _ = _
    rw [fixed_bind, fixed_trailing, PMF.pure_bind]
    exact ih _ _
theorem trailed_fst (c : Links J C) (x : J.R.Turn C) : (trailed U w s c x).map Prod.fst = turned U w c s.1 x := fixed_trailed ..
theorem below_ask (z : J.R.Extra C) : fixed a (below U w Q key (.inr (.inr (.ask z))) s) =
    if ∃ b x, z = .inl (.name (b, x)) ∧ s.1.1.2.1.offers b = none then .pure (none, s) else .pure (some (a.links z), s.1, trod a.links z s.2) := by
  rw [below_turn, trailed, stepping]
  simp only [Course.running]
  split_ifs
  · exact PMF.pure_map _ _
  · cases z <;> exact PMF.pure_map _ _
theorem below_plain {x : X.Move} (h : Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1.1 = Firm.move C U.1 Q key x s.1.1.1) {v s'}
    (e : fixed a.low (Firm.move C U.1 Q key x s.1.1.1) = .pure (v, s')) : fixed a (below U w Q key (.inr (.inl x)) s) = .pure (v, ((s', s.1.1.2), s.1.2), s.2) := by
  rw [below_move, h, e, PMF.pure_map]
end Below

/-! ## The simulator -/
variable (g : Fns J C) (N : Note J C) (s : Low J C)
theorem inner_call (x : J.R.Calls C) : lawWith (inner U w Q key g) (call (R := Inner.Val) (.inl x)) (N, s, ()) =
    (fixed (mid g) (below U w Q key x s)).map fun r => (r.1, N, r.2, ()) := by
  refine (lawWith_call (inner U w Q key g) (.inl x) _).trans ?_
  simp only [inner, under, Knitting.noting, playing, lawWith_map, lawWith_call, law_byFun, Pairs.fixed_lift, PMF.map_comp]; rfl
theorem inner_play (x : X.Move ⊕ J.R.Turn C) : lawWith (inner U w Q key g) (Knit.play x) (N, s, ()) =
    (fixed (mid g) (below U w Q key (.inr x) s)).map fun r => (r.1, N, r.2, ()) := inner_call U w Q key g N s _
theorem inner_still {x : X.Move} {v} (e : Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1.1 = Firm.move C U.1 Q key x s.1.1.1)
    (h : fixed (low g) (Firm.move C U.1 Q key x s.1.1.1) = .pure (v, s.1.1.1)) :
    lawWith (inner U w Q key g) (Knit.play (.inl x)) (N, s, ()) = .pure (v, N, s, ()) := by rw [inner_play, below_plain U w Q key _ s e h, PMF.pure_map]
theorem inner_hash (z : Bytes) : lawWith (inner U w Q key g) (call (R := Inner.Val) (.inl (.inl z))) (N, s, ()) =
    .pure (low g (.inl (.inl (.inl z))), N, s, ()) := by rw [inner_call, below_hash, PMF.pure_map]; rfl
theorem inner_more (z : J.More C) : lawWith (inner U w Q key g) (own (V := Extra.Val) (.inl z)) (N, s, ()) = .pure (more g z, Knitting.noted z (more g z) N, s, ()) := by
  refine (lawWith_call (inner U w Q key g) (.inr (.inl z)) _).trans ?_
  simp only [inner, under, Knitting.noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inl z) (), PMF.pure_map]; rfl
theorem inner_keys : lawWith (inner U w Q key g) (own (V := Extra.Val) (.inr ())) (N, s, ()) = .pure (keysIn g, N, s, ()) := by
  refine (lawWith_call (inner U w Q key g) (.inr (.inr ())) _).trans ?_
  simp only [inner, under, Knitting.noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inr ()) (), PMF.pure_map]; rfl
theorem false_early (z : X.Early) : lawWith (inner U w Q key g) (Knit.play (.inl (.ask z))) (N, s, ()) = .pure (low g (.inr (.inl z)), N, s, ()) :=
  inner_still U w Q key g N s rfl rfl
theorem false_late (z : X.Late) : lawWith (inner U w Q key g) (Knit.play (.inl (.late (.ask z)))) (N, s, ()) = .pure (latesOf (low g) (.inl z), N, s, ()) :=
  inner_still U w Q key g N s rfl rfl
theorem false_chain (B : J.Board) {z : J.R.Extra C} (h : ∀ b x, z = .inl (.name (b, x)) → s.1.1.2.1.offers b ≠ none) :
    lawWith (inner U w Q key g) ((falsePorts B).chain z) (N, s, ()) = .pure (some ((mid g).links z), N, (s.1, trod (mid g).links z s.2), ()) := by
  refine (inner_play U w Q key g N s _).trans ?_
  rw [below_ask, if_neg fun ⟨b, x, e, f⟩ => h b x e f, PMF.pure_map]
theorem false_statement {B : J.Board} {F : X.Front} (e : B.front.names = F.names) (j c) : lawWith (inner U w Q key g)
    (Ledger.statement (falsePorts B).early (falsePorts B).late B.front j c) (N, s, ()) = .pure (Sworn.statementOf J.Y (low g) F j c, N, s, ()) := by
  rcases c with (_ | _) | _ | _
  on_goal 2 => rfl
  all_goals simp only [Ledger.statement, falsePorts, lawWith_map, Sworn.statementOf, Front.at', e]
  · erw [false_early]; exact PMF.pure_map _ _
  · erw [false_late]; exact PMF.pure_map _ _
  · erw [false_late]; exact PMF.pure_map _ _
theorem false_world (B : J.Board) (src runs side) : lawWith (inner U w Q key g) ((falsePorts B).world src runs side) (N, s, ()) =
    .pure (falseOf C (low g) (keysIn g) B src runs side, N, s, ()) := by
  simp only [falsePorts]
  rw [lawWith_seq, inner_keys, PMF.pure_bind, lawWith_map,
    law_foldlM (F := fun W d => { W with masks := update W.masks d fun e => if Meets C e then latesOf (low g) (.inr d) e else 0 }), foldl_masks, PMF.pure_map]
  · rfl
  · intro W d
    rw [lawWith_map, inner_still U w Q key g N s (x := .late (.masks d)) rfl rfl, PMF.pure_map]
    rfl
theorem false_more (B : J.Board) {z : J.More C} (h : ∀ l e k, z ≠ .pad l e k) :
    lawWith (inner U w Q key g) ((falsePorts B).extra (.inl z)) (N, s, ()) = .pure (more g z, Knitting.noted z (more g z) N, s, ()) := by
  cases z with
  | pad l e k => exact (h l e k rfl).elim
  | _ => exact inner_more U w Q key g N s _
theorem false_prove (L b j st S h) : lawWith (tower (own (V := Extra.Val)) (inner U w Q key g)) (act (.prove j st S h)) (L, b, N, s, ()) =
    (talked (fun r u e => more g (.step r u e)) S st).map fun m => (m, proved L j st S h m, b, N, s, ()) :=
  tower_prove _ _ L b _ (fun r u e => inner_more U w Q key g N s (.step r u e)) ..
theorem right_deed {x : J.Deed C} (hx : ∀ y, x ≠ .move y) (t : J.Board × Set Item × Prop) (O : J.Oath C) (u) : right U w Q key g (.inr x) ((t, O), u) =
    (lawWith (tower (own (V := Extra.Val)) (inner U w Q key g)) (deed U (falsePorts t.1) t.1 O True x) u).map fun r => (r.1.1, (t, r.1.2), r.2) := by
  have e : feigned U (.inr x) (t, O) = (fun r => (r.1, t, r.2)) <$> deed U (falsePorts t.1) t.1 O True x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [right, under, e, lawWith_map, PMF.map_comp]; rfl
variable {s}
theorem false_told (h : Sworn.Kept C U.1 key (low g) s.1.1.1) {j} (hj : j ∉ C) (B c) :
    lawWith (inner U w Q key g) ((falsePorts B).told j c) (N, s, ()) = .pure (Told s.1.1.1 j c, N, s, ()) := by
  obtain ⟨⟨⟨⟨F₀, W, V⟩, T⟩, u⟩, t⟩ := s
  rcases c with c | c
  · refine inner_still U w Q key g N _ (x := .judge j c) rfl ?_
    by_cases e : c ∈ F₀.told j
    · rw [Firm.move, fixed_map, (h.whole.2.told j c e).2]
      exact (PMF.pure_map _ _).trans (congrArg (fun x => PMF.pure (x, F₀, W, V)) (by simp [Sworn.Told, e]))
    · obtain ⟨t, u⟩ : ∃ t, fixed (low g) (c.holds U.1 F₀ V j) = .pure t := by cases c <;> exact ⟨_, rfl⟩
      rw [Firm.move, fixed_map, u]
      exact (PMF.pure_map _ _).trans (congrArg (fun x => PMF.pure (x, F₀, W, V)) (by simp [Sworn.Told, e, hj]))
  · refine inner_still U w Q key g N _ (x := .late (.judge j c)) rfl ?_
    show fixed _ ((fun r => (r.1, F₀, r.2)) <$> lift (step C U.1 Q key (.judge j c) (W, V))) = _
    rw [fixed_map, Pairs.fixed_rear, step, (After.gives_holds U.1 key _ _ _ W.desk V j c).law_map, PMF.pure_map, PMF.pure_map]
    refine congrArg (fun x => PMF.pure (x, F₀, W, V)) (propext ⟨fun e => e.2.resolve_left hj, fun e => ⟨(h.whole.1.told j c e).2, .inr e⟩⟩)
theorem false_stated (h : Sworn.Kept C U.1 key (low g) s.1.1.1) {j} (hj : j ∉ C) {B : J.Board} (e : B.front.names = s.1.1.1.1.names) (c) :
    lawWith (inner U w Q key g) (stated (falsePorts B) B j c) (N, s, ()) = .pure (statedOf (low g) s.1 B.records j c, N, s, ()) := by
  rcases c with c | c
  · rw [stated, lawWith_seq, false_told U w Q key g N h hj, PMF.pure_bind, statedOf]
    split_ifs
    · rw [lawWith_map, false_statement U w Q key g N s e, PMF.pure_map]
    · rfl
  · rfl
omit [Fintype X.R.R₁] in
/-- A statement reads the named points alone. -/
theorem claimOf_congr (a : All X) {F F' : X.Front} (e : F.names = F'.names) (j) (c : J.Matter) : claimOf a F j c = claimOf a F' j c := by
  rcases c with ((_ | _) | _ | _) | _ <;> simp only [claimOf, Sworn.statementOf, Front.at', e]

end RobustTables.Passes.Onward
