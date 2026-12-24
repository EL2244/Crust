import RobustTables.Proof.Joined.Game.Tower
import RobustTables.Proof.Joined.Game.Below

/-! # The ports under fixed functions -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding law_byFun gives_fixed law_foldlM foldl_masks)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g g' : Fns J C}

/-! ## Honest parties -/
theorem true_extra (z : J.Extra C) : Gives (byFun g) (extra z) (g (.inr z)) := gives_fixed rfl
theorem true_more (k : Linked g g') {z : J.More C} (h : ∀ l e u, z ≠ .pad l e u) : Gives (byFun g) (extra (.inl z)) (more g' z) :=
  (true_extra (.inl z)).of_eq (k.rest z h)
theorem true_early (k : Linked g g') (z : X.Early) : Gives (byFun g) (Knit.routed (lift (early z))) (low g' (.inr (.inl z))) :=
  (gives_fixed (v := low g (.inr (.inl z))) rfl).of_eq (k.base _ (by rintro ⟨l, e | e⟩ <;> cases e))
theorem true_late (k : Linked g g') {z : X.Late} (h : ∀ l, z ≠ .known l) :
    Gives (byFun g) (Knit.routed (lift (lift (asked z)))) (latesOf (low g') (.inl z)) := by
  refine Gives.of_eq (v := low g (.inl (.inr (.inl z)))) ?_ (k.base _ ?_)
  · cases z with
    | known l => exact (h l rfl).elim
    | _ => exact gives_fixed rfl
  · rintro ⟨l, e | e⟩ <;> cases e
    exact h l rfl
theorem true_chain (k : Linked g g') (s : J.Inside C) (z : J.R.Extra C) : Gives (byFun g) ((truePorts w.1 w.2 key s).chain z) (some ((mid g').links z)) :=
  (gives_fixed (v := some ((mid g).links z)) rfl).of_eq (by rw [k.links])
theorem true_statement (k : Linked g g') (s : J.Inside C) (F j c) : Gives (byFun g)
    (Ledger.statement (truePorts w.1 w.2 key s).early (truePorts w.1 w.2 key s).late F j c) (Sworn.statementOf J.Y (low g') F j c) := by
  rcases c with (_ | _) | _ | _
  exacts [(true_early k _).map _, .pure _, (true_late k (z := .lanes ..) fun _ => nofun).map _, (true_late k (z := .weights _) fun _ => nofun).map _]
theorem true_stated (k : Linked g g') (s : J.Inside C) (K : Records J) (j c) :
    Gives (byFun g) (stated (truePorts w.1 w.2 key (wiped s)) (boardOf (wiped s) K) j c) (statedOf (low g') s K j c) := by
  rcases c with c | c
  · refine Gives.bind (v := Told s.1.1 j c) (by cases c <;> exact .pure _) ?_
    exact Gives.ite (fun _ => (true_statement k _ _ j c).map _) fun _ => .pure _
  · exact .pure _
/-- The old wires, under any host that gives these values. -/
theorem old_world {Y : X.Ledger} {σ : Type} {H : (z : Y.Oracle C) → σ → PMF (Ledger.Oracle.Val z × σ)} {a : All X} {t : PairKeys X}
    (base : ∀ z, ¬ IsPad z → Gives H (call (R := Ledger.Oracle.Val) (.inl z)) (a z)) (keys : Gives H (Ledger.extra (.inr ())) t) (s : X.State) (src side) :
    Gives H (Ledger.trueWorld key s src side) (Sworn.worldOf key a t s.1 s.2.2 src side) := fun u => by
  rw [Ledger.trueWorld, keys.seq, lawWith_seq, law_foldlM (F := Sworn.adding key a s.2.2), PMF.pure_bind,
    law_foldlM (F := fun W d => { W with masks := update W.masks d (latesOf a (.inr d)) }), foldl_masks]
  · have := Sworn.foldl_adding (key := key) a t s.1 s.2.2 src side src.items []
    refine congrArg (fun W => PMF.pure (W, u)) ?_
    simp only [Sworn.worldOf, List.not_mem_nil, if_false, List.append_nil, List.mem_reverse] at this ⊢
    erw [this]
    rfl
  · exact fun W d => (base (.inl (.inr (.inr d))) (by rintro ⟨l, e | e⟩ <;> cases e)).map _ u
  · rintro W (n | n | n)
    · exact (base (.inr (.inr n)) (by rintro ⟨l, e | e⟩ <;> cases e)).map _ u
    · exact (base (.inl (.inl (.inr (.kitKeys n)))) (by rintro ⟨l, e | e⟩ <;> cases e)).map _ u
    · exact (base (.inl (.inl (.inr (.coinKeys n)))) (by rintro ⟨l, e | e⟩ <;> cases e)).map _ u
theorem true_world (k : Linked g g') (s : J.Inside C) (src runs side) :
    Gives (byFun g) ((truePorts w.1 w.2 key (wiped s)).world src runs side) (worldOf w key (low g') (keysIn g') s src runs side) := by
  refine Gives.map (v := Sworn.worldOf key (low g') (keysIn g') s.1.1.1 s.1.1.2.2 src side) (fun u => ?_) _
  rw [lawWith_via]
  refine old_world (fun z h u => ?_) (fun u => ?_) (unsign s.1.1) src side u
  · rw [lawWith_call, ← k.base z h]; exact lawWith_call (byFun g) (.inl (.inl z)) u
  · rw [Ledger.extra, own, lawWith_call, ← k.keys]; exact true_extra (.inr ()) u

/-! ## The simulator -/
variable (U w Q key g) (N : Note J C) (s : J.Inside C)
theorem inner_call (x : J.R.Calls C) : lawWith (inner U w Q key g) (call (R := Inner.Val) (.inl x)) (N, s, ()) =
    (fixed (mid g) (below U w Q key x s)).map fun r => (r.1, N, r.2, ()) := by
  refine (lawWith_call (inner U w Q key g) (.inl x) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, law_byFun, Pairs.fixed_lift, PMF.map_comp]; rfl
theorem inner_play (x : X.Move ⊕ J.R.Turn C) : lawWith (inner U w Q key g) (play x) (N, s, ()) =
    (fixed (mid g) (below U w Q key (.inr x) s)).map fun r => (r.1, N, r.2, ()) := inner_call U w Q key g N s _
theorem inner_still {x : X.Move} {v} (e : Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1 = Firm.move C U.1 Q key x s.1.1)
    (h : fixed (low g) (Firm.move C U.1 Q key x s.1.1) = .pure (v, s.1.1)) :
    lawWith (inner U w Q key g) (play (.inl x)) (N, s, ()) = .pure (v, N, s, ()) := by rw [inner_play, below_plain U w Q key _ s e h, PMF.pure_map]
theorem inner_hash (z : Bytes) : lawWith (inner U w Q key g) (call (R := Inner.Val) (.inl (.inl z))) (N, s, ()) =
    .pure (low g (.inl (.inl (.inl z))), N, s, ()) := by rw [inner_call, below_hash, PMF.pure_map]; rfl
theorem inner_more (z : J.More C) : lawWith (inner U w Q key g) (own (V := Extra.Val) (.inl z)) (N, s, ()) = .pure (more g z, noted z (more g z) N, s, ()) := by
  refine (lawWith_call (inner U w Q key g) (.inr (.inl z)) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inl z) (), PMF.pure_map]; rfl
theorem inner_keys : lawWith (inner U w Q key g) (own (V := Extra.Val) (.inr ())) (N, s, ()) = .pure (keysIn g, N, s, ()) := by
  refine (lawWith_call (inner U w Q key g) (.inr (.inr ())) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inr ()) (), PMF.pure_map]; rfl
theorem false_early (z : X.Early) : lawWith (inner U w Q key g) (play (.inl (.ask z))) (N, s, ()) = .pure (low g (.inr (.inl z)), N, s, ()) :=
  inner_still U w Q key g N s rfl rfl
theorem false_late (z : X.Late) : lawWith (inner U w Q key g) (play (.inl (.late (.ask z)))) (N, s, ()) = .pure (latesOf (low g) (.inl z), N, s, ()) :=
  inner_still U w Q key g N s rfl rfl
theorem false_chain (B : J.Board) {z : J.R.Extra C} (h : ∀ b x, z = .inl (.name (b, x)) → s.1.2.1.offers b ≠ none) :
    lawWith (inner U w Q key g) ((falsePorts B).chain z) (N, s, ()) = .pure (some ((mid g).links z), N, s, ()) := by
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
variable {s}
theorem false_told (h : Sworn.Kept C U.1 key (low g) s.1.1) {j} (hj : j ∉ C) (B c) :
    lawWith (inner U w Q key g) ((falsePorts B).told j c) (N, s, ()) = .pure (Told s.1.1 j c, N, s, ()) := by
  obtain ⟨⟨⟨F₀, W, V⟩, T⟩, u⟩ := s
  rcases c with c | c
  · refine inner_still U w Q key g N _ (x := .judge j c) rfl ?_
    by_cases e : c ∈ F₀.told j
    · rw [Firm.move, fixed_map, (h.whole.2.told j c e).2]
      exact (PMF.pure_map _ _).trans (congrArg (fun x => PMF.pure (x, F₀, W, V)) (by simp [Told, e]))
    · obtain ⟨t, u⟩ : ∃ t, fixed (low g) (c.holds U.1 F₀ V j) = .pure t := by cases c <;> exact ⟨_, rfl⟩
      rw [Firm.move, fixed_map, u]
      exact (PMF.pure_map _ _).trans (congrArg (fun x => PMF.pure (x, F₀, W, V)) (by simp [Told, e, hj]))
  · refine inner_still U w Q key g N _ (x := .late (.judge j c)) rfl ?_
    show fixed _ ((fun r => (r.1, F₀, r.2)) <$> lift (step C U.1 Q key (.judge j c) (W, V))) = _
    rw [fixed_map, Pairs.fixed_rear, step, (After.gives_holds U.1 key _ _ _ W.desk V j c).law_map, PMF.pure_map, PMF.pure_map]
    refine congrArg (fun x => PMF.pure (x, F₀, W, V)) (propext ⟨fun e => e.2.resolve_left hj, fun e => ⟨(h.whole.1.told j c e).2, .inr e⟩⟩)
theorem false_stated (h : Sworn.Kept C U.1 key (low g) s.1.1) {j} (hj : j ∉ C) {B : J.Board} (e : B.front.names = s.1.1.1.names) (c) :
    lawWith (inner U w Q key g) (stated (falsePorts B) B j c) (N, s, ()) = .pure (statedOf (low g) s B.records j c, N, s, ()) := by
  rcases c with c | c
  · rw [stated, lawWith_seq, false_told U w Q key g N h hj, PMF.pure_bind, statedOf]
    split_ifs
    · rw [lawWith_map, false_statement U w Q key g N s e, PMF.pure_map]
    · rfl
  · rfl
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem fixed_sign (a : All X) (s : X.State) (j n l) :
    ∃ S, fixed a (Firm.move C U.1 Q key (.late (.sign j n l)) s) = .pure (Holding s j n l, s.1, { s.2.1 with signed := S }, s.2.2) := by
  obtain ⟨F, W, V⟩ := s
  show ∃ S, PMF.pure (_, F, _) = _
  simp only [Holding]
  cases W.answered j n with
  | none => exact ⟨W.signed, by simp⟩
  | some a =>
    simp only [Option.elim_some]
    split_ifs with e
    · exact ⟨_, congrArg (fun x => PMF.pure (x, F, _, V)) (eq_true ⟨a, rfl, e⟩).symm⟩
    · exact ⟨W.signed, congrArg (fun x => PMF.pure (x, F, W, V)) (eq_false fun ⟨b, u, w⟩ => e (Option.some.inj u ▸ w)).symm⟩

/-! ## Records -/
/-- The records after a step, under a host that answers the chain by `c`. -/
theorem law_recorded {Z σ : Type} {V : Z → Type} {H : (z : Z) → σ → PMF (V z × σ)} {E : Ports J C Z V} {c : Links J C} {u : σ} (B : J.Board) (x : J.R.Turn C)
    (r : x.Reply) (step : ∀ n d y, lawWith H (E.chain (.inl (.step n d y))) u = .pure (some (c (.inl (.step n d y))), u))
    (name : ∀ j b y, x = .start j b y → ¬ HEq r (none : Option J.R.Msg) → lawWith H (E.chain (.inl (.name (b, y)))) u = .pure (some (c (.inl (.name (b, y)))), u)) :
    lawWith H (Knit.recorded E B x r) u = .pure (recordOf c B.records x r, u) := by
  cases x with
  | start j b y =>
    cases r with
    | none => rfl
    | some m => simp only [Knit.recorded, recordOf]; rw [lawWith_map, name j b y rfl (by simp), PMF.pure_map]; rfl
  | reply j b y =>
    cases r with
    | none => rfl
    | some m =>
      simp only [Knit.recorded, recordOf]
      cases B.records j b with
      | none => rfl
      | some t => simp only [Option.elim_some]; rw [lawWith_map, step, PMF.pure_map]; rfl
  | root j b y => cases r <;> rfl
  | _ => rfl

end RobustTables.Knitting
