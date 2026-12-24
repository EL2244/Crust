import RobustTables.Proof.Joined.Whole.Tower
import RobustTables.Proof.Joined.Whole.Below

/-! # The ports under fixed functions -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
open RobustTables.Knitting (answered proved answered_first proved_proved)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn (law_byFun gives_fixed law_foldlM foldl_masks)
variable {Z : Setup E J} {g g' : Fns E J}

/-! ## Honest parties -/
/-- The ports of honest parties. -/
abbrev honest (Z : Setup E J) (s : Inside E J.toJoint) (L : Book' C C' J) := truePorts Z.X Z.key Z.w Z.t s L
theorem true_extra (z : Added J C) : Gives (byFun g) (extra z) (g (.inr z)) := gives_fixed rfl
theorem true_more (k : Linked g g') {z : More J C} (h : ∀ l e u, z ≠ .pad l e u) : Gives (byFun g) (extra (.inl z)) (more g' z) :=
  (true_extra (.inl z)).of_eq (k.rest z h)
theorem true_early (k : Linked g g') (z : Y.firm.Early) : Gives (byFun g) (holder (early z)) ((mid g').low (.inr (.inl z))) :=
  (gives_fixed (v := (mid g).low (.inr (.inl z))) rfl).of_eq (k.base _ (by rintro ⟨l, e | e⟩ <;> cases e))
theorem true_late (k : Linked g g') {z : Y.firm.Late} (h : ∀ l, z ≠ .known l) : Gives (byFun g) (holder (lift (asked z))) (latesOf (mid g').low (.inl z)) := by
  refine Gives.of_eq (v := (mid g).low (.inl (.inr (.inl z)))) ?_ (k.base _ ?_)
  · cases z with
    | known l => exact (h l rfl).elim
    | _ => exact gives_fixed rfl
  · rintro ⟨l, e | e⟩ <;> cases e
    exact h l rfl
theorem true_keys (k : Linked g g') (n : Name) : Gives (byFun g) (holder (keysOf n)) ((mid g').low (.inr (.inr n))) :=
  (gives_fixed (v := (mid g).low (.inr (.inr n))) rfl).of_eq (k.base _ (by rintro ⟨l, e | e⟩ <;> cases e))
theorem true_masks (k : Linked g g') (d : Y.firm.Dispute) : Gives (byFun g) (holder (lift (masksOf d))) (latesOf (mid g').low (.inr d)) :=
  (gives_fixed (v := (mid g).low (.inl (.inr (.inr d)))) rfl).of_eq (k.base _ (by rintro ⟨l, e | e⟩ <;> cases e))
theorem true_hidden (k : Linked g g') (n : Name) : Gives (byFun g) (routed (.inr n)) ((mid g').hidden n) :=
  (gives_fixed (v := (mid g).hidden n) rfl).of_eq (congrFun k.hidden n)
theorem true_chain (k : Linked g g') (s L) (z : J.R.Extra C) : Gives (byFun g) ((honest Z s L).chain z) (some ((mid g').links z)) :=
  (gives_fixed (v := some ((mid g).links z)) rfl).of_eq (by rw [k.links])
theorem true_statement (k : Linked g g') (s L G j c) : Gives (byFun g)
    (Ledger.statement (honest Z s L).early (honest Z s L).late G j c) (Sworn.statementOf J.Y (mid g').low G j c) := by
  rcases c with (_ | _) | _ | _
  exacts [(true_early k _).map _, .pure _, (true_late k (z := .lanes ..) fun _ => nofun).map _, (true_late k (z := .weights _) fun _ => nofun).map _]
theorem true_stated (k : Linked g g') (s : Inside E J.toJoint) (L j c) : Gives (byFun g) (stated (honest Z (wiped s) L) L j c) (statedOf (mid g') s L j c) := by
  rcases c with c | c
  · refine Gives.bind (v := Sent' s j c) (by cases c <;> exact .pure _) ?_
    exact Gives.ite (fun _ => (true_statement k _ _ _ j c).map _) fun _ => .pure _
  · exact .pure _
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem foldl_keys {β γ : Type} (k : Name → Y.firm.Keys) (r : Name → β) (l : List (Name × γ)) (W : Y.firm.World) (u : Name → β) :
    l.foldl (fun (y : Y.firm.World × (Name → β)) n => ({ y.1 with keys := update y.1.keys n.1 (k n.1) }, update y.2 n.1 (r n.1))) (W, u) =
      ({ W with keys := fun n => if n ∈ l.map (·.1) then k n else W.keys n }, fun n => if n ∈ l.map (·.1) then r n else u n) := by
  induction l generalizing W u with
  | nil => simp
  | cons n l ih =>
    rw [List.foldl_cons, ih]
    have e {δ : Type} (f v : Name → δ) : (fun m => if m ∈ l.map (·.1) then f m else update v n.1 (f n.1) m) = fun m => if m ∈ (n :: l).map (·.1) then f m else v m := by
      funext m
      by_cases a : m ∈ l.map (·.1)
      · rw [if_pos a, if_pos (show m ∈ (n :: l).map (·.1) from List.mem_cons_of_mem _ a)]
      · by_cases c : m = n.1
        · subst c; rw [if_neg a, update_self, if_pos (show n.1 ∈ (n :: l).map (·.1) from List.mem_cons_self)]
        · rw [if_neg a, update_of_ne c, if_neg fun z : m ∈ (n :: l).map (·.1) => (List.mem_cons.1 z).elim c a]
    exact Prod.ext (congrArg (fun x => ({ W with keys := x } : Y.firm.World)) (e k W.keys)) (e r u)
theorem true_world (k : Linked g g') (s : Inside E J.toJoint) (L src side) :
    Gives (byFun g) ((honest Z (wiped s) L).world src side) (worldOf Z (mid g') (keysIn g') s L src side) := fun u => by
  simp only [truePorts, trueWorld]
  rw [((true_extra (.inr ())).of_eq k.keys).seq, lawWith_seq, law_foldlM (F := fun y n => ({ y.1 with keys := update y.1.keys n.1 ((mid g').low (.inr (.inr n.1))) },
      update y.2 n.1 (pieceOf (mid g') L n.1))), PMF.pure_bind, foldl_keys (fun n => (mid g').low (.inr (.inr n))) (pieceOf (mid g') L), lawWith_seq,
    law_foldlM (F := fun W d => { W with masks := update W.masks d (latesOf (mid g').low (.inr d)) }), foldl_masks, PMF.pure_bind]
  · rfl
  · exact fun W d => (true_masks k d).map _ u
  · intro y n
    rw [(true_keys k n.1).seq, (true_hidden k n.1).seq]; rfl

/-! ## The simulator -/
variable (Z g) (N : Note C J) (s : Inside E J.toJoint)
theorem inner_play (x : Chain.Act E J.R) : lawWith (inner Z g) (play x) (N, s, ()) = (acted Z (mid g) x s).map fun r => (r.1, N, r.2, ()) := by
  refine (lawWith_call (inner Z g) (.inl (.inr x)) _).trans ?_
  rw [← hosted]
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, law_byFun, Pairs.fixed_lift, PMF.map_comp]; rfl
theorem inner_hash (z : Bytes) : lawWith (inner Z g) (call (R := Lower.Val) (.inl (.inl z))) (N, s, ()) = .pure (g (atH z), N, s, ()) := by
  refine (lawWith_call (inner Z g) (.inl (.inl z)) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, PMF.map_comp]; exact PMF.pure_map _ _
theorem inner_more (z : More J C) : lawWith (inner Z g) (own (V := Added.Val) (.inl z)) (N, s, ()) = .pure (more g z, noted z (more g z) N, s, ()) := by
  refine (lawWith_call (inner Z g) (.inr (.inl z)) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inl z) (), PMF.pure_map]; rfl
theorem inner_keys : lawWith (inner Z g) (own (V := Added.Val) (.inr ())) (N, s, ()) = .pure (keysIn g, N, s, ()) := by
  refine (lawWith_call (inner Z g) (.inr (.inr ())) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inr ()) (), PMF.pure_map]; rfl
theorem false_told (L j c) : lawWith (inner Z g) ((falsePorts L).told j c) (N, s, ()) = .pure (Sent' s j c, N, s, ()) :=
  (inner_play Z g N s _).trans (by rw [acted_told, PMF.pure_map])
theorem false_chain (L) {z : J.R.Extra C} (h : ∀ b x, z = .inl (.name (b, x)) → s.1.1.track.offers b ≠ none) :
    lawWith (inner Z g) ((falsePorts L).chain z) (N, s, ()) = .pure (some ((mid g).links z), N, s, ()) := by
  refine (inner_play Z g N s _).trans ?_
  rw [acted_ask, if_neg fun ⟨b, x, e, f⟩ => h b x e f, PMF.pure_map]
variable {s} {L : Book' C C' J}
/-- A move after the message that gives a value and changes the record of ideal signatures alone. -/
theorem acted_late (h : Ties s.1.1 L) (a : Under E J) {x : Y.firm.Step} (hx : Stays (X := Y.firm) (.late x)) (who : actor x = none) (quiet : ∀ y n, x ≠ .call y n) {v S}
    (e : ∀ V, fixed a.low (lift (step C ∅ Z.N (Z.key.1, 0) x (s.1.1.home.held, V))) = .pure (v, { s.1.1.home.held with signed := S }, V)) :
    acted Z a (.batch (.move (.late x))) s = .pure (some v, (({ s.1.1 with home := { s.1.1.home with held := { s.1.1.home.held with signed := S } } }, s.1.2), s.2)) := by
  obtain ⟨⟨⟨H, T, said, split⟩, u⟩, n⟩ := s
  have named : H.held.desk.named = fun _ => none := h.named
  have same : ({ H.held with desk := { H.held.desk with named := fun _ => none } } : Y.firm.Held) = H.held := by rw [← named]
  have note : H.front.note ∅ (.late x) = H.front := by
    cases x with
    | call y n => exact (quiet y n rfl).elim
    | _ => rfl
  rw [acted_batch Z a (by exact id), turned, turn, if_pos hx, Batch.moved, lawWith_map, engine_stepped, who]
  simp only [Option.map_none, Option.toFinset_none, same, e, PMF.pure_map, note]
  rw [← named]
  rfl
theorem false_late (h : Ties s.1.1 L) (z : Y.firm.Late) (no) :
    lawWith (inner Z g) (asking (.late (.ask z)) no) (N, s, ()) = .pure (latesOf (mid g).low (.inl z), N, s, ()) := by
  rw [asking, lawWith_map, inner_play, acted_late Z h (mid g) (x := .ask z) trivial rfl nofun (S := s.1.1.home.held.signed) fun _ => rfl, PMF.pure_map, PMF.pure_map]
  rfl
theorem false_masks (h : Ties s.1.1 L) (d : Y.firm.Dispute) : lawWith (inner Z g) (asking (.late (.masks d)) 0) (N, s, ()) =
    .pure (fun e => if Meets C e then latesOf (mid g).low (.inr d) e else 0, N, s, ()) := by
  rw [asking, lawWith_map, inner_play, acted_late Z h (mid g) (x := .masks d) trivial rfl nofun (S := s.1.1.home.held.signed) fun _ => rfl, PMF.pure_map, PMF.pure_map]
  rfl
theorem false_early (h : Ties s.1.1 L) (z : Y.firm.Early) (no) :
    lawWith (inner Z g) (asking (.ask z) no) (N, s, ()) = .pure ((mid g).low (.inr (.inl z)), N, s, ()) := by
  rw [asking, lawWith_map, inner_play, acted_batch Z _ (by exact id), turned, turn, if_pos (show Stays (X := Y.firm) (.ask z) from trivial), Batch.moved, h.set,
    Option.elim_none, lawWith_map, engine_party]
  simp only [PMF.map_comp]
  exact PMF.pure_map _ _
theorem false_statement (h : Ties s.1.1 L) (G j c) : lawWith (inner Z g)
    (Ledger.statement (falsePorts L).early (falsePorts L).late G j c) (N, s, ()) = .pure (Sworn.statementOf J.Y (mid g).low G j c, N, s, ()) := by
  rcases c with (_ | _) | _ | _
  on_goal 2 => rfl
  all_goals simp only [Ledger.statement, falsePorts, lawWith_map, Sworn.statementOf]
  · erw [false_early Z g N h]; exact PMF.pure_map _ _
  · erw [false_late Z g N h]; exact PMF.pure_map _ _
  · erw [false_late Z g N h]; exact PMF.pure_map _ _
theorem false_stated (h : Ties s.1.1 L) (j c) : lawWith (inner Z g) (stated (falsePorts L) L j c) (N, s, ()) = .pure (statedOf (mid g) s L j c, N, s, ()) := by
  rcases c with c | c
  · rw [stated, lawWith_seq, false_told, PMF.pure_bind, statedOf]
    split_ifs
    · rw [lawWith_map, false_statement Z g N h, PMF.pure_map]
    · rfl
  · rfl
theorem false_read (h : Ties s.1.1 L) (fix : L.fixed ≠ none) (key : L.dealt ≠ none) (rid) {S : Finset p.Party} (hS : p.T ≤ #S) :
    lawWith (inner Z g) (play (.batch (.read rid S))) (N, s, ()) = .pure (some (Z.υ rid S), N, s, ()) := by
  have c : s.1.1.home.fixed.isSome ∧ s.1.1.home.held.desk.book.key ≠ none ∧ p.T ≤ #S :=
    ⟨by rw [h.fixed, Option.isSome_map]; exact Option.isSome_iff_ne_none.2 fix, mt h.dealt.2 key, hS⟩
  rw [inner_play, acted_batch Z _ (by exact id), turned, turn, if_pos c, lawWith_pure, PMF.pure_map, PMF.pure_map]
  rfl
theorem false_world (h : Ties s.1.1 L) {src : Sources Y} (fits : ∀ d ∈ src.batches, L.fixed ≠ none ∧ L.dealt ≠ none ∧ p.T ≤ #d.order.crew) (side) :
    lawWith (inner Z g) ((falsePorts L).world src side) (N, s, ()) = .pure (falseOf Z (mid g) (keysIn g) L src side, N, s, ()) := by
  have reads (l : List (Told F)) (hl : ∀ d ∈ l, d ∈ src.batches) {β : Type} (f : Told F → Option F.Rounds → β) :
      lawWith (inner Z g) (l.mapM fun d => f d <$> play (.batch (.read d.rid d.order.crew))) (N, s, ()) =
        .pure (l.map fun d => f d (some (Z.υ d.rid d.order.crew)), N, s, ()) := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      obtain ⟨x, y, z⟩ := fits d (hl d List.mem_cons_self)
      rw [List.mapM_cons, lawWith_seq, lawWith_map, false_read Z g N h x y _ z, PMF.pure_map, PMF.pure_bind, lawWith_seq,
        ih fun d m => hl d (List.mem_cons_of_mem _ m), PMF.pure_bind]
      rfl
  simp only [falsePorts]
  rw [lawWith_seq, inner_keys, PMF.pure_bind, lawWith_seq,
    law_foldlM (F := fun W d => { W with masks := update W.masks d fun e => if Meets C e then latesOf (mid g).low (.inr d) e else 0 }), foldl_masks, PMF.pure_bind,
    lawWith_seq, reads _ fun _ => id, PMF.pure_bind]
  · rfl
  · intro W d
    rw [lawWith_map, false_masks Z g N h, PMF.pure_map]
theorem fits_of {src : Sources Y} (h : L.Stands Z.many src) : ∀ d ∈ src.batches, L.fixed ≠ none ∧ L.dealt ≠ none ∧ p.T ≤ #d.order.crew :=
  fun d m => ⟨h.2.1, h.1, (h.2.2.2.1 d m).2.1⟩
/-- The test on a held list changes the record of ideal signatures alone. -/
theorem acted_sign (h : Ties s.1.1 L) (a : Under E J) (j n l) : ∃ S, acted Z a (.batch (.move (.late (.sign j n l)))) s =
    .pure (some (Holding s j n l), (({ s.1.1 with home := { s.1.1.home with held := { s.1.1.home.held with signed := S } } }, s.1.2), s.2)) := by
  suffices ∃ S, ∀ V, fixed a.low (lift (step C ∅ Z.N (Z.key.1, 0) (.sign j n l) (s.1.1.home.held, V))) =
      .pure (Holding s j n l, { s.1.1.home.held with signed := S }, V) from
    let ⟨S, e⟩ := this; ⟨S, acted_late Z h a (x := .sign j n l) trivial rfl nofun e⟩
  simp only [Holding]
  generalize s.1.1.home.held = W
  show ∃ S, ∀ V, PMF.pure ((W.answered j n).elim _ _) = _
  cases W.answered j n with
  | none => exact ⟨W.signed, fun V => by simp⟩
  | some y =>
    simp only [Option.elim_some]
    split_ifs with e
    · exact ⟨_, fun V => congrArg (fun x => PMF.pure (x, _, V)) (eq_true ⟨y, rfl, e⟩).symm⟩
    · exact ⟨W.signed, fun V => congrArg (fun x => PMF.pure (x, W, V)) (eq_false fun ⟨b, u, w⟩ => e (Option.some.inj u ▸ w)).symm⟩

/-! ## Records -/
/-- The records after a step, under a host that answers the chain by c. -/
theorem law_recorded {Q σ : Type} {V : Q → Type} {H : (z : Q) → σ → PMF (V z × σ)} {P : Ports J C Q V} {c : Links J.toJoint C} {u : σ} (L : Book' C C' J) (x : J.R.Turn C)
    (r : x.Reply) (step : ∀ n d y, lawWith H (P.chain (.inl (.step n d y))) u = .pure (some (c (.inl (.step n d y))), u))
    (name : ∀ j b y, x = .start j b y → ¬ HEq r (none : Option J.R.Msg) → lawWith H (P.chain (.inl (.name (b, y)))) u = .pure (some (c (.inl (.name (b, y)))), u)) :
    lawWith H (recorded P L x r) u = .pure (recordOf c L.records x r, u) := by
  cases x with
  | start j b y =>
    cases r with
    | none => rfl
    | some m => simp only [recorded, recordOf]; rw [lawWith_map, name j b y rfl (by simp), PMF.pure_map]; rfl
  | reply j b y =>
    cases r with
    | none => rfl
    | some m =>
      simp only [recorded, recordOf]
      cases L.records j b with
      | none => rfl
      | some t => simp only [Option.elim_some]; rw [lawWith_map, step, PMF.pure_map]; rfl
  | root j b y => cases r <;> rfl
  | _ => rfl

end RobustTables.Whole.Knit.Hop
