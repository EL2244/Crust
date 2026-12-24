import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Sworn.Ports

/-! # One move of the game below, under fixed functions -/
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
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
variable (Z : Setup E J) (a : Under E J) {α : Type}

theorem law_first {Q V σ α : Type} {A : Q → Type} {B : V → Type} (h : (x : Q ⊕ V) → σ → PMF (Two A B x × σ)) (x : Prog Q A α) (s : σ) :
    lawWith h (lift x) s = lawWith (fun z => h (.inl z)) x s := by
  rw [lift, lawWith_via]; congr 1; funext z t; exact lawWith_call ..
/-- Code whose calls the host answers by a function, with no change of state. -/
theorem law_fixed {Q V σ α : Type} {A : Q → Type} {B : V → Type} {H : (x : V) → σ → PMF (B x × σ)} {k : (x : Q) → Prog V B (A x)} {g : (x : Q) → A x} {s : σ}
    (h : ∀ z, lawWith H (k z) s = .pure (g z, s)) (x : Prog Q A α) : lawWith H (x.via k) s = (fixed g x).map (·, s) := by
  induction x with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l f ih => simp only [Prog.via, lawWith, fixed, PMF.map_bind]; exact congrArg l.bind (funext ih)
  | ask z f ih => exact (lawWith_seq ..).trans (by rw [h, PMF.pure_bind]; exact ih _)
/-- The code of a move is the move on the host. -/
theorem hosted (x : Chain.Act E J.R) (s : Inside E J.toJoint) : fixed a (below Z x s) = acted Z a x s := by
  have e : under (fun z e => fixed a (batches Z z e)) (tools Z) = hall Z a := by
    funext z u
    rcases z with (((c | y) | z) | z) | c | y
    · simp only [under, tools, lawWith_map, lawWith_call, PMF.map_comp, batches, hall, engine, Pairs.fixed_lift]; rfl
    · simp only [under, tools, lawWith_map, lawWith_call, PMF.map_comp, hall, engine]; rfl
    · simp only [under, tools, lawWith_map, lawWith_call, PMF.map_comp, hall, engine]; rfl
    · simp only [under, tools, lawWith_map, lawWith_call, PMF.map_comp, hall]; exact PMF.pure_map _ _
    · exact PMF.pure_map _ _
    · simp only [under, tools, Course.trueTools, hall]
      rw [law_fixed (g := fun z => a.links (.inr z)) fun z => lawWith_call .., PMF.map_comp]; rfl
  rw [below, fixed_map, Pairs.fixed_serve, lawWith_serve, acted, ← e, PMF.map_comp]; rfl
/-- Code of the holders runs on the parties of batches, and leaves the seats. -/
theorem hall_below (x : Batch.Code Y (Peeks E) Peeks.Val α) (u : Seats J.toJoint C) (e : Eng E) :
    lawWith (hall Z a) (Chain.below x) (u, e) = (lawWith (engine Z a) x e).map fun r => (r.1, u, r.2) := by
  rw [Chain.below, law_first, law_first]
  exact (lawWith_abs (h := engine Z a) (fun e => (u, e)) (fun z e => rfl) x e).symm
theorem engine_party (x : Y.firm.Whole α) (e : Eng E) : lawWith (engine Z a) (party x) e = (fixed a.low x).map (·, e) :=
  law_fixed (fun _ => lawWith_call ..) x
theorem engine_hidden (n : Name) (e : Eng E) : lawWith (engine Z a) (own (V := Inner.Val) (.inr n)) e = .pure (a.hidden n, e) := lawWith_call ..
theorem engine_ask (c : E.Call) (e : Eng E) : lawWith (engine Z a) (lift ((ports E).ask c)) e = fixed a.hashes (Leaves.parties E Z.X.profile c e) := by
  rw [law_first, ports, law_first]; exact lawWith_call ..
theorem engine_peek (j n) (e : Eng E) : lawWith (engine Z a) (lift ((ports E).peek j n)) e = .pure (peek e j n, e) := by
  rw [law_first]; exact lawWith_call ..
/-- The result of a run is read, and nothing changes. -/
theorem engine_result (j n) (e : Eng E) : lawWith (engine Z a) (lift ((ports E).ask (.inr (.result j n)))) e = .pure (.result (e.2.out j n), e) := by
  rw [engine_ask]; rfl
theorem engine_pieces (s : Home Y) (b : Name) (e : Eng E) : lawWith (engine Z a) (Chain.pieces C' s b) e =
    .pure (fun n => if n ∈ Y.firm.attempts b then update ((s.fixed.getD 0).1 n) C' (a.hidden n) else 0, e) := by
  have fold (l : List Name) (r : Name → Sets p.Party p.f → Fin 256 → Short) : lawWith (engine Z a) (l.foldlM (fun r n =>
      (fun h => update r n (update ((s.fixed.getD 0).1 n) C' h)) <$> own (V := Inner.Val) (.inr n)) r) e =
      .pure (fun n => if n ∈ l then update ((s.fixed.getD 0).1 n) C' (a.hidden n) else r n, e) := by
    induction l generalizing r with
    | nil => simp only [List.foldlM_nil, lawWith_pure, List.not_mem_nil, if_false]
    | cons n l ih =>
      rw [List.foldlM_cons, lawWith_seq, lawWith_map, engine_hidden, PMF.pure_map, PMF.pure_bind, ih]
      refine congrArg (fun z => PMF.pure (z, e)) (funext fun n' => ?_)
      dsimp only
      by_cases h : n' ∈ l
      · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
      · by_cases d : n' = n
        · subst d; rw [if_neg h, update_self, if_pos List.mem_cons_self]
        · rw [if_neg h, update_of_ne d, if_neg fun m => (List.mem_cons.1 m).elim d h]
  exact fold _ 0
theorem hall_extra (z : J.R.Extra C) : Gives (hall Z a) (Course.extra z) (a.links z) := fun u => lawWith_call (hall Z a) (.inl (.inr z)) u
theorem hall_send (c : (J.R.words C).Send) : Gives (hall Z a) (Course.tool (.inl c)) (Wording.real Z.w c) := fun u => lawWith_call (hall Z a) (.inr (.inl c)) u

/-- A move on batches. -/
def turned (x : Batch.Turn Y E) (s : Home Y) (e : Eng E) : PMF ((x.Reply × Home Y) × Eng E) := lawWith (engine Z a) (turn Z.X Z.N false (ports E) Z.key Z.υ x s) e
/-- The state after it. -/
abbrev onto (s : Inside E J.toJoint) (h : Home Y) (said : p.Party → Set Y.firm.Fore) (e : Eng E) : Inside E J.toJoint := (({ s.1.1 with home := h, said := said }, s.1.2), e)
/-- The two moves that the run replaces. -/
def Dropped : Batch.Turn Y E → Prop | .cover _ | .move (.pass ..) => True | _ => False
theorem acted_batch {x : Batch.Turn Y E} (h : ¬ Dropped x) (s : Inside E J.toJoint) : acted Z a (.batch x) s =
    (turned Z a x s.1.1.home s.2).map fun r => (r.1.1, onto s r.1.2 (Chain.telling s.1.1.home.front s.1.1.said x r.1.1) r.2) := by
  have e : Chain.act Z.X Z.N false (ports E) Z.code Z.key Z.υ (.batch x) s.1.1 =
      (fun r => (r.1, { s.1.1 with home := r.2, said := Chain.telling s.1.1.home.front s.1.1.said x r.1 })) <$>
        Chain.below (turn Z.X Z.N false (ports E) Z.key Z.υ x s.1.1.home) := by
    cases x with
    | cover n => exact (h trivial).elim
    | move y => cases y <;> first | exact (h trivial).elim | rfl
    | _ => rfl
  rw [acted, e, lawWith_map, hall_below, PMF.map_comp, PMF.map_comp]; rfl
theorem acted_cover (n) (s : Inside E J.toJoint) : acted Z a (.batch (.cover n)) s = .pure (none, s) := PMF.pure_map _ _
theorem acted_pass (j b K) (s : Inside E J.toJoint) : acted Z a (.batch (.move (.pass j b K))) s = .pure (none, s) := PMF.pure_map _ _
theorem acted_told (j c) (s : Inside E J.toJoint) : acted Z a (.told j c) s = .pure (Sent' s j c, s) := PMF.pure_map _ _
/-- A move after the message reads the functions of the holders alone. -/
theorem engine_stepped (x : Y.firm.Step) (s : Home Y) (e : Eng E) : lawWith (engine Z a) (stepped (C := C) Z.N Z.key x s) e =
    (fixed a.low (lift (step C (actor x).toFinset Z.N (Z.key.1, 0) x
      ({ s.held with desk := { s.held.desk with named := fun y => (actor x).map (s.mine · y) } }, { shifts := s.shifts })))).map fun r =>
      ((r.1, { s with held := { r.2.1 with desk := { r.2.1.desk with named := fun _ => none } }, shifts := r.2.2.shifts }), e) := by
  rw [stepped, lawWith_map, engine_party, PMF.map_comp]; rfl
/-- A step of a run. It gives the reply, the views, the pass, the seats and the parties of batches. -/
def ran (x : J.R.Turn C) (s : Inside E J.toJoint) : PMF ((x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight)) × Seats J.toJoint C × Eng E) :=
  lawWith (hall Z a) (Chain.running (ports E) Z.code Z.key s.1.1.home s.1.1.track x) (s.1.2, s.2)
/-- The memory after a pass of j on the view u. -/
def passedHome (s : Home Y) (j : p.Party) (b : Name) (u : J.R.Sight) : Home Y := { s with
  front := s.front.note ∅ (.pass j b u.first.2)
  mine := update s.mine j fun
    | some (.attempt n) => if n ∈ Y.firm.attempts b then
        { s.mine j (some (.attempt n)) with second := fun c _ => lifted (update ((s.fixed.getD 0).1 n) C' (a.hidden n)) (u.first.1 n) c j }
      else s.mine j (some (.attempt n))
    | y => s.mine j y }
/-- The holders after a step of a run. -/
def passed (s : Chain.Hall J.R) (T : J.R.Track) : Option (p.Party × Name × J.R.Sight) → Chain.Hall J.R
  | none => { s with track := T }
  | some y => { s with home := passedHome a s.home y.1 y.2.1 y.2.2, track := T, split := s.split ∨ ∃ K ∈ s.home.front.chosen y.2.1, K ≠ y.2.2.first.2 }
theorem acted_run (x : J.R.Turn C) (s : Inside E J.toJoint) : acted Z a (.run x) s = (ran Z a x s).map fun r => (r.1.1, (passed a s.1.1 r.1.2.1 r.1.2.2, r.2.1), r.2.2) := by
  rw [acted, Chain.act, lawWith_seq, PMF.map_bind, ran, ← PMF.bind_pure_comp]
  refine congrArg _ (funext ?_)
  rintro ⟨⟨r, T, _ | y⟩, u, e⟩
  · exact PMF.pure_map _ _
  simp only [Option.elim_some, Chain.passing]
  rw [lawWith_map, hall_below, lawWith_map, engine_pieces, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  refine congrArg (fun h : Home Y => PMF.pure (r, (({ s.1.1 with
    home := h, track := T, split := s.1.1.split ∨ ∃ K ∈ s.1.1.home.front.chosen y.2.1, K ≠ y.2.2.first.2 } : Chain.Hall J.R), u), e)) ?_
  unfold passedHome
  dsimp only
  congr 2
  funext z
  rcases z with _ | n | _ | _ <;> try rfl
  dsimp only
  split_ifs <;> rfl
theorem acted_ask (z : J.R.Extra C) (s : Inside E J.toJoint) : acted Z a (.run (.ask z)) s =
    .pure (if ∃ b x, z = .inl (.name (b, x)) ∧ s.1.1.track.offers b = none then none else some (a.links z), s) := by
  rw [acted_run, ran]
  simp only [Chain.running]
  split_ifs
  · exact PMF.pure_map _ _
  · rw [((hall_extra Z a z).map some).law_map]; exact PMF.pure_map _ _
/-- A step on a batch is refused, or runs on the own points of a party that is ready. -/
theorem hall_onOwn (s : Home Y) (T : J.R.Track) (j b) (no : α) (f : J.R.Ground → Chain.Over J.R C (Peeks E) Peeks.Val α) (u : Seats J.toJoint C × Eng E) :
    lawWith (hall Z a) (Chain.onOwn (C' := C') Z.key s T j b no f) u = match T.known, T.offers b with
      | some k, some o => if Chain.Runs s j b then lawWith (hall Z a) (f (Chain.ground C' Z.key k o
          (Chain.readPieces s j fun n => if n ∈ Y.firm.attempts b then update ((s.fixed.getD 0).1 n) C' (a.hidden n) else 0) (Chain.readPoints s j) j)) u
        else .pure (no, u)
      | _, _ => .pure (no, u) := by
  unfold Chain.onOwn
  split
  · rename_i k o c d
    simp only [c, d]
    split_ifs
    · rw [lawWith_seq, hall_below, engine_pieces, PMF.pure_map, PMF.pure_bind]
    · rfl
  · rename_i h
    split
    · rename_i k o c d; exact (h k o c d).elim
    · rfl
/-- The pieces and keys that the holders read are those of the public record. -/
theorem Ties.pieces {s : Chain.Hall J.R} {L : Book' C C' J} (h : Ties s L) (n) : update ((s.home.fixed.getD 0).1 n) C' (a.hidden n) = pieceOf a L n := by
  rw [pieceOf, h.fixed]; cases L.fixed <;> rfl
theorem Ties.keys {s : Chain.Hall J.R} {L : Book' C C' J} (h : Ties s L) (n j) : s.home.keyPoints (C' := C') n (a.low (.inr (.inr n))) j = keysAt a L n j := by
  rw [keysAt, Home.keyPoints, h.fixed]; cases L.fixed <;> rfl

end RobustTables.Whole.Knit.Hop
