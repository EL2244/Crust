import RobustTables.Proof.Joined.Whole.BlindWipe
import RobustTables.Proof.Joined.Whole.Natural
import RobustTables.Proof.Sworn.Blind

/-! # Moves that are passed on read pads in one way -/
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
open RobustTables.Sworn.Blinding (Even fixed_fold even_early even_keys even_late)
namespace Blinding

/-! ## The functions that the routed code reads -/
def routes (g : Fns E J) : Under E J
  | .inl (.inr (.inl (.inl (.inl (.inr (.pads l)))))) => fun e => more g (.pad l e (keysIn g e))
  | .inl (.inr (.inl (.inl (.inr (.inl (.known l)))))) => fun e => more g (.pad l e (keysIn g e))
  | z => mid g z
theorem fixed_keyed (g : Fns E J) (l : Label p) : fixed g (keyed l) = .pure fun e => more g (.pad l e (keysIn g e)) := by
  rw [keyed, Pairs.fixed_seq (a := keysIn g) rfl]
  refine (fixed_fold g (f := fun e => extra (.inl (.pad l e (keysIn g e)))) (fun _ => rfl) _ _).trans (congrArg PMF.pure (funext fun e => ?_))
  exact if_pos (by simp)
theorem fixed_routed (g : Fns E J) (z : Inner Y) : fixed g (routed z) = .pure ((routes g).inner z) := by
  rcases z with (((z | z | l | z | z) | (z | z | z | l) | z) | z) | z
  case inl.inl.inl.inr.pads => exact fixed_keyed g l
  case inl.inl.inr.inl.known => exact fixed_keyed g l
  all_goals rfl
theorem routes_base (g : Fns E J) (z) (hz : ¬ IsPad z) : (routes g).low z = (mid g).low z := by
  rcases z with ((z | z | l | z | z) | (z | z | z | l) | z) | z
  case inl.inl.inr.pads => exact (hz ⟨l, .inl rfl⟩).elim
  case inl.inr.inl.known => exact (hz ⟨l, .inr rfl⟩).elim
  all_goals rfl
theorem routes_pad {g g' : Fns E J} (h : Linked g g') (l : Label p) :
    After.pad C (wiresOf (routes g).low) (latesOf (routes g).low) l = After.pad C (wiresOf (mid g').low) (latesOf (mid g').low) l := funext fun e => by
  refine (ite_self (more g (.pad l e (keysIn g e)))).trans ?_
  rw [h.pad, if_pos (congrFun h.keys e)]
variable (Z : Setup E J)
/-- A move of the real game is the move below, on these functions. -/
theorem inside_eq (g : Fns E J) (x : Chain.Act E J.R) (s : Inside E J.toJoint) : fixed g (inside Z.X Z.N Z.code Z.key Z.υ Z.w Z.t x s) = acted Z (routes g) x s := by
  rw [inside, fixed_map, Pairs.fixed_serve, lawWith_serve, acted, PMF.map_comp]
  refine congrArg₂ PMF.map rfl (congrArg (lawWith · _ _) ?_)
  funext z u
  rcases z with (((c | y) | z) | z) | c | y
  · simp only [lawWith_map, lawWith_call, PMF.map_comp, hall, engine]
    rw [front_eq, fixed_via g _ (routes g).hashes (by rintro (z | z) <;> rfl)]; rfl
  · simp only [lawWith_map, lawWith_call, PMF.map_comp, hall, engine]; rfl
  · simp only [lawWith_map, lawWith_call, PMF.map_comp, hall, engine, fixed_map, fixed_routed, PMF.pure_map]
  · simp only [lawWith_map, lawWith_call, PMF.map_comp, hall]; exact PMF.pure_map _ _
  · exact PMF.pure_map _ _
  · simp only [Course.trueTools, hall]
    rw [law_fixed (g := fun z => (routes g).links (.inr z)) fun z => lawWith_call .., PMF.map_comp]; rfl

/-! ## Code with one law on two hosts -/
section Level
variable {Q σ α β : Type} {A : Q → Type}
structure Level (H H' : (x : Q) → σ → PMF (A x × σ)) (c : Prog Q A α) : Prop where eq : ∀ u, lawWith H c u = lawWith H' c u
variable {H H' : (x : Q) → σ → PMF (A x × σ)}
namespace Level
theorem pure (v : α) : Level H H' (Pure.pure v) := ⟨fun _ => rfl⟩
theorem bind {c : Prog Q A α} {f : α → Prog Q A β} (h : Level H H' c) (h' : ∀ v, Level H H' (f v)) : Level H H' (c >>= f) :=
  ⟨fun u => by rw [lawWith_seq, lawWith_seq, h.eq]; exact congrArg _ (funext fun v => (h' v.1).eq _)⟩
theorem map {c : Prog Q A α} (h : Level H H' c) (f : α → β) : Level H H' (f <$> c) := h.bind fun _ => pure _
theorem ite {P : Prop} [Decidable P] {c c' : Prog Q A α} (h : Level H H' c) (h' : Level H H' c') : Level H H' (if P then c else c') := by
  split_ifs; exacts [h, h']
theorem elim {o : Option β} {c : Prog Q A α} {f : β → Prog Q A α} (h : Level H H' c) (h' : ∀ v, Level H H' (f v)) : Level H H' (o.elim c f) := by
  cases o; exacts [h, h' _]
theorem sample (l : PMF α) : Level H H' (Common.sample l) := ⟨fun _ => rfl⟩
end Level
end Level
/-- The two families of functions agree, but for the form of the tables of pads. -/
structure Agree (a a' : Under E J) : Prop where
  hashes : a.hashes = a'.hashes
  base : ∀ z, ¬ IsPad z → a.low z = a'.low z
  hidden : a.hidden = a'.hidden
  links : a.links = a'.links
  pad : ∀ l, After.pad C (wiresOf a.low) (latesOf a.low) l = After.pad C (wiresOf a'.low) (latesOf a'.low) l
variable {a a' : Under E J} (h : Agree a a') {α : Type}
theorem level_party {x : Y.firm.Whole α} (e : Even a.low a'.low x) : Level (engine Z a) (engine Z a') (party x) :=
  ⟨fun u => by rw [engine_party, engine_party, e.eq]⟩
theorem level_peek (j n) : Level (engine Z a) (engine Z a') (lift ((ports E).peek j n)) := ⟨fun u => by rw [engine_peek, engine_peek]⟩
include h
theorem level_ask (c) : Level (engine Z a) (engine Z a') (lift ((ports E).ask c)) := ⟨fun u => by rw [engine_ask, engine_ask, h.hashes]⟩
theorem level_pieces (s : Home Y) (b) : Level (engine Z a) (engine Z a') (Chain.pieces C' s b) := ⟨fun u => by rw [engine_pieces, engine_pieces, h.hidden]⟩
theorem level_stepped (x : Y.firm.Step) (hx : ¬ Ledger.Gone (.late x)) (s : Home Y) : Level (engine Z a) (engine Z a') (stepped (C := C) Z.N Z.key x s) :=
  (level_party Z (even_late h.base h.pad x hx _)).map _
theorem even_claims (m : Mine F) (n j) : Even a.low a'.low (claims (Y := Y) m n j) := (even_keys h.base n).map _
theorem even_forming (m : Mine F) (j l) : Even a.low a'.low (forming (Y := Y) Z.key m j l) := by
  refine Even.mapM (fun n => (even_claims h m n j).bind fun c => Even.bind ?_ fun _ => (Even.sample _).bind fun _ => .pure _) l
  refine (even_early h.base (.noise ..)).bind fun _ => Even.bind (.each fun l => ?_) fun _ => .pure _
  exact .ite (even_early h.base (.pad ..)) (.pure _)
theorem level_moved (x : Y.firm.Move) (hx : ¬ Ledger.Gone x) (hp : ∀ j b K, x ≠ .pass j b K) (s : Home Y) :
    Level (engine Z a) (engine Z a') (moved (C := C) (C' := C') Z.N false Z.key x s) := by
  cases x with
  | pass j b K => exact (hp j b K rfl).elim
  | ask z => exact (Level.elim (level_party Z (even_early h.base z)) fun _ => .pure _).map _
  | keys n => exact (level_party Z (even_keys h.base n)).map _
  | hold j y => exact .ite ((level_stepped Z h (.call (.hold j y) _) id s).map _) (.pure _)
  | audit j n => exact .ite ((level_party Z (even_claims h _ n j)).map _) (.pure _)
  | sums j n t => exact .ite ((level_party Z (even_keys h.base n)).bind fun _ => (level_party Z (even_early h.base _)).bind fun _ => .pure _) (.pure _)
  | single j n => exact .ite ((level_party Z (even_keys h.base n)).map _) (.pure _)
  | late y => exact (level_stepped Z h y hx s).map _
  | _ => exact .pure _
theorem level_turn (x : Batch.Turn Y E) (hx : ∀ y, x = .move y → ¬ Ledger.Gone y) (hd : ¬ Dropped x) (s : Home Y) :
    Level (engine Z a) (engine Z a') (turn Z.X Z.N false (ports E) Z.key Z.υ x s) := by
  cases x with
  | hash z => exact (level_ask Z h _).map _
  | key | read => exact .pure _
  | fix k m b => exact .ite (.pure _) ((level_ask Z h _).map _)
  | draw j => exact .ite (.pure _) ((level_ask Z h _).map _)
  | start j t => exact .ite ((level_ask Z h _).map _) (.pure _)
  | post j n z =>
    refine (level_ask Z h _).bind fun g => ?_
    split
    · refine .ite (Level.map ?_ _) (.pure _)
      simp only [rooted, Bool.false_eq_true, if_false]
      exact (level_peek Z j n).bind fun _ => (level_party Z (even_forming Z h ..)).bind fun _ =>
        ((level_party Z (Even.mapM (fun x : Name × Salt × Sent => even_early h.base (.leaf x.1 j x.2.1 x.2.2)) _)).map _).bind fun _ => (level_party Z (even_early h.base (.root ..))).bind fun _ => .pure _
    · exact .pure _
  | collect j n =>
    refine .elim (.pure _) fun y => .ite ((level_ask Z h _).bind fun g => ?_) (.pure _)
    split <;> exact .pure _
  | cover n => exact (hd trivial).elim
  | move y => exact .ite (level_moved Z h y (hx y rfl) (by rintro j b K rfl; exact hd trivial) s) (.pure _)
omit h in
theorem level_below {x : Batch.Code Y (Peeks E) Peeks.Val α} (e : Level (engine Z a) (engine Z a') x) : Level (hall Z a) (hall Z a') (Chain.below x) :=
  ⟨fun u => by rw [← Prod.mk.eta (p := u), hall_below, hall_below, e.eq]⟩
theorem level_extra (z : J.R.Extra C) : Level (hall Z a) (hall Z a') (Course.extra z) := ⟨fun u => by rw [hall_extra, hall_extra, h.links]⟩
theorem level_tool (x : J.R.Tool C) : Level (hall Z a) (hall Z a') (Course.tool x) := ⟨fun u => by
  refine (lawWith_call (hall Z a) (.inr x) u).trans (.trans ?_ (lawWith_call (hall Z a') (.inr x) u).symm)
  rcases x with c | x
  · rfl
  · simp only [hall, h.links]⟩
theorem level_onOwn (s : Home Y) (T : J.R.Track) (j b) (no : α) {f : J.R.Ground → Chain.Over J.R C (Peeks E) Peeks.Val α}
    (e : ∀ G, Level (hall Z a) (hall Z a') (f G)) : Level (hall Z a) (hall Z a') (Chain.onOwn (C' := C') Z.key s T j b no f) := by
  unfold Chain.onOwn
  split
  · exact .ite ((level_below Z (level_pieces Z h s b)).bind fun _ => e _) (.pure _)
  · exact .pure _
theorem level_running (s : Home Y) (T : J.R.Track) (x : J.R.Turn C) : Level (hall Z a) (hall Z a') (Chain.running (ports E) Z.code Z.key s T x) := by
  cases x with
  | ask z => exact (Level.ite (.pure _) ((level_extra Z h z).map _)).map _
  | fix k => exact .pure _
  | offer b o => exact .ite ((Level.sample _).map _) (.pure _)
  | start j b x =>
    simp only [Chain.running]
    refine level_onOwn Z h s T j b _ fun G => (level_below Z (level_ask Z h _)).bind fun g => ?_
    exact .ite ((level_extra Z h _).bind fun _ => (level_tool Z h _).bind fun _ => .pure _) (.pure _)
  | reply j b y =>
    simp only [Chain.running]
    refine level_onOwn Z h s T j b _ fun G => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.talking =>
      exact .ite ((level_extra Z h _).bind fun _ => .ite (.pure _)
        (.ite ((level_tool Z h _).bind fun _ => .pure _) ((level_tool Z h _).bind fun _ => .pure _))) (.pure _)
    all_goals exact .pure _
  | root j b ρ =>
    simp only [Chain.running]
    refine level_onOwn Z h s T j b _ fun G => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.committed => exact (level_tool Z h _).map _
    all_goals exact .pure _
  | list j b l =>
    simp only [Chain.running]
    refine level_onOwn Z h s T j b _ fun G => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.committed => exact .ite ((level_tool Z h _).map _) (.pure _)
    all_goals exact .pure _
theorem acted_agree (x : Chain.Act E J.R) (hx : Passed x) (s : Inside E J.toJoint) : acted Z a x s = acted Z a' x s := by
  rcases x with x | x | ⟨j, c⟩
  · by_cases d : Dropped x
    · cases x with
      | cover n => rw [acted_cover, acted_cover]
      | move y =>
        cases y with
        | pass j b K => rw [acted_pass, acted_pass]
        | _ => exact d.elim
      | _ => exact d.elim
    rw [acted_batch Z a d, acted_batch Z a' d, turned, turned, (level_turn Z h x (by rintro y rfl; exact hx) d _).eq]
  · rw [acted_run, acted_run, ran, ran, (level_running Z h ..).eq]
    refine congrArg₂ PMF.map (funext ?_) rfl
    rintro ⟨⟨r, T, _ | y⟩, u⟩
    · rfl
    · simp only [passed, passedHome, h.hidden]
  · exact hx.elim
end Blinding
open Blinding

theorem blind : Blind := fun p F Y C C' E J _ _ Z ε _ g g' x s k hx => by
  have h : Agree (routes g) (mid g') := ⟨k.hashes, fun z hz => (routes_base g z hz).trans (k.base z hz), k.hidden, k.links, routes_pad k⟩
  rw [inside_eq, acted_agree Z h x hx, acted_wiped Z _ x hx]

end RobustTables.Whole.Knit.Hop
