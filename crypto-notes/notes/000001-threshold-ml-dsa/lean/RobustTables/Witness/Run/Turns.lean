import RobustTables.Witness.Run.Frame
import RobustTables.Witness.Run.Replies
import RobustTools.Proof.CommitsTools

/-! # The run for `u`: each step under fixed oracles -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}
variable {r : Rules} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {τ : (Y.tallying C).commits.State}

/-! ## Oracles and tools -/
theorem law_extra (z : Y.Extra C) : lawWith E.tools (extra z) τ = .pure (E.g z, τ) := PMF.pure_bind _ _
theorem law_extra_seq (z : Y.Extra C) (f : z.Val → Y.Over C (Oracle X) Oracle.Val α) : lawWith E.tools (extra z >>= f) τ = lawWith E.tools (f (E.g z)) τ :=
  PMF.pure_bind _ _
theorem law_word (c : (Y.words C).Send) : lawWith E.tools (tool (.inl c)) τ = .pure (Wording.real E.w c, τ) :=
  (lawWith_call E.tools _ τ).trans (PMF.pure_map _ _)
theorem law_word_seq (c : (Y.words C).Send) (f : Y.Msg → Y.Over C (Oracle X) Oracle.Val α) :
    lawWith E.tools (tool (.inl c) >>= f) τ = lawWith E.tools (f (Wording.real E.w c)) τ := by
  rw [lawWith_seq]; exact (congrArg (PMF.bind · _) (law_word c)).trans (PMF.pure_bind _ _)
theorem law_tally (x) : lawWith E.tools (tool (.inr x)) τ = (fixed E.hash
    (Tallying.steps (fun x _ => .pure (Tallying.real E.t x, ())) (fun _ _ _ _ _ => True) False x (τ, ()))).map fun y => (y.1, y.2.1) :=
  (lawWith_call E.tools _ τ).trans (congrArg (PMF.map _) (fixed_via E.all _ E.hash (fun _ => rfl) _))
theorem law_lift (c : X.Whole α) : lawWith E.tools (lift (lift c)) τ = (fixed E.G.all c).map (·, τ) := by
  induction c with
  | ret a => exact (PMF.pure_map (·, τ) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (PMF.pure_bind _ _).trans (ih _)

/-! ## Moves of the game below -/
variable {s : X.State} {T : Y.Track} {br : Prop}
/-- A move, as the run changes it. -/
theorem ends_mv {x : X.Move} {P : x.Reply → World Y C → Prop}
    (h : ∀ y ∈ (fixed E.G.all (moved Y (Firm.move C U.1 N key) x s)).support, P y.1 ((y.2, T, br), τ)) : Ends r U N key E P (mv x) ((s, T, br), τ) :=
  ends_call (x := .inr (.inl x)) fun y hy => by
    have e : moved Y (fun x s => (lift (lift (Firm.move C U.1 N key x s)) : Y.Over C (Oracle X) Oracle.Val _)) x s =
        lift (lift (moved Y (Firm.move C U.1 N key) x s)) := by
      unfold moved; split <;> simp only [lift, via_map, via_pure]
    simp only [answer, under, hostBy, Course.host, e, lawWith_map, law_lift, PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact h z hz

/-! ## Steps of the run -/
/-- The state after a step, with the pass that it may give. -/
def closing (s : X.State) (T : Y.Track) (br : Prop) : Option (p.Party × Name × Y.Sight) → X.State × Y.Track × Prop
  | none => (s, T, br)
  | some z => ((s.1.note ∅ (.pass z.1 z.2.1 z.2.2.first.2), s.2), T, br ∨ Breaks s z.2.1 z.2.2)
theorem ends_turn {x : Y.Turn C} {P : x.Reply → World Y C → Prop}
    (h : ∀ y ∈ (lawWith E.tools (runningBy r U s.1 (trueUnder key s.2.2) T x) τ).support, P y.1.1 (closing s y.1.2.1 br y.1.2.2, y.2)) :
    Ends r U N key E P (turn x) ((s, T, br), τ) := ends_call (x := .inr (.inr x)) fun y hy => by
  simp only [answer, under, hostBy, PMF.mem_support_map_iff, mem_lawWith_seq] at hy
  obtain ⟨z, ⟨⟨⟨a, T', o⟩, τ'⟩, hv, hz⟩, rfl⟩ := hy
  have := h _ hv
  cases o with
  | none => rw [mem_lawWith_pure.1 hz]; exact this
  | some o =>
    simp only [Option.elim, lawWith_map, law_lift, Firm.move, fixed_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hz
    rw [hz]; exact this
/-- A step with one end. -/
theorem turn_gives {x : Y.Turn C} {P : x.Reply → World Y C → Prop} {a T' o τ'}
    (e : lawWith E.tools (runningBy r U s.1 (trueUnder key s.2.2) T x) τ = .pure ((a, T', o), τ')) (h : P a (closing s T' br o, τ')) :
    Ends r U N key E P (turn x) ((s, T, br), τ) := ends_turn fun y hy => by rw [e] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact h

theorem on_ask {z : Y.Extra C} {P} (h : ∀ b x, z = .inl (.name (b, x)) → T.offers b ≠ none) (nx : P (some (E.g z)) ((s, T, br), τ)) :
    Ends r U N key E P (turn (.ask z)) ((s, T, br), τ) := turn_gives (T' := T) (o := none) (by
  have : ¬ ∃ b x, z = .inl (.name (b, x)) ∧ T.offers b = none := fun ⟨b, x, e, c⟩ => h b x e c
  simp only [runningBy, running, if_neg this, lawWith_map, law_extra, PMF.pure_map]) nx
theorem on_fix {k : Y.Known} {P} (nx : P () ((s, { T with known := some (T.known.getD k) }, br), τ)) :
    Ends r U N key E P (turn (.fix k)) ((s, T, br), τ) := turn_gives (o := none) rfl nx
theorem on_offer {b} {o : Y.Offer} {P} (h : T.known ≠ none ∧ T.offers b = none ∧ ∀ a ∈ X.attempts b, s.1.names (some (.attempt a)) ≠ none)
    (nx : ∀ μ, P () ((s, { T with offers := update T.offers b (some (o, μ)) }, br), τ)) : Ends r U N key E P (turn (.offer b o)) ((s, T, br), τ) :=
  ends_turn fun y hy => by
    simp only [runningBy, running, if_pos h, lawWith_map, lawWith_sample, PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨μ, -, rfl⟩ := hy
    exact nx μ

/-- All that the steps read in the state `s`, with the known streams `k` and the offer `o`. -/
def groundOf (key : Key) (s : X.State) (k : Y.Known) (o : Y.Offer × Y.Masks) : Y.Ground :=
  ⟨trueUnder key s.2.2, k, o.1, o.2, fun a => s.1.at' (some (.attempt a))⟩
/-- The values of the batch stand, and the party is ready. -/
structure Stands (s : X.State) (T : Y.Track) (j : p.Party) (b : Name) (k : Y.Known) (o : Y.Offer × Y.Masks) : Prop where
  (known : T.known = some k) (offers : T.offers b = some o) (stage : s.1.stage j b = .ready)
variable {j : p.Party} {b : Name} {k : Y.Known} {o : Y.Offer × Y.Masks} {u : Y.Sight} {y : Y.Reply}
theorem Stands.onBatch (h : Stands s T j b k o) {β : Type 1} (no : β) (f : Y.Ground → β) :
    onBatch s.1 (trueUnder key s.2.2) T j b no f = f (groundOf key s k o) := by
  simp only [Course.onBatch, h.known, h.offers, if_pos h.stage, groundOf]
/-- The first view of a run. -/
def Fixed.opening (E : Fixed Y C) (b : Name) (x : Bytes) : Y.Sight := let g : Y.Dg := E.g (.inl (.name (b, x))); ⟨g, g, []⟩
/-- The digest and the coins on a reply. -/
def Fixed.coins (E : Fixed Y C) (r : Rules) (u : Y.Sight) (y : Y.Reply) : Y.Dg × Y.Coins := E.g (.inl (.step (u.said.length + 1) u.last (hashed r y)))
/-- The view after a reply. -/
def Fixed.next (E : Fixed Y C) (r : Rules) (u : Y.Sight) (y : Y.Reply) : Y.Sight :=
  { u with last := (E.coins r u y).1, said := u.said ++ [(y, (E.coins r u y).2)] }
/-- The coin on the reply of a level meets a node. -/
abbrev Fixed.Stops (E : Fixed Y C) (r : Rules) (u : Y.Sight) (y : Y.Reply) : Prop := (∃ g, y = .level g) ∧ SeedEngine.Meets Y.node (E.coins r u y).2.2

theorem on_start {x : Bytes} {P} (h : Stands s T j b k o) (new : T.runs j b = none ∧ ∀ y ∈ T.string b, y = x)
    (nx : P (some (if r.word then message C U (groundOf key s k o) b E.w (E.opening b x) j else bare U.1 (groundOf key s k o) b j (E.opening b x)))
      ((s, { T.put j b (E.opening b x) .talking with string := update T.string b (some x) }, br), τ)) :
    Ends r U N key E P (turn (.start j b x)) ((s, T, br), τ) := turn_gives (o := none) (by
  simp only [runningBy, h.onBatch, if_pos new]
  refine (law_extra_seq _ _).trans ?_
  split_ifs
  exacts [law_word_seq _ _, rfl]) nx
theorem law_reply (h : Stands s T j b k o) (run : T.runs j b = some (u, .talking)) (due : u.Takes b y) :
    lawWith E.tools (runningBy r U s.1 (trueUnder key s.2.2) T (.reply j b y)) τ = lawWith E.tools (let u' := E.next r u y; let G := groundOf key s k o
      if E.Stops r u y then pure (none, T.put j b u' .over, none)
      else if u'.said.length < Sight.rounds Y b then do
        let m : Y.Msg ← tool (.inl (u'.sending C U.1 G b j))
        pure (some (Sum.inl m), T.put j b u' .talking, none)
      else if r.tally then do
        let h : Option Y.Dg ← tool (.inr (.commit u'.last j ⟨X.crew b, univ, u'.name⟩ (u'.entering C G b j U)))
        pure (h.map Sum.inr, T.put j b u' (if h = none then .over else .committed), none)
      else pure (none, T.put j b u' .over, some (j, b, u'))) τ := by
  simp only [runningBy, h.onBatch, run, if_pos due]; exact law_extra_seq (E := E) _ _
section Reply
variable {P : Option (Y.Msg ⊕ Y.Dg) → World Y C → Prop} (h : Stands s T j b k o) (run : T.runs j b = some (u, .talking)) (due : u.Takes b y)
include h run due
/-- The party stops at a coin that meets a node. -/
theorem on_stop (stop : E.Stops r u y) (nx : P none ((s, T.put j b (E.next r u y) .over, br), τ)) :
    Ends r U N key E P (turn (.reply j b y)) ((s, T, br), τ) :=
  turn_gives (x := .reply j b y) (o := none) (by rw [law_reply h run due]; simp only [if_pos stop]; rfl) nx
/-- The party sends its next message. -/
theorem on_reply (go : ¬ E.Stops r u y) (more : u.said.length + 1 < Sight.rounds Y b)
    (nx : P (some (.inl (message C U (groundOf key s k o) b E.w (E.next r u y) j))) ((s, T.put j b (E.next r u y) .talking, br), τ)) :
    Ends r U N key E P (turn (.reply j b y)) ((s, T, br), τ) := turn_gives (x := .reply j b y) (o := none) (by
  have : (E.next r u y).said.length < Sight.rounds Y b := by simpa [Fixed.next] using more
  rw [law_reply h run due]; simp only [if_neg go, if_pos this]; exact law_word_seq _ _) nx
/-- After the last reply the party commits to its entry under a fresh salt. -/
theorem on_last (go : ¬ E.Stops r u y) (last : Sight.rounds Y b ≤ u.said.length + 1) (tally : r.tally) (hj : j ∈ X.crew b \ C)
    (free : τ.seat (E.next r u y).last j = none)
    (nx : ∀ salt, let u' := E.next r u y; let m := entered C U (groundOf key s k o) b E.t u' j
      P (some (.inr (E.hash (.commit u'.last j m salt)))) ((s, T.put j b u' .committed, br),
        Committing.State.put { τ with tight := update τ.tight u'.last True } u'.last j ⟨⟨X.crew b, univ, u'.name⟩, m, salt, none, False, False, False⟩)) :
    Ends r U N key E P (turn (.reply j b y)) ((s, T, br), τ) := ends_turn (x := .reply j b y) fun z hz => by
  have : ¬ (E.next r u y).said.length < Sight.rounds Y b := by simpa [Fixed.next] using last
  have op : τ.Open (E.next r u y).last j ⟨X.crew b, univ, (E.next r u y).name⟩ := ⟨by convert hj, free, univ_nonempty⟩
  rw [law_reply h run due] at hz
  simp only [if_neg go, if_neg this, if_pos tally, mem_lawWith_seq, mem_lawWith_pure] at hz
  obtain ⟨_, hw, rfl⟩ := hz
  erw [law_tally] at hw
  simp only [Tallying.steps, if_pos op, Committing.State.commitTo, fixed_bind, fixed_sample, fixed_call, fixed_pure, PMF.pure_bind, PMF.mem_support_map_iff,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
  obtain ⟨_, ⟨_, ⟨salt, -, rfl⟩, rfl⟩, rfl⟩ := hw
  exact nx salt
/-- With no tally the party passes on the last reply. -/
theorem on_rush (go : ¬ E.Stops r u y) (last : Sight.rounds Y b ≤ u.said.length + 1) (tally : ¬ r.tally)
    (nx : P none (closing s (T.put j b (E.next r u y) .over) br (some (j, b, E.next r u y)), τ)) :
    Ends r U N key E P (turn (.reply j b y)) ((s, T, br), τ) := turn_gives (x := .reply j b y) (by
  have : ¬ (E.next r u y).said.length < Sight.rounds Y b := by simpa [Fixed.next] using last
  rw [law_reply h run due]; simp only [if_neg go, if_neg this, if_neg tally]; rfl) nx
end Reply
section Tally
variable (h : Stands s T j b k o) (run : T.runs j b = some (u, .committed)) {x : (Y.tallying C).commits.Seat} (seat : τ.seat u.last j = some x) {ρ : Y.Dg}
include h run seat
/-- The party takes its root and reveals. -/
theorem on_root {P} (new : x.root = none ∧ ¬ x.gone)
    (nx : P (some (x.m, x.salt)) ((s, T, br), τ.put u.last j { x with root := some ρ, full := τ.Others u.last x.frame.P j })) :
    Ends r U N key E P (turn (.root j b ρ)) ((s, T, br), τ) := turn_gives (x := .root j b ρ) (T' := T) (o := none) (by
  simp only [runningBy, running, h.onBatch, run, lawWith_map]
  erw [law_tally]
  simp only [Tallying.steps, Committing.State.reveal, seat, if_pos new, fixed_pure, PMF.pure_map]) nx
/-- On a list that holds its entry, gives its root and sums to zero, the party passes. -/
theorem on_list {P} {L : p.Party → Y.Shown C} (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone) (own : L j = (x.m, x.salt))
    (top : ρ = E.hash (.root u.last fun l => if l ∈ x.frame.P then some (E.hash (.commit u.last l (L l).1 (L l).2)) else none))
    (zero : ∑ l ∈ x.frame.P, (L l).1 () = 0)
    (nx : P (some True) (closing s (T.put j b u .over) br (some (j, b, u)), τ.put u.last j { x with listed := True })) :
    Ends r U N key E P (turn (.list j b L)) ((s, T, br), τ) := turn_gives (x := .list j b L) (by
  have fits : fixed E.hash (Committing.fits u.last x.frame ρ L) = .pure True := by
    rw [top]; convert RobustTools.Proof.trueLists _ _ E.hash u.last x.frame L fun _ _ => zero
  simp only [runningBy, running, h.onBatch, run, lawWith_map]
  erw [law_tally]
  simp only [Tallying.steps, Committing.State.test, seat, root, if_pos new, ← own, update_eq_self, fixed_map, fits, PMF.pure_map]
  simp) nx
end Tally

end RobustTables.Witness.Run
