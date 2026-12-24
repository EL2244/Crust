import SeedEngine.Proof.Game.Front
/-! The helper in the mode false as a program over the functionality, and the step that forgets tape and vault. -/
noncomputable section
namespace SeedEngine.Proof.Game.ToIdeal
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The values of a reveal, from the shown values and a uniform message. -/
def mixed (S : Finset G.Spot) (ask : Finset G.Place) (a : G.Replies) (u : G.Msg) : G.Msg :=
  fun y => if y ∈ S then (match y with | .prog p => if p ∈ ask then a p else u (.prog p) | y => u y) else 0

/-- The helper in the mode false, over the functionality. -/
def drop : (c : Ext G) → Prog G.Both (Both.Ans G) (Ext.Ans c)
  | .inl c => call c
  | .inr (.sides _) => pure ()
  | .inr (.reveal rid S _ _ ask) => do
    let a : G.Replies ← call (Sum.inr (Adv.show rid ask) : G.Both)
    let u ← sample (unif G.Msg)
    pure (mixed S ask a u)
  | .inr (.world _ test) => sample (given (unif G.Stream) test)

/-- The tape, read through its table. -/
def low : (c : Low G) → Tb G → PMF (Low.Ans c × Tb G)
  | .hash z, T => ro (Hash.law G) z T
  | .salt _, T => (unif G.Dg).map (·, T)
  | .mark _, T => .pure ((), T)
  | .seen z, T => .pure (T z ≠ none, T)

theorem tape_low {α : Type} (p : Prog (Low G) Low.Ans α) (t : Tape G) :
    (lawWith (tape X) p t).map (fun r => (r.1, r.2.tab)) = lawWith low p t.tab := by
  refine lawWith_abs Tape.tab (fun c s => ?_) p t
  cases c with
  | hash z => simp only [tape, low, PMF.map_comp]; exact PMF.map_id _
  | salt => simp only [tape, low, PMF.map_comp]; rfl
  | mark k => simp only [tape, low, PMF.pure_map]; split <;> rfl
  | seen z => simp only [tape, low, PMF.pure_map]

theorem low_lift {α : Type} (p : Prog G.Hash (Hash.Ans G) α) (T : Tb G) :
    lawWith low (lift p) T = lawWith (ro (Hash.law G)) p T := by
  rw [lift, lawWith_via]; simp only [lawWith_call]; rfl

/-- The host of the functionality. -/
abbrev fh (X : G.Profile) (M : G.Program → G.Matching) :
    (c : G.Both) → G.Func × Tb G → PMF (Both.Ans G c × G.Func × Tb G) := (func X M).answer

theorem fh_user (c : G.User) (u : G.Func × Tb G) :
    fh X M (.inl c) u = (lawWith (ro (Hash.law G)) (user X c u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := rfl

theorem fh_adv (c : G.Adv) (u : G.Func × Tb G) :
    fh X M (.inr c) u = (lawWith (ro (Hash.law G)) (adversary M c u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := rfl

theorem vault_drop (c : Ext G) (s : Vault G) (T : Tb G) :
    (lawWith low (vault₀ X M false c s) T).map (fun r => (r.1.1, r.1.2.F, r.2)) = lawWith (fh X M) (drop c) (s.F, T) := by
  rcases c with (c | c) | c
  · rw [drop, lawWith_call, fh_user]
    cases c with
    | draw i =>
      simp only [vault₀, user]
      split
      · rw [lawWith_map, lawWith_map, lawWith_call, lawWith_sample]; simp only [low, PMF.map_comp]; rfl
      · simp only [lawWith_pure, PMF.pure_map]
    | _ => simp only [vault₀]; rw [lawWith_map, low_lift, PMF.map_comp]; rfl
  · rw [drop, lawWith_call, fh_adv]
    simp only [vault₀]; rw [lawWith_map, low_lift, PMF.map_comp]; rfl
  · cases c with
    | sides k => simp only [vault₀, drop]; rw [lawWith_map, lawWith_call]; simp only [low, PMF.pure_map, lawWith_pure]
    | reveal rid S v z ask =>
      simp only [vault₀, drop, reveals, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
      rw [lawWith_seq, low_lift, lawWith_call_seq, fh_adv]
      simp only [adversary, lawWith_pure, PMF.pure_bind, PMF.pure_map, lawWith_sample_seq, lawWith_call_seq, low,
        PMF.map_bind]
      rfl
    | world rid test =>
      simp only [vault₀, drop, worlds, Bool.false_eq_true, if_false]
      rw [lawWith_map, lawWith_sample, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl

theorem inner_drop (c : Ext G) (s : Vault G × Tape G) :
    (inner X M false c s).map (fun r => (r.1, (r.2.1.F, r.2.2.tab))) = lawWith (fh X M) (drop c) (s.1.F, s.2.tab) := by
  rw [← vault_drop, ← tape_low (X := X), inner, under, vault, lawWith_map]
  simp only [PMF.map_comp]; rfl

theorem plays_drop {α : Type} (p : Plays G α) (s : Vault G × Tape G) :
    (lawWith (inner X M false) p s).map (fun r => (r.1, (r.2.1.F, r.2.2.tab))) =
      lawWith (fh X M) (p.via drop) (s.1.F, s.2.tab) := by
  rw [lawWith_via]
  exact lawWith_abs (fun s : Vault G × Tape G => (s.1.F, s.2.tab)) inner_drop p s

theorem mid_drop {α : Type} (A : Prog G.Call (Call.Ans G) α) (s : Mid G) :
    (lawWith (mid X M false) A s).map (fun r => (r.1, (r.2.1, r.2.2.1.F, r.2.2.2.tab))) =
      lawWith (under (fh X M) fun c S => (front₀ X M c S).via drop) A (s.1, s.2.1.F, s.2.2.tab) := by
  refine lawWith_abs (fun s : Mid G => (s.1, s.2.1.F, s.2.2.tab)) (fun c s => ?_) A s
  rw [mid, under, under, ← plays_drop]
  simp only [PMF.map_comp]; rfl

/-- What the functionality shows of all places. -/
def shows (M : G.Program → G.Matching) (u : G.Func × Tb G) (rid : G.Dg) : G.Replies := fun p =>
  match u.1.records rid with
  | some B =>
    if h : B.Joined ∧ B.req.prog.round p ≤ B.stage + 1 ∧ (B.req.prog.Loose p ∨ ∃ how, B.req.prog.Opens p how) ∧
        ∃ j x, B.priv j = some x then
      let x := h.2.2.2.choose_spec.choose
      B.req.prog.truth (B.hand (u.1.streams B.req.prog rid)) (B.privs x) (B.run (u.1.streams B.req.prog rid) x) p
    else 0
  | none => 0

theorem fh_show (rid : G.Dg) (S : Finset G.Place) (u : G.Func × Tb G) :
    fh X M (.inr (.show rid S)) u = .pure (fun p => if p ∈ S then shows M u rid p else 0, u) := by
  rw [fh_adv]; simp only [adversary, lawWith_pure, PMF.pure_map]
  congr 2; funext p
  unfold shows
  cases u.1.records rid with
  | none => simp
  | some B => by_cases hp : p ∈ S <;> simp [hp]

end SeedEngine.Proof.Game.ToIdeal
