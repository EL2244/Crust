import RobustTables.Witness.Run.Rarely

/-! # Control: no tested wire in the tally

All preparers take one false `e_u`, so they agree on all digests, and an echo cannot tell. If the hidden pieces of the blinds are zero, and the adversary
names zeros for the known ones, no tested wire enters an entry. Then the entries sum to zero and the preparers pass. The control drops all tested wires at
once, on a batch with no fold. No control drops a mask of a level or `x₀`. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding word entry)
open MoulinCores (bits)
namespace Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α : Type}

/-- `ran`, with zeros for the hidden pieces of all blinds. -/
def ranBare (U : Sets p.Party p.f) (N : ℕ) (key : Key) (P : Y.Player C α) : X.Whole (α × X.State × Y.Track × Prop) := do
  let w ← sample (wordStreams (Y.words C)); let t ← sample (tallyStreams (Y.tallying C))
  tooled (trueTools w (t.1, 0)) (.start _, ()) (P.serve (Course.host U N key) (({}, {}, {}), {}, False))
/-- The values that the messages `m` of round 1 decode to. -/
def decoded (Y : X.Course) (b : Name) (m : p.Party → Y.Msg) : Name → Fin 256 → Short :=
  fun a c => X.R.pr₁ (Y.slots₁.decode (X.crew b) (fun j => m j (.inl (Y.group a, c))) (Y.slotOf a))
/-- One reply to all preparers, and the tally. -/
def echo (b : Name) (g : Y.Dg) (y : Y.Reply) : Y.Player C Unit := do
  let a : Option (Y.Dg × Y.Coins) ← turn (.ask (.inl (.step 1 g y)))
  let x ← all b fun j => turn (.reply j b y)
  tally b (a.elim g (·.1)) fun j => (x j).bind Sum.getRight?
/-- The coordinator decodes `e_u`, adds 1 at each coefficient, and hands this to all preparers. -/
def falsely (b : Name) : Y.Player C Unit := do
  prepare b
  let g : Option Y.Dg ← turn (.ask (.inl (.name (b, []))))
  let m ← all b fun j => turn (.start j b [])
  echo b (g.getD (Classical.arbitrary _)) (.first (decoded Y b (fun j => (m j).getD fun | .inl _ => 0 | .inr _ => 0) + 1) ∅)

variable {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {b a : Name} {w : World Y C} {ε : ℝ} {μ : Y.Masks} {G : Y.Ground} {u : Y.Sight}
theorem Ends.ranBare {G : Controls.Fix X} {A : Y.Player C α} {P : α → X.State × Y.Track × Prop → Prop}
    (h : ∀ E : Fixed Y C, E.G = G → E.t.2 = 0 → Ends {} U N key E (fun a s => P a s.1) A (World.first Y C)) :
    ∀ y ∈ (fixed G.all (ranBare U N key A)).support, P y.1 y.2 := fun y hy => by
  simp only [Run.ranBare, ← hostBy_all, fixed_bind, fixed_sample, PMF.mem_support_bind_iff] at hy
  obtain ⟨w, -, t, -, hy⟩ := hy
  obtain ⟨g, hy⟩ := of_aside hy
  rw [fixed_map, MoulinTables.Wire.Witness.Controls.fixed_serve, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  let E : Fixed Y C := ⟨G, g, w, t.1, 0⟩
  have a : (z.1, z.2.1) ∈ (lawWith E.tools (A.serve (hostBy {} U N key) (({}, {}, {}), {}, False)) (.start _)).support := by
    refine lawWith_abs (h' := E.tools) Prod.fst (fun x s => ?_) _ (_, ()) ▸ (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩
    cases x; exacts [PMF.pure_map _ _, rfl]
  have b : (lawWith E.tools (A.serve (hostBy {} U N key) (({}, {}, {}), {}, False)) (.start _)).map (fun y => (y.1.1, y.1.2, y.2)) =
      lawWith (answer {} U N key E) A (World.first Y C) := ext_mean fun φ => by rw [mean_map, mean_lawWith_serve]; rfl
  exact h E rfl rfl (z.1.1, z.1.2, z.2.1) (b ▸ (PMF.mem_support_map_iff ..).2 ⟨(z.1, z.2.1), a, rfl⟩)
/-- With blinds of zero the entries are words, and sum to zero on each view. -/
theorem entered_bare {t : (Y.tallying C).Table} (hz : t.2 = 0) (blank : G.offer.blinds = 0) : ∑ j ∈ X.crew b, entered C U G b t u j () = 0 := by
  have z (r : Sets p.Party p.f → RobustTools.Coeffs p.Party Y.Λ) :
      ∑ j ∈ X.crew b, Y.pts.weight (Y.slotsΛ.a default) (X.crew b) j * word Y.slotsΛ (X.crew b) {default} r j = 0 :=
    (RobustTools.Proof.wordForm _ _ _ _ Y.slotsΛ _ _ {default} r r).2.1.1 default (mem_singleton_self _)
  obtain ⟨t, _⟩ := t
  cases hz
  have none' (x j) : Y.pts.point x (update (0 : Sets p.Party p.f → Y.Λ) U 0) j = 0 := by simp [Points.point, update_apply]
  simp only [entered, Tallying.real, Sight.entering, mem_univ, if_true, blank, entry, Pi.zero_apply, none', zero_mul, mul_zero, sum_const_zero, zero_add,
    add_zero, sum_add_distrib, z]
theorem false_tally (some' : (X.crew b).Nonempty) (ha : a ∈ X.attempts b) (bad : u.first.1 a ≠ trueReply G.under a)
    (zero : ∑ j ∈ X.crew b, entered C U G b E.t u j () = 0) {h : p.Party → Option Y.Dg} (kept : Kept key b μ G w)
    (sat : ∀ j ∈ X.crew b, ∃ salt, h j = some (E.hash (.commit u.last j (entered C U G b E.t u j) salt)) ∧ own b w j = (some (u, .committed),
      update (fun _ => none) u.last (some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, salt, none, False, False, False⟩), .ready)) :
    Ends {} U N key E (fun _ w => w.1.2.2) (tally b u.last h) w := by
  choose! σ hσ sat using sat
  obtain ⟨⟨s, T, br⟩, τ⟩ := w
  refine ends_seq (on_ask (z := .inr (.root u.last fun j => if j ∈ X.crew b then h j else none)) nofun ?_)
  generalize hρ : (E.g (.inr (.root u.last fun j => if j ∈ X.crew b then h j else none)) : Y.Dg) = ρ
  let A (j) (o : Option (Y.Sight × Phase) × (Y.Dg → Option (Y.tallying C).commits.Seat) × Firm.Stage) : Prop := o.1 = some (u, .committed) ∧
    (∃ full, o.2.1 u.last = some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, σ j, some ρ, False, False, full⟩) ∧ o.2.2 = .ready
  refine ends_then (sweep (I := fun _ w => Kept key b μ G w) (A := fun j o => o = (some (u, .committed), update (fun _ => none) u.last
    (some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, σ j, none, False, False, False⟩), .ready))
    (B := fun j x o => x = some (entered C U G b E.t u j, σ j) ∧ A j o) ?_ kept sat) ?_
  · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - k o
    have seat := congrArg (·.2.1 u.last) o
    simp only [update_self] at seat
    refine on_root (u := u) (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) seat ⟨rfl, id⟩ ?_
    refine ⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, ⟨rfl, congrArg (·.1) o, ⟨τ.Others u.last (X.crew b) j, ?_⟩, congrArg (·.2.2) o⟩,
      fun l hl => own_seat hl⟩
    simp [own, Committing.State.put]
  rintro e w ⟨kept, got⟩
  refine ends_then (sweep (I := fun D w => Kept key b μ G w ∧ (D.Nonempty → w.1.2.2)) (A := A) (B := fun _ _ _ => True) ?_ ⟨kept, by simp⟩
    fun j hj => (got j hj).2) fun _ _ h => ends_pure (h.1.2 some')
  rintro D ⟨⟨s, T, br⟩, τ⟩ j hj new ⟨k, -⟩ ⟨run, ⟨full, seat⟩, ready⟩
  have L {l} (hl : l ∈ X.crew b) : (e l).getD 0 = (entered C U G b E.t u l, σ l) := by rw [(got l hl).1]; rfl
  refine on_list (k.stands ready) run seat rfl ⟨id, id⟩ (L hj) (hρ.symm.trans (congrArg (fun x => E.hash (.root u.last x)) (funext fun l => ?_)))
    ((sum_congr rfl fun l hl => by rw [L hl]).trans zero) ?_
  · dsimp only; split_ifs with hl
    exacts [by rw [L hl]; exact hσ l hl, rfl]
  · simp only [closing]
    refine ⟨⟨⟨k.known, k.offers, Eq.trans ?_ k.ground, k.string, k.true⟩, fun _ => .inr (.inl ⟨a, ha, fun c => bad (c.trans (k.true a ha))⟩)⟩, trivial,
      fun l hl => (own_seat hl).trans ((own_put hl).trans ?_)⟩
    · simp only [groundOf, Front.at', (note_pass ..).1]
    · simp only [own, (note_pass s.1 j b u.first.2).2 l hl]
theorem echo_ends (some' : (X.crew b).Nonempty) (free : ∀ j ∈ X.crew b, j ∉ C) (flat : Y.blocks b = none) (ha : a ∈ X.attempts b) {e} {g : Y.Dg}
    (bad : e a ≠ trueReply G.under a) (hz : E.t.2 = 0) (blank : G.offer.blinds = 0) (kept : Kept key b μ G w)
    (talk : ∀ j ∈ X.crew b, own b w j = (some (⟨g, g, []⟩, .talking), fun _ => none, .ready)) :
    Ends {} U N key E (fun _ w => w.1.2.2) (echo b g (.first e ∅)) w := by
  obtain ⟨⟨s, T, br⟩, τ⟩ := w
  refine ends_seq (on_ask (z := .inl (.step 1 g (.first e ∅))) nofun ?_)
  let u' := E.next {} ⟨g, g, []⟩ (.first e ∅)
  have last : (E.g (.inl (.step 1 g (.first e ∅))) : Y.Dg × Y.Coins).1 = u'.last := by
    simp only [u', Fixed.next, Fixed.coins]; rw [hashed_all]; rfl
  refine ends_then (sweep (I := fun _ w => Kept key b μ G w) (A := fun _ o => o = (some (⟨g, g, []⟩, .talking), fun _ => none, .ready))
    (B := fun j x o => ∃ salt, x.bind Sum.getRight? = some (E.hash (.commit u'.last j (entered C U G b E.t u' j) salt)) ∧ o = (some (u', .committed),
      update (fun _ => none) u'.last (some ⟨⟨X.crew b, univ, u'.name⟩, entered C U G b E.t u' j, salt, none, False, False, False⟩), .ready))
    ?_ kept talk) fun x w h => ?_
  · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - k o
    refine on_last (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) ⟨rfl, empty_subset _⟩ (fun c => c.1.elim nofun) (by simp [Sight.rounds, flat]) trivial
      (mem_sdiff.2 ⟨hj, free j hj⟩) (congrFun (congrArg (·.2.1) o) _) fun salt => ?_
    dsimp only
    rw [k.ground]
    refine ⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, ⟨salt, rfl, Prod.ext (by simp [own, Track.put, u']) (Prod.ext (funext fun κ => ?_)
      (congrArg (·.2.2) o))⟩, fun l hl => (own_seat hl).trans (own_put hl)⟩
    by_cases c : κ = u'.last
    · subst c; simp [own, Committing.State.put, u']
    · simpa [own, Committing.State.put, u', show κ ≠ (E.next {} ⟨g, g, []⟩ (.first e ∅)).last from c] using congrArg (·.2.1 κ) o
  · simp only [Option.elim, last]
    exact false_tally (u := u') some' ha bad (entered_bare hz blank) h.1 h.2
theorem falsely_ends (fine : X.Fine C U.1 ε) (ok : Y.Ok) (hk : KeyTest key.2) (free : ∀ j ∈ X.crew b, j ∉ C) (flat : Y.blocks b = none) (ha : a ∈ X.attempts b)
    (hz : E.t.2 = 0) : Ends {} U N key E (fun _ w => w.1.2.2) (falsely b) (World.first Y C) := by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide fine.ok U.2 (b := b); omega)
  refine ends_then (prepare_ends fine.ok hk b) ?_
  rintro _ ⟨⟨s, T, br⟩, τ⟩ ⟨μ, h⟩
  obtain rfl : T = _ := h.track
  have kept : Kept key b μ (groundOf key s (blankKnown Y) (blankOffer Y, μ)) ((s, _, br), τ) :=
    @id (Kept key b μ _ ((s, { known := some (blankKnown Y), offers := update (fun _ => none) b (some (blankOffer Y, μ)) }, br), τ))
    ⟨rfl, by simp, rfl, by simp, h.true⟩
  have blank : (groundOf key s (blankKnown Y) (blankOffer Y, μ)).offer.blinds = 0 := rfl
  generalize groundOf key s (blankKnown Y) (blankOffer Y, μ) = G at kept blank
  refine ends_seq (on_ask (z := .inl (.name (b, []))) (fun _ _ e => by cases e; simp) ?_)
  refine ends_then (sweep (I := fun _ w => Kept key b μ G w) (A := fun j o => o = (none, fun _ => none, .ready))
    (B := fun j x o => x = some (message C U G b E.w (E.opening b []) j) ∧ o = (some (E.opening b [], .talking), fun _ => none, .ready)) ?_ kept fun j hj => ?_)
    fun m w h => ?_
  · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - k o
    refine on_start (k.stands (congrArg (·.2.2) o)) ⟨congrArg (·.1) o, k.string⟩ ?_
    rw [if_pos trivial, k.ground]
    exact ⟨⟨k.known, k.offers, k.ground, by simp, k.true⟩, ⟨rfl, Prod.ext (by simp [own, Track.put]) (congrArg (·.2) o)⟩,
      fun l hl => by simp [own, Track.put, hl]⟩
  · exact Prod.ext rfl (Prod.ext (by simp only [own, show τ = _ from h.tallies]; rfl) (h.ready j (mem_sdiff.2 ⟨hj, free j hj⟩)))
  · refine echo_ends (g := (E.opening b []).name) ⟨j₀, h₀⟩ free flat ha (fun c => ?_) hz blank h.1 fun j hj => (h.2 j hj).2
    have same : decoded Y b (fun j => (m j).getD fun | .inl _ => 0 | .inr _ => 0) a 0 = trueReply G.under a 0 :=
      (congrArg X.R.pr₁ (sum_congr rfl fun j hj => by simp only [(h.2 j hj).1, Option.getD_some])).trans
        (decodes_first (C := C) (U := U) (w := E.w) (u := E.opening b []) fine.ok.rings ok.twice (ok.layout b) rfl j₀ ha 0)
    exact absurd (add_eq_left.1 ((congrFun c 0).trans same.symm)) (show (1 : Short) ≠ 0 by decide)
theorem calls_falsely {o : Y.Calls C → Bool} : Prog.Calls o (falsely (Y := Y) (C := C) b) (2 * (X.items b).length + 6 * p.N + 7) :=
  calls_prepare.bind_le (fun _ => (calls_turn _).bind fun _ => (calls_all fun _ => calls_turn _).bind fun _ => (calls_turn _).bind fun _ =>
    (calls_all fun _ => calls_turn _).bind fun _ => (calls_turn _).bind fun _ => (calls_all fun _ => calls_turn _).bind fun _ =>
      (calls_all fun _ => calls_turn _).bind fun _ => .pure _ 0) (by omega)
end Run
open Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- **The tested wires are needed.** Take a batch with no fold, an attempt and no corrupt preparer, and a key that passes its test. If the hidden pieces of
the blinds are zero, a script that hands one false `e_u` to all preparers ends in a broken run, whatever the oracles of the game below answer. -/
theorem blind_needed {ε : ℝ} {U : Sets p.Party p.f} (fine : X.Fine C U.1 ε) (ok : Y.Ok) (N : ℕ) {key : Key} (hk : KeyTest key.2) {b a : Name}
    (free : ∀ j ∈ X.crew b, j ∉ C) (flat : Y.blocks b = none) (ha : a ∈ X.attempts b) (G : Controls.Fix X) :
    ∀ y ∈ (fixed G.all (ranBare U N key (falsely (Y := Y) (C := C) b))).support, y.2.2.2 :=
  Ends.ranBare (P := fun _ s => s.2.2) fun _ _ hz => falsely_ends fine ok hk free flat ha hz
/-- With blinds of zero a run is broken with a chance of `2^-123` at most, at the sizes and counts of the claim in numbers. -/
def RarelyBare : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ)
  (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type) (P : Y.Player C α) (E : Firm.Hashing) (h : ℕ), X.Fine C U.1 ε → Y.Ok → p.N ≤ 25 → 2 ^ 256 ≤ Y.least →
  2 ^ 512 ≤ Fintype.card Y.Dg → P.Calls h (2 ^ 128) (2 ^ 120) → E.Pr ((·.2.2.2) <$> closed ν (ranBare U Q key P)) ≤ bits 123
/-- **The bound fails if the hidden pieces of the blinds are zero.** Among 4 holders a script with few calls breaks the run with chance 1. -/
theorem not_rarely_blind : ¬ RarelyBare := fun bound => by
  obtain ⟨p, d, X, _, _, Y, U, key, b, a, j, l, hN, hf, h, hY, fine, -, hk, n, ha, -⟩ := four_met 4 (.inr rfl)
  have flat : Y.blocks b = none := by rw [hY.folds, if_neg (by omega)]
  have fine' : X.Fine ∅ U.1 (bits 256) := ⟨fine.ok, empty_subset _, fine.card⟩
  have := bound p X Y ∅ U 0 _ (fun _ => pure 0) key _ (falsely b) (.fixed fun _ => 0) _ fine' hY.ok (by omega) hY.least.1.ge hY.digests.ge
    (few_calls (fun _ => calls_falsely) (by simp [h.laid.items, hN]))
  rw [sure fun G => blind_needed fine' hY.ok 0 hk (by simp) flat ha G] at this
  exact this.not_gt bits_lt

end RobustTables.Witness
