import RobustTables.Witness.Run.Played
import RobustTables.Witness.Run.Known

/-! # The run for `u` can be played to a pass beside corrupt preparers

The batch has no fold. The script forms the messages and entries of the corrupt preparers from the zeros that it has named, and serves the honest ones. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
namespace Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {β : Type}

variable (Y) in
/-- Zeros for all named values, and for all hidden ones. -/
def blankGround : Y.Ground := ⟨⟨0, 0, 0⟩, blankKnown Y, blankOffer Y, 0, fun _ => {}⟩
section Script
variable (U : Sets p.Party p.f) (b : Name) (K : Finset Name)
/-- Runs `f` for each honest preparer. -/
def honest (f : p.Party → Y.Player C (Option β)) : Y.Player C (p.Party → Option β) := gather f (X.crew b \ C).toList fun _ => none
/-- The entry that the script forms for a corrupt preparer. -/
def ownEntry (u : Y.Sight) (j : p.Party) : (Y.tallying C).Entry := entered C U (blankGround Y) b (fun _ _ _ _ => 0, fun _ _ _ => 0) u j
/-- The tally on the view `u`, with the commitments `h` of the honest preparers. -/
def tallyBeside (u : Y.Sight) (h : p.Party → Option Y.Dg) : Y.Player C Unit := do
  let c : p.Party → Option Y.Dg ← gather (fun j => turn (.ask (.inr (.commit u.last j (ownEntry U b u j) 0)))) (X.crew b ∩ C).toList fun _ => none
  let ρ : Option Y.Dg ← turn (.ask (.inr (.root u.last fun j => if j ∈ X.crew b then (if j ∈ C then c j else h j) else none)))
  let e ← honest b fun j => turn (.root j b (ρ.getD u.last))
  let _ ← honest b fun j => turn (.list j b fun l => if l ∈ C then (ownEntry U b u l, 0) else (e l).getD 0)
/-- The one reply and the tally. -/
def replyBeside (g : Y.Dg) (y : Y.Reply) : Y.Player C Unit := do
  let a : Option (Y.Dg × Y.Coins) ← turn (.ask (.inl (.step 1 g y)))
  let x ← honest b fun j => turn (.reply j b y)
  tallyBeside U b (a.elim ⟨g, g, []⟩ fun a => ⟨g, a.1, [(y, a.2)]⟩) fun j => (x j).bind Sum.getRight?
/-- The whole script, from the first state. -/
def playBeside : Y.Player C Unit := do
  prepare b
  let g : Y.Dg := (← turn (.ask (.inl (.name (b, [])))) : Option Y.Dg).getD (Classical.arbitrary _)
  let m ← honest b fun j => turn (.start j b [])
  replyBeside U b g (collect Y b 0 K fun j => (m j).getD (message C U (blankGround Y) b (zeroWords _) ⟨g, g, []⟩ j))
end Script

variable {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {b : Name} {w : World Y C} {ε : ℝ} {μ : Y.Masks} {G : Y.Ground} {u : Y.Sight}
  {K : Finset Name}
theorem sweepHonest {f : p.Party → Y.Player C (Option β)} {I : Finset p.Party → World Y C → Prop} {A : p.Party → _ → Prop} {B : p.Party → Option β → _ → Prop}
    (step : ∀ D w, ∀ j ∈ X.crew b \ C, j ∉ D → I D w → A j (own b w j) →
      Ends {} U N key E (fun x w' => I (insert j D) w' ∧ B j x (own b w' j) ∧ ∀ l ≠ j, own b w' l = own b w l) (f j) w)
    (h : I ∅ w) (h' : ∀ j ∈ X.crew b \ C, A j (own b w j)) : Ends {} U N key E
      (fun m w' => I (X.crew b \ C) w' ∧ (∀ j ∈ X.crew b \ C, B j (m j) (own b w' j)) ∧ ∀ j ∈ C, m j = none) (honest b f) w := by
  refine (ends_all (Inv := fun D m w => I D w ∧ (∀ j ∈ X.crew b \ C, if j ∈ D then B j (m j) (own b w j) else A j (own b w j)) ∧ ∀ j ∈ C, m j = none)
    (fun D m w j hj new h => ?_) ⟨h, by simpa only [notMem_empty, if_false] using h', fun _ _ => rfl⟩).mono
    fun m w h => ⟨h.1, fun j hj => by simpa only [hj, if_true] using h.2.1 j hj, h.2.2⟩
  refine (step D w j hj new h.1 (by simpa only [new, if_false] using h.2.1 j hj)).mono fun x w' k => ⟨k.1, fun l hl => ?_, fun l hl => ?_⟩
  · by_cases c : l = j
    · subst c; simpa using k.2.1
    · simpa only [mem_insert, c, false_or, update_of_ne c, k.2.2 l c] using h.2.1 l hl
  · rw [update_of_ne fun c : l = j => (mem_sdiff.1 hj).2 (c ▸ hl)]; exact h.2.2 l hl
theorem tallyBeside_ends (fine : X.Fine C U.1 ε) (ok : Y.Ok) (like : Alike (blankGround Y) G) (served : Served C U G b E.w u)
    (len : u.said.length = Sight.rounds Y b) (named : u.first.2 = K) (hK : K ⊆ (X.attempts b).toFinset) {h : p.Party → Option Y.Dg} (kept : Kept key b μ G w)
    (none' : Passed b (fun _ => K) ∅ w) (sat : ∀ j ∈ X.crew b \ C, ∃ salt, h j = some (E.hash (.commit u.last j (entered C U G b E.t u j) salt)) ∧
      own b w j = (some (u, .committed), update (fun _ => none) u.last
        (some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, salt, none, False, False, False⟩), .ready)) :
    Ends {} U N key E (fun _ w => Passed b (fun _ => K) (X.crew b \ C) w) (tallyBeside U b u h) w := by
  choose! σ hσ sat using sat
  obtain ⟨first, -, zero⟩ := served_passes fine ok served len
  have mine {j} (hj : j ∈ C) : ownEntry U b u j = entered C U G b E.t u j := (cheater_forms fine like E.w E.w _ _ b u hj).2
  obtain ⟨⟨s, T, br⟩, τ⟩ := w
  refine ends_then (ends_all (Inv := fun D c w => w = ((s, T, br), τ) ∧ ∀ j ∈ D, c j = some (E.hash (.commit u.last j (ownEntry U b u j) 0))) ?_
    ⟨rfl, by simp⟩) ?_
  · rintro D c _ j - - ⟨rfl, hc⟩
    refine on_ask (z := .inr (.commit u.last j (ownEntry U b u j) 0)) nofun ⟨rfl, fun l hl => ?_⟩
    by_cases e : l = j
    · subst e; exact update_self ..
    · rw [update_of_ne e]; exact hc l ((mem_insert.1 hl).resolve_left e)
  rintro c _ ⟨rfl, hc⟩
  refine ends_seq (on_ask (z := .inr (.root u.last fun j => if j ∈ X.crew b then (if j ∈ C then c j else h j) else none)) nofun ?_)
  generalize hρ : (E.g (.inr (.root u.last fun j => if j ∈ X.crew b then (if j ∈ C then c j else h j) else none)) : Y.Dg) = ρ
  let A (j) (o : Option (Y.Sight × Phase) × (Y.Dg → Option (Y.tallying C).commits.Seat) × Firm.Stage) : Prop := o.1 = some (u, .committed) ∧
    (∃ full, o.2.1 u.last = some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, σ j, some ρ, False, False, full⟩) ∧ o.2.2 = .ready
  refine ends_then (sweepHonest (I := fun _ w => Kept key b μ G w ∧ Passed b (fun _ => K) ∅ w) (A := fun j o => o = (some (u, .committed),
    update (fun _ => none) u.last (some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, σ j, none, False, False, False⟩), .ready))
    (B := fun j x o => x = some (entered C U G b E.t u j, σ j) ∧ A j o) ?_ ⟨kept, none'⟩ sat) ?_
  · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
    have seat := congrArg (·.2.1 u.last) o
    simp only [update_self] at seat
    refine on_root (u := u) (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) seat ⟨rfl, id⟩ ?_
    refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, n.first, n.done, n.broken⟩,
      ⟨rfl, congrArg (·.1) o, ⟨τ.Others u.last (X.crew b) j, ?_⟩, congrArg (·.2.2) o⟩, fun l hl => own_seat hl⟩
    simp [own, Committing.State.put]
  rintro e w ⟨⟨kept, none'⟩, got, -⟩
  refine ends_then (sweepHonest (I := fun D w => Kept key b μ G w ∧ Passed b (fun _ => K) D w) (A := A) (B := fun _ _ _ => True) ?_ ⟨kept, none'⟩
    fun j hj => (got j hj).2) fun _ _ h => ends_pure h.1.2
  rintro D ⟨⟨s, T, br⟩, τ⟩ j hj new ⟨k, n⟩ ⟨run, ⟨full, seat⟩, ready⟩
  have L {l} (hl : l ∈ X.crew b) : (if l ∈ C then (ownEntry U b u l, 0) else (e l).getD 0 : Y.Shown C) =
      (entered C U G b E.t u l, if l ∈ C then 0 else σ l) := by
    split_ifs with c
    · rw [mine c]
    · rw [(got l (mem_sdiff.2 ⟨hl, c⟩)).1]; rfl
  refine on_list (k.stands ready) run seat rfl ⟨id, id⟩ ((L (mem_sdiff.1 hj).1).trans (by rw [if_neg (mem_sdiff.1 hj).2]))
    (hρ.symm.trans (congrArg (fun x => E.hash (.root u.last x)) (funext fun l => ?_))) ((sum_congr rfl fun l hl => by rw [L hl]).trans (zero E.t)) ?_
  · dsimp only
    by_cases hl : l ∈ X.crew b
    · rw [if_pos hl, if_pos hl, L hl]
      by_cases c : l ∈ C
      · rw [if_pos c, if_pos c, hc l (mem_inter.2 ⟨hl, c⟩), mine c]
      · rw [if_neg c, if_neg c]; exact hσ l (mem_sdiff.2 ⟨hl, c⟩)
    · rw [if_neg hl, if_neg hl]
  · simp only [closing, named]
    refine ⟨⟨⟨k.known, k.offers, Eq.trans ?_ k.ground, k.string, k.true⟩, n.step (K := fun _ => K) new ready hK ?_⟩, trivial,
      fun l hl => (own_seat hl).trans ((own_put hl).trans ?_)⟩
    · simp only [groundOf, Front.at', (note_pass ..).1]
    · rw [Breaks, named]
      exact or_iff_right fun ⟨a, ha, ne⟩ => ne ((first a ha).trans (k.true a ha).symm)
    · simp only [own, (note_pass s.1 j b K).2 l hl]
theorem replyBeside_ends (fine : X.Fine C U.1 ε) (ok : Y.Ok) (like : Alike (blankGround Y) G) (flat : Y.blocks b = none) (hK : K ⊆ (X.attempts b).toFinset)
    {g : Y.Dg} (kept : Kept key b μ G w) (none' : Passed b (fun _ => K) ∅ w)
    (talk : ∀ j ∈ X.crew b \ C, own b w j = (some (⟨g, g, []⟩, .talking), fun _ => none, .ready)) :
    Ends {} U N key E (fun _ w => Passed b (fun _ => K) (X.crew b \ C) w) (replyBeside U b g (collect Y b 0 K (message C U G b E.w ⟨g, g, []⟩))) w := by
  obtain ⟨⟨s, T, br⟩, τ⟩ := w
  have one : Sight.rounds Y b = 1 := by simp [Sight.rounds, flat]
  have served (a z) := Served.reply (C := C) (U := U) (G := G) (b := b) (w := E.w) K a z (.start g g) (by simp [one]) hK
  have due := takes_collect (u := ⟨g, g, []⟩) (by simp [one]) hK (message C U G b E.w ⟨g, g, []⟩)
  have named (a z) : (⟨g, a, [(collect Y b 0 K (message C U G b E.w ⟨g, g, []⟩), z)]⟩ : Y.Sight).first.2 = K := rfl
  have level (v) : collect Y b 0 K (message C U G b E.w ⟨g, g, []⟩) ≠ .level v := nofun
  simp only [List.length_nil, List.nil_append] at served due
  generalize collect Y b 0 K (message C U G b E.w ⟨g, g, []⟩) = y at served due named level
  refine ends_seq (on_ask (z := .inl (.step 1 g y)) nofun ?_)
  let z : Y.Dg × Y.Coins := E.g (.inl (.step 1 g y))
  let u' : Y.Sight := ⟨g, z.1, [(y, z.2)]⟩
  have next : E.next {} ⟨g, g, []⟩ y = u' := by simp only [Fixed.next, Fixed.coins]; rw [hashed_all]; rfl
  refine ends_then (sweepHonest (I := fun _ w => Kept key b μ G w ∧ Passed b (fun _ => K) ∅ w)
    (A := fun _ o => o = (some (⟨g, g, []⟩, .talking), fun _ => none, .ready))
    (B := fun j x o => ∃ salt, x.bind Sum.getRight? = some (E.hash (.commit u'.last j (entered C U G b E.t u' j) salt)) ∧ o = (some (u', .committed),
      update (fun _ => none) u'.last (some ⟨⟨X.crew b, univ, u'.name⟩, entered C U G b E.t u' j, salt, none, False, False, False⟩), .ready))
    ?_ ⟨kept, none'⟩ talk) fun x w h => tallyBeside_ends (u := u') fine ok like (served _ _) one.symm (named _ _) hK h.1.1 h.1.2 h.2.1
  rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
  refine on_last (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) due (fun c => c.1.elim level) one.le trivial hj (congrFun (congrArg (·.2.1) o) _)
    fun salt => ?_
  dsimp only
  rw [next, k.ground]
  refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, n.first, n.done, n.broken⟩, ⟨salt, rfl, Prod.ext (by simp [own, Track.put])
    (Prod.ext (funext fun κ => ?_) (congrArg (·.2.2) o))⟩, fun l hl => (own_seat hl).trans (own_put hl)⟩
  by_cases c : κ = u'.last
  · subst c; simp [own, Committing.State.put]
  · simpa [own, Committing.State.put, c] using congrArg (·.2.1 κ) o
theorem playBeside_ends (fine : X.Fine C U.1 ε) (ok : Y.Ok) (hk : KeyTest key.2) (flat : Y.blocks b = none) (hK : K ⊆ (X.attempts b).toFinset) :
    Ends {} U N key E (fun _ w => Passed b (fun _ => K) (X.crew b \ C) w) (playBeside U b K) (World.first Y C) := by
  refine ends_then (prepare_ends fine.ok hk b) ?_
  rintro _ ⟨⟨s, T, br⟩, τ⟩ ⟨μ, h⟩
  obtain rfl : T = _ := h.track
  have kept : Kept key b μ (groundOf key s (blankKnown Y) (blankOffer Y, μ)) ((s, _, br), τ) :=
    @id (Kept key b μ _ ((s, { known := some (blankKnown Y), offers := update (fun _ => none) b (some (blankOffer Y, μ)) }, br), τ))
    ⟨rfl, by simp, rfl, by simp, h.true⟩
  have like : Alike (blankGround Y) (groundOf key s (blankKnown Y) (blankOffer Y, μ)) := ⟨rfl, rfl, fun a => (h.zero a).1.symm, fun a => (h.zero a).2.symm⟩
  generalize groundOf key s (blankKnown Y) (blankOffer Y, μ) = G at kept like
  refine ends_seq (on_ask (z := .inl (.name (b, []))) (fun _ _ e => by cases e; simp) ?_)
  refine ends_then (sweepHonest (I := fun _ w => Kept key b μ G w ∧ Passed b (fun _ => K) ∅ w) (A := fun j o => o = (none, fun _ => none, .ready))
    (B := fun j x o => x = some (message C U G b E.w (E.opening b []) j) ∧ o = (some (E.opening b [], .talking), fun _ => none, .ready)) ?_
    ⟨kept, by simp [show s.1.chosen = _ from h.chosen], by simp, by simpa using h.whole⟩ fun j hj => ?_) fun m w h => ?_
  · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
    refine on_start (k.stands (congrArg (·.2.2) o)) ⟨congrArg (·.1) o, k.string⟩ ?_
    rw [if_pos trivial, k.ground]
    exact ⟨⟨⟨k.known, k.offers, k.ground, by simp, k.true⟩, n.first, n.done, n.broken⟩, ⟨rfl, Prod.ext (by simp [own, Track.put]) (congrArg (·.2) o)⟩,
      fun l hl => by simp [own, Track.put, hl]⟩
  · exact Prod.ext rfl (Prod.ext (by simp only [own, show τ = _ from h.tallies]; rfl) (h.ready j hj))
  · rw [collect_congr (m' := message C U G b E.w (E.opening b [])) fun j hj => ?_]
    · exact replyBeside_ends (g := (E.opening b []).name) fine ok like flat hK h.1.1 h.1.2 fun j hj => (h.2.1 j hj).2
    · by_cases c : j ∈ C
      · rw [h.2.2 j c]; exact (cheater_forms fine like _ _ E.t E.t b _ c).1
      · rw [(h.2.1 j (mem_sdiff.2 ⟨hj, c⟩)).1]; rfl
end Run
open Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- **The run comes to a pass beside corrupt preparers.** Take a batch with no fold, any corrupt set inside the `f` named holders, a set `K` of attempts and a key that passes its test.
Whatever the oracles of the game below answer, the script ends in a run that is not broken, and all honest preparers have passed with the set `K`. -/
theorem run_plays_beside {ε : ℝ} {U : Sets p.Party p.f} (fine : X.Fine C U.1 ε) (ok : Y.Ok) {key : Key} (hk : KeyTest key.2) {b : Name}
    (flat : Y.blocks b = none) {K : Finset Name} (hK : K ⊆ (X.attempts b).toFinset) (N : ℕ) (G : Controls.Fix X) :
    ∀ y ∈ (fixed G.all (ran U N key (playBeside (Y := Y) (C := C) U b K))).support, let (_, s, _, broken) := y
      ¬ broken ∧ s.1.chosen b = some K ∧ ∀ j ∈ X.crew b \ C, s.1.stage j b = .passed := by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew b \ C) by
    have := Passes.wide fine.ok U.2 (b := b); have := le_card_sdiff C (X.crew b); have := card_le_card fine.sub; have := fine.card; omega)
  have := Ends.ranBy (r := {}) (U := U) (N := N) (G := G) (P := fun _ s => ¬ s.2.2 ∧ s.1.1.chosen b = some K ∧ ∀ j ∈ X.crew b \ C, s.1.1.stage j b = .passed)
    fun _ _ => (playBeside_ends fine ok hk flat hK).mono fun _ _ h => by
      obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j₀ h₀).1
      obtain ⟨_, -, rfl⟩ := h.first K₁ e
      exact ⟨fun c => (h.broken.1 c).elim fun _ x => x.2 e, e, fun j hj => (h.done j hj).2 e⟩
  rwa [ranBy_all] at this
/-- **The premises are met** on the row among 4 holders with a stock key, where all four prepare and one of them is corrupt. -/
theorem run_plays_beside_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course) (U : Sets p.Party p.f) (key : Key)
    (b : Name), p.N = 4 ∧ p.f = 1 ∧ X.Fine U.1 U.1 (MoulinCores.bits 256) ∧ RunMet Y ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Y.blocks b = none ∧
      X.attempts b ≠ [] ∧ #(X.crew b ∩ U.1) = 1 := by
  obtain ⟨p, -, X, _, _, Y, U, key, b, a, j, l, hN, hf, -, hY, ok, hs, hk, n, ha, -⟩ := four_met 4 (.inr rfl)
  have all : X.crew b = univ := eq_univ_of_card _ (by simp [n, hN])
  exact ⟨p, X, _, _, Y, U, key, b, hN, hf, ok, hY, hs, hk, by rw [hY.folds, if_neg (by omega)], List.ne_nil_of_mem ha, by rw [all, univ_inter, U.2, hf]⟩

end RobustTables.Witness
