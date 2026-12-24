import RobustTables.Witness.BothFrame
import RobustTables.Witness.BothFalse
import RobustTables.Witness.Run.Rounds

/-! # Accounts beside the run: a script up to a tally that fails on a false `e_u` -/
noncomputable section
namespace RobustTables.Witness.Falsely
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Tallying Committing)
open RobustTables.Both (Fns Hid Records recordOf)
open RobustTables.Sworn (Keys)
open Run (Fixed Stands Kept collect message entered trueReply prepare groundOf blankKnown blankOffer)
open Joined (State Ends ends_pure ends_seq ends_then ends_map call' play' lifted fixedOf into outOf on_turn)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {β : Type}

/-! ## A list that does not sum to zero -/
/-- On a list that holds its entry and does not sum to zero, the party fails. -/
theorem on_fail {Y : X.Course} {r U N key} {E : Fixed Y C} {s T br τ j b k o} {u : Y.Sight} (h : Stands s T j b k o) (run : T.runs j b = some (u, .committed))
    {x : (Y.tallying C).commits.Seat} (seat : τ.seat u.last j = some x) {ρ : Y.Dg} {P} {L : p.Party → Y.Shown C} (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone)
    (own : L j = (x.m, x.salt)) (rings : () ∈ x.frame.rings) (off : ∑ l ∈ x.frame.P, (L l).1 () ≠ 0)
    (nx : P (some False) ((s, T.put j b u .over, br), τ.put u.last j { x with listed := True })) :
    Run.Ends r U N key E P (Run.turn (.list j b L)) ((s, T, br), τ) := Run.ends_turn (x := .list j b L) fun z hz => by
  simp only [Run.runningBy, running, h.onBatch, run, lawWith_map] at hz
  erw [Run.law_tally] at hz
  simp only [Tallying.steps, Committing.State.test, seat, root, if_pos new, ← own, update_eq_self, fixed_map, Committing.fits, fixed_bind, fixed_call, fixed_pure,
    PMF.pure_bind, PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
  have no (A : Prop) (B : Prop) : ((A ∧ ∀ c ∈ x.frame.rings, ∑ l ∈ x.frame.P, (L l).1 c = 0) ∧ B) = False := eq_false fun e => off (e.1.2 _ rings)
  simp only [no]
  simpa [Run.closing, root] using nx

/-! ## The script -/
/-- The reply with 1 added at the place `c` of the attempt `a`. -/
def raise {Y : X.Course} (a : Name) (c : Fin 256) : Y.Reply → Y.Reply | .first e K => .first (e + bump a c) K | y => y
/-- A step of a run or a call of its oracles. Nothing stands for a refusal. -/
def step {γ : Type} (x : J.R.Turn C) (f : x.Reply → Option γ) : J.Player C (Option γ) := (·.bind f) <$> play' (.inr x)
/-- Runs `f` for each preparer. -/
def all (b : Name) (f : p.Party → J.Player C (Option β)) : J.Player C (p.Party → Option β) := Joined.gather f (X.crew b).toList fun _ => none
/-- The batch, the known streams and all starts. Then the coordinator decodes `e_u`, adds 1 at one place and sends this reply to all. It forms the root from all commitments, takes all
reveals and hands the list to `j`. It gives the record of `j` as it has seen it, and the verdict of `j`. -/
def opening (b : Name) (j : p.Party) (a : Name) (c : Fin 256) : J.Player C (J.Record × Option Prop) := do
  let _ ← lifted (prepare b)
  call' (.fix {} 0)
  let g : J.R.Dg := (← step (.ask (.inl (.name (b, [])))) id).getD (Classical.arbitrary _)
  let sent ← all b fun i => step (.start i b []) id
  let m (i : p.Party) : J.R.Msg := (sent i).getD fun | .inl _ => 0 | .inr _ => 0
  let y := raise a c (collect J.R b 0 ∅ m)
  let z : J.R.Dg × J.R.Coins := (← step (.ask (.inl (.step 1 g y))) id).getD (g, 0)
  let h ← all b fun i => step (.reply i b y) (·.bind Sum.getRight?)
  let ρ : J.R.Dg := (← step (.ask (.inr (.root z.1 fun i => if i ∈ X.crew b then h i else none))) id).getD g
  let e ← all b fun i => step (.root i b ρ) id
  let v ← step (.list j b fun i => (e i).getD 0) id
  pure (⟨⟨g, z.1, [(y, z.2)]⟩, [(⟨g, g, []⟩, m j)], (e j).map (·.1 ())⟩, v)

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {b : Name} {u : State J C} {k : Keys J.Y} {ε : ℝ}
theorem on_step {E} (hE : fixedOf w g = E) {γ : Type} {x : J.R.Turn C} {f : x.Reply → Option γ} {P : Option γ → State J C → Keys J.Y → Prop} {s K O}
    (h : Run.Ends {} U Q key E (fun r v => P (f r) (into v, recordOf E.g K x r, O) k) (Run.turn x) (outOf s)) :
    Ends U w Q key g t P (step x f) (s, K, O) k := ends_map (on_turn (hE ▸ h))
theorem next_eq (E : Fixed J.R C) (v : J.R.Sight) (y) : E.next {} v y = let z : J.R.Dg × J.R.Coins := E.g (.inl (.step (v.said.length + 1) v.last y))
    { v with last := z.1, said := v.said ++ [(y, z.2)] } := by
  unfold Fixed.next Fixed.coins
  rw [Run.hashed_all]
/-- What a step of `j` changes: its run, its seats, its stage and its record. -/
def own (b : Name) (u : State J C) (j : p.Party) := (Run.own b (outOf u.1) j, u.2.1 j b)
theorem sweep {f : p.Party → J.Player C (Option β)} {I : State J C → Keys J.Y → Prop} {A : p.Party → _ → Prop} {B : p.Party → Option β → _ → Prop}
    (one : ∀ u k, ∀ j ∈ X.crew b, I u k → A j (own b u j) →
      Ends U w Q key g t (fun x u' k' => I u' k' ∧ B j x (own b u' j) ∧ ∀ l ≠ j, own b u' l = own b u l) (f j) u k)
    (h : I u k) (h' : ∀ j ∈ X.crew b, A j (own b u j)) :
    Ends U w Q key g t (fun m u' k' => I u' k' ∧ ∀ j ∈ X.crew b, B j (m j) (own b u' j)) (all b f) u k := by
  refine (Joined.ends_all (Inv := fun D m u k => I u k ∧ ∀ j ∈ X.crew b, if j ∈ D then B j (m j) (own b u j) else A j (own b u j)) (fun D m u k j hj new h => ?_)
    ⟨h, by simpa using h'⟩).mono fun m u k h => ⟨h.1, fun j hj => by simpa [hj] using h.2 j hj⟩
  refine (one u k j hj h.1 (by simpa [new] using h.2 j hj)).mono fun x u' k' e => ⟨e.1, fun l hl => ?_⟩
  by_cases c : l = j
  · subst c; simpa using e.2.1
  · simpa [c, e.2.2 l c] using h.2 l hl
/-- What all steps keep: the values of the batch, a run that is not broken, the named streams and the keys. -/
structure Calm (key : Key) (b : Name) (μ : J.R.Masks) (G : J.R.Ground) (k₀ : Keys J.Y) (u : State J C) (k : Keys J.Y) : Prop where
  (kept : Kept key b μ G (outOf u.1)) (whole : ¬ u.1.1.2.2) (oath : u.2.2 = { fixed := some ({}, 0) }) (keys : k = k₀)
/-- The hidden piece of the blind times the weight of the place is not zero, on each first reply. -/
def Weighty (E : Fixed J.R C) (b a : Name) (c : Fin 256) : Prop := ∀ y, let u := E.next {} (E.opening b []) y; E.t.2 u.name () none * u.weight a c ≠ 0
/-- The end of the script. The reply was false, `j` has failed, the run is not broken, and its record holds one message. All preparers have revealed under the root of their true
commitments, the record holds the entry of `j`, and the entries do not sum to zero. -/
structure Failed (E : Fixed J.R C) (b : Name) (j : p.Party) (a : Name) (r : J.Record × Option Prop) (s : J.Inside C) (K : Records J) : Prop where
  false : r.1.now.first.1 a ≠ (s.1.1.2.2.nonces a).reply
  verdict : r.2 = some False
  whole : ¬ s.1.2.2
  record : K j b = some r.1 ∧ r.1.said.length = 1
  shown : ∃ L : p.Party → J.R.Shown C, let κ := r.1.now.last
    (∀ i ∈ X.crew b, ∃ x, s.2.1.seat κ i = some x ∧ (x.m, x.salt) = L i ∧
      x.root = some (E.hash (.root κ fun l => if l ∈ X.crew b then some (E.hash (.commit κ l (L l).1 (L l).2)) else none))) ∧
    r.1.entry = some ((L j).1 ()) ∧ ∑ i ∈ X.crew b, (L i).1 () ≠ 0

theorem opening_ends (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (hk : KeyTest key.2) (flat : J.R.blocks b = none) (free : ∀ i ∈ X.crew b, i ∉ C) {j a c}
    (hj : j ∈ X.crew b) (ha : a ∈ X.attempts b) (heavy : Weighty (fixedOf w g) b a c) :
    Ends U w Q key g t (fun r u k' => Failed (fixedOf w g) b j a r u.1 u.2.1 ∧ u.2.2 = { fixed := some ({}, 0) } ∧ k' = k) (opening b j a c) (State.first J C) k := by
  refine ends_seq (Joined.ends_lifted (Joined.plain_prepare b) ((Run.prepare_ends fine.ok hk b).mono ?_))
  rintro _ ⟨⟨s, T, br⟩, τ⟩ ⟨μ, h⟩
  obtain rfl : T = _ := h.track
  have kept : Kept key b μ (groundOf key s (blankKnown J.R) (blankOffer J.R, μ)) ((s, _, br), τ) :=
    @id (Kept key b μ _ ((s, { known := some (blankKnown J.R), offers := update (fun _ => none) b (some (blankOffer J.R, μ)) }, br), τ))
    ⟨rfl, by simp, rfl, by simp, h.true⟩
  have blank : (groundOf key s (blankKnown J.R) (blankOffer J.R, μ)).offer.blinds = 0 := rfl
  generalize groundOf key s (blankKnown J.R) (blankOffer J.R, μ) = G at kept blank
  obtain ⟨E, hE⟩ : ∃ E, fixedOf w g = E := ⟨_, rfl⟩
  rw [hE] at heavy
  rw [show Failed (fixedOf w g) = Failed E by rw [hE]]
  let u₀ := E.opening b []
  refine ends_seq (Joined.on_fix (ends_seq (on_step hE (Run.on_ask (z := .inl (.name (b, []))) (fun _ _ e => by cases e; simp) ?_))))
  refine ends_then (sweep (I := Calm key b μ G k) (A := fun _ o => o = ((none, fun _ => none, .ready), none))
    (B := fun i x o => x = some (message C U G b E.w u₀ i) ∧ o = ((some (u₀, .talking), fun _ => none, .ready), some ⟨u₀, [(u₀, message C U G b E.w u₀ i)], none⟩)) ?_
    ⟨kept, h.whole, rfl, rfl⟩ fun i hi => ?_) ?_
  · rintro ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ _ i hi ⟨n, whole, oath, rfl⟩ o
    refine on_step hE (Run.on_start (n.stands (congrArg (·.1.2.2) o)) ⟨congrArg (·.1.1) o, n.string⟩ ?_)
    rw [if_pos trivial, n.ground]
    exact ⟨⟨⟨n.known, n.offers, n.ground, by simp, n.true⟩, whole, oath, rfl⟩, ⟨rfl, Prod.ext (Prod.ext (by simp [own, Run.own, Track.put, u₀]) (congrArg (·.1.2) o))
      (by simp [own, recordOf, u₀, Fixed.opening])⟩, fun l hl => by simp [own, Run.own, Track.put, recordOf, hl]⟩
  · exact Prod.ext (Prod.ext rfl (Prod.ext (by simp only [own, Run.own, show τ = _ from h.tallies]; rfl) (h.ready i (mem_sdiff.2 ⟨hi, free i hi⟩)))) rfl
  rintro sent ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ _ ⟨calm, got⟩
  dsimp only
  generalize hm : (fun i => (sent i).getD fun | .inl _ => 0 | .inr _ => 0 : p.Party → J.R.Msg) = m
  have hm' : ∀ i ∈ X.crew b, m i = message C U G b E.w u₀ i := fun i hi => by rw [← hm]; dsimp only; rw [(got i hi).1]; rfl
  generalize hy : raise a c (collect J.R b 0 ∅ m) = y
  let u₁ := E.next {} u₀ y
  have due : u₀.Takes b y := by rw [← hy]; exact ⟨rfl, empty_subset _⟩
  have go : ¬ E.Stops {} u₀ y := fun e => e.1.elim fun _ e => by rw [← hy] at e; cases e
  have first : ∀ a' ∈ X.attempts b, u₁.first.1 a' = trueReply G.under a' + bump a c a' := fun a' h => by
    rw [Run.collect_congr hm'] at hy
    subst hy
    exact funext fun c' => congrArg (· + bump a c a' c') (Run.decodes_first (u := u₀) fine.ok.rings ok.twice (ok.layout b) rfl j h c')
  have eq : u₁ = ⟨E.g (.inl (.name (b, []))), (E.g (.inl (.step 1 (E.g (.inl (.name (b, [])))) y))).1, [(y, (E.g (.inl (.step 1 (E.g (.inl (.name (b, [])))) y))).2)]⟩ :=
    next_eq E u₀ y
  refine ends_seq (on_step hE (Run.on_ask (z := .inl (.step 1 _ y)) nofun ?_))
  refine ends_then (sweep (I := Calm key b μ G k) (A := fun i o => o = ((some (u₀, .talking), fun _ => none, .ready), some ⟨u₀, [(u₀, message C U G b E.w u₀ i)], none⟩))
    (B := fun i x o => ∃ salt, x = some (E.hash (.commit u₁.last i (entered C U G b E.t u₁ i) salt)) ∧ o = ((some (u₁, .committed), update (fun _ => none) u₁.last
      (some ⟨⟨X.crew b, univ, u₁.name⟩, entered C U G b E.t u₁ i, salt, none, False, False, False⟩), .ready), some ⟨u₁, [(u₀, message C U G b E.w u₀ i)], none⟩)) ?_
    calm fun i hi => (got i hi).2) ?_
  · rintro ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ _ i hi ⟨n, whole, oath, rfl⟩ o
    refine on_step hE (Run.on_last (n.stands (congrArg (·.1.2.2) o)) (congrArg (·.1.1) o) due go (by simp [Sight.rounds, flat]) trivial
      (mem_sdiff.2 ⟨hi, free i hi⟩) (congrFun (congrArg (·.1.2.1) o) _) fun salt => ?_)
    have old : K i b = some ⟨u₀, [(u₀, message C U G b E.w u₀ i)], none⟩ := congrArg (·.2) o
    dsimp only
    rw [n.ground]
    refine ⟨⟨⟨n.known, n.offers, n.ground, n.string, n.true⟩, whole, oath, rfl⟩, ⟨salt, rfl, Prod.ext (Prod.ext (by simp [own, Run.own, Track.put, u₁])
      (Prod.ext (funext fun κ => ?_) (congrArg (·.1.2.2) o))) ?_⟩, fun l hl => Prod.ext ((Run.own_seat hl).trans (Run.own_put hl)) (by simp [own, recordOf, old, hl])⟩
    · by_cases e : κ = u₁.last
      · subst e; simp [own, Run.own, Committing.State.put, u₁]
      · simpa [own, Run.own, Committing.State.put, e, show (E.next {} u₀ y).last = u₁.last from rfl] using congrArg (·.1.2.1 κ) o
    · simp [own, recordOf, old, u₁, next_eq]
  rintro h ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ _ ⟨calm, sat⟩
  choose! σ hσ sat using sat
  refine ends_seq (on_step hE (Run.on_ask (z := .inr _) nofun ?_))
  dsimp only [id, Option.getD_some]
  generalize hρ : (E.g (.inr (.root _ fun i => if i ∈ X.crew b then h i else none)) : J.R.Dg) = ρ
  have top : ρ = E.hash (.root u₁.last fun l => if l ∈ X.crew b then some (E.hash (.commit u₁.last l (entered C U G b E.t u₁ l) (σ l))) else none) := by
    rw [← hρ, eq]
    refine congrArg (fun x => E.hash (.root _ x)) (funext fun l => ?_)
    split_ifs with hl
    exacts [by rw [← eq]; exact hσ l hl, rfl]
  refine ends_then (sweep (I := Calm key b μ G k) (A := fun i o => o = ((some (u₁, .committed), update (fun _ => none) u₁.last
      (some ⟨⟨X.crew b, univ, u₁.name⟩, entered C U G b E.t u₁ i, σ i, none, False, False, False⟩), .ready), some ⟨u₁, [(u₀, message C U G b E.w u₀ i)], none⟩))
    (B := fun i x o => x = some (entered C U G b E.t u₁ i, σ i) ∧ o.1.1 = some (u₁, .committed) ∧
      (∃ full, o.1.2.1 u₁.last = some ⟨⟨X.crew b, univ, u₁.name⟩, entered C U G b E.t u₁ i, σ i, some ρ, False, False, full⟩) ∧ o.1.2.2 = .ready ∧
      o.2 = some ⟨u₁, [(u₀, message C U G b E.w u₀ i)], some (entered C U G b E.t u₁ i ())⟩) ?_ calm sat) ?_
  · rintro ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ _ i hi ⟨n, whole, oath, rfl⟩ o
    have seat := congrArg (·.1.2.1 u₁.last) o
    have old : K i b = some ⟨u₁, [(u₀, message C U G b E.w u₀ i)], none⟩ := congrArg (·.2) o
    simp only [update_self] at seat
    refine on_step hE (Run.on_root (u := u₁) (n.stands (congrArg (·.1.2.2) o)) (congrArg (·.1.1) o) seat ⟨rfl, id⟩ ?_)
    refine ⟨⟨⟨n.known, n.offers, n.ground, n.string, n.true⟩, whole, oath, rfl⟩, ⟨rfl, congrArg (·.1.1) o, ⟨τ.Others u₁.last (X.crew b) i, ?_⟩, congrArg (·.1.2.2) o,
      by simp [own, recordOf, old]⟩, fun l hl => Prod.ext (Run.own_seat hl) (by simp [own, recordOf, old, hl])⟩
    simp [own, Run.own, Committing.State.put]
  rintro e ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ _ ⟨⟨n, whole, oath, rfl⟩, got⟩
  obtain ⟨mine, run, ⟨full, seat⟩, ready, record⟩ := got j hj
  have L {l} (hl : l ∈ X.crew b) : (e l).getD 0 = (entered C U G b E.t u₁ l, σ l) := by rw [(got l hl).1]; rfl
  have off : ∑ l ∈ X.crew b, entered C U G b E.t u₁ l () ≠ 0 := by
    rw [false_sum fine ok flat blank ha first]
    exact neg_ne_zero.2 (heavy y)
  refine ends_seq (on_step hE (on_fail (u := u₁) (n.stands ready) run seat rfl ⟨id, id⟩ (L hj) (mem_univ _) ?_ (ends_pure ⟨?_, oath, rfl⟩)))
  · rwa [sum_congr rfl fun l hl => by rw [L hl]]
  rw [← eq, (congrFun hm j).trans (hm' j hj), mine]
  refine ⟨fun e => ?_, rfl, whole, ⟨record, rfl⟩, fun i => (entered C U G b E.t u₁ i, σ i), fun i hi => ?_, rfl, off⟩
  · have : (1 : Short) = 0 := by simpa [bump] using congrFun ((first a ha).symm.trans (e.trans (n.true a ha))) c
    exact absurd this (by decide)
  · by_cases e : i = j
    · subst e
      exact ⟨⟨⟨X.crew b, univ, u₁.name⟩, entered C U G b E.t u₁ i, σ i, some ρ, True, False, full⟩, by simp only [Committing.State.put, update_self], rfl, congrArg some top⟩
    · obtain ⟨-, -, ⟨full, seat⟩, -⟩ := got i hi
      exact ⟨⟨⟨X.crew b, univ, u₁.name⟩, entered C U G b E.t u₁ i, σ i, some ρ, False, False, full⟩,
        by simp only [Committing.State.put, update_self, update_apply, if_neg e]; exact seat, rfl, congrArg some top⟩

end RobustTables.Witness.Falsely
