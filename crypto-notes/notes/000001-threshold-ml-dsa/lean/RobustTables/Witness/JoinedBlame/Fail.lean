import RobustTables.Witness.JoinedBlame.FailAccounts

/-! # Blame with joined accounts and the run on messages: a failed check is played -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (hand wider Record Matter Board sourcesOf flat Allowed Net Dossier ending noted fails joinedRun)
open RobustTools (Checks Accounting Committing Lies veil only holding)
open RobustTables.Knitting (Fns Hid Records more keysIn boardOf worldOf statedOf recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name}
set_option linter.unusedSectionVars false
namespace Failing
open Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer own_put own_seat)
variable {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {μ : J.R.Masks} {G : J.R.Ground} {T : Lines J C} {L : Finset Name} {N : J.Net (player T).σ}

variable (g n) in
/-- The first view of the run. -/
abbrev first : J.R.Sight := ⟨g (.inl (.inr (.inl (.name (n, []))))), g (.inl (.inr (.inl (.name (n, []))))), []⟩
variable (g n) in
/-- The view after the reply `y`. -/
abbrev second (y : J.R.Reply) : J.R.Sight := let z : J.R.Dg × J.R.Coins := g (.inl (.inr (.inl (.step 1 (first g n).last y)))); ⟨(first g n).name, z.1, [] ++ [(y, z.2)]⟩
variable (U w g n G L T) in
/-- The messages `a` of round 1 and the honest reveals `E` of the run. -/
def Sent (a : p.Party → J.R.Msg) (E : p.Party → Option (J.R.Shown C)) : Prop := (∀ j ∈ X.crew n ∩ C, a j = T.say j) ∧ ∀ j ∈ X.crew n \ C,
  a j = message C U G n w.1 (first g n) j ∧ ∃ σ, E j = some (entered C U G n w.2 (second g n (replyTo n L (first g n) a)) j, σ)
variable (U w g n G L T) in
/-- The reveals of the cheaters open their commitments, and the entries do not sum to zero. -/
def Spoils : Prop := ∀ a E, Sent U w g n G T L a E → let y := replyTo n L (first g n) a
  (∀ j ∈ X.crew n ∩ C, (fixedOf w g).hash (.commit (second g n y).last j (T.reveal E j) 0) = T.commit y j) ∧
    ∑ j ∈ X.crew n \ C, ((E j).getD default).1 () + ∑ j ∈ X.crew n ∩ C, T.reveal E j () ≠ 0
variable (U w g key n μ G L O b N) in
/-- After the reveal the entries do not sum to zero, and each honest preparer holds the view and the record of the clerk. -/
def Shown' (r : (Event p ⊕ J.Dossier C) × J.Net (player T).σ) (u : State J C) (b' : Keys J.Y) : Prop := ∃ y, r = (.inr y, N) ∧ b' = b ∧ ∑ l ∈ X.crew n, (y.list l).1 () ≠ 0 ∧
  y.said.length = 1 ∧ (∃ a E, Sent U w g n G T L a E ∧ ∀ j ∈ X.crew n ∩ C, y.record j = ⟨second g n (replyTo n L (first g n) a), [(first g n, T.say j)], some (T.reveal E j ())⟩) ∧
  Still key n μ G L O b u b ∧ ∀ j ∈ X.crew n \ C, u.2.1 j n = some (y.record j) ∧ (Run.own n (outOf u.1) j).1 = some (y.view, .committed) ∧
    (Run.own n (outOf u.1) j).2.2 = .ready ∧ ∃ x ρ, (Run.own n (outOf u.1) j).2.1 y.view.last = some x ∧ x.root = some ρ ∧ ¬ x.listed ∧ ¬ x.gone ∧ y.list j = (x.m, x.salt) ∧
      x.frame = ⟨X.crew n, univ, y.view.name⟩
/-- A seat in the tally on the view `v`. -/
abbrev seatAt (n : Name) (v : J.R.Sight) (m : (J.R.tallying C).commits.Entry) (s : Salt) (ρ : Option J.R.Dg) (full : Prop) : (J.R.tallying C).commits.Seat :=
  ⟨⟨X.crew n, univ, v.name⟩, m, s, ρ, False, False, full⟩
/-- Root and reveal. -/
theorem revealed' (spoils : Spoils U w g n G T L) {v : J.R.Sight} {a : p.Party → J.R.Msg} (hv : second g n (replyTo n L (first g n) a) = v) (ha : ∀ j ∈ X.crew n ∩ C, a j = T.say j)
    (hm : ∀ j ∈ X.crew n \ C, a j = message C U G n w.1 (first g n) j) {σ : p.Party → Salt} {c : p.Party → Option J.R.Dg}
    (hσ : ∀ j ∈ X.crew n \ C, c j = some ((fixedOf w g).hash (.commit v.last j (entered C U G n w.2 v j) (σ j))))
    (told' : ∀ j ∈ X.crew n ∩ C, c j = some (T.commit (replyTo n L (first g n) a) j)) {u : State J C} (st : Still key n μ G L O b u b) (sat : ∀ j ∈ X.crew n \ C, mine n u j =
      ((some (v, .committed), update (fun _ => none) v.last (some (seatAt n v (entered C U G n w.2 v j) (σ j) none False)), .ready), some ⟨v, [(first g n, a j)], none⟩)) :
    Ends U w Q key g t (Shown' U w key g n O b μ G L N) (reveals (player T) n v ([] ++ [(first g n, a)]) (fun j => (c j).getD default) N) u b := by
  generalize hen : entered C U G n w.2 v = en at hσ sat
  generalize hu : first g n = u₀ at sat ⊢
  rw [reveals]
  refine ends_seq (ask' (z := .inr (.root v.last fun l => if l ∈ X.crew n then some ((c l).getD default) else none)) (fun _ _ q => nomatch q) ?_)
  generalize (fixedOf w g).g (.inr (.root v.last fun l => if l ∈ X.crew n then some ((c l).getD default) else none)) = ρ
  change J.R.Dg at ρ
  rw [onward]
  refine ends_then (ends_gather' (N := N) (mine n) (I := Still key n μ G L O b)
    (A := fun j o => o = ((some (v, .committed), update (fun _ => none) v.last (some (seatAt n v (en j) (σ j) none False)), .ready), some ⟨v, [(u₀, a j)], none⟩))
    (c := fun a l => some (T.reveal a l, 0))
    (B := fun j y o => y = some (en j, σ j) ∧ o.1.1 = some (v, .committed) ∧ (∃ full, o.1.2.1 v.last = some (seatAt n v (en j) (σ j) (some ρ) full)) ∧ o.1.2.2 = .ready ∧
      o.2 = some ⟨v, [(u₀, a j)], some (en j ())⟩) (fun _ => rfl) ?_ st sat) ?_
  · rintro j - ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O'⟩ b' ⟨⟨kp, z⟩, e₁, e₂⟩ o
    subst b'
    have rec' : K j n = some ⟨v, [(u₀, a j)], none⟩ := congrArg (·.2) o
    have seat : τ.seat v.last j = some (seatAt n v (en j) (σ j) none False) := (congrArg (·.1.2.1 v.last) o).trans (by simp only [update_self])
    have run : T.runs j n = some (v, .committed) := congrArg (·.1.1) o
    have ready : s.1.stage j n = .ready := congrArg (·.1.2.2) o
    refine ends_map (on_turn (x := .root j n ρ) ?_)
    refine Run.on_root (x := seatAt n v (en j) (σ j) none False) (kp.stands ready) run seat ⟨rfl, id⟩ ?_
    refine ⟨⟨⟨⟨kp.known, kp.offers, kp.ground, kp.string, kp.true⟩, z.first, z.done, z.broken⟩, e₁, rfl⟩, ⟨rfl, congrArg (·.1.1) o, ⟨τ.Others v.last (X.crew n) j, ?_⟩, congrArg (·.1.2.2) o,
      by simp [recordOf, rec']⟩, fun l hl => Prod.ext (own_seat hl) (by simp [recordOf, rec', hl])⟩
    simp [Run.own, Committing.State.put]
  rintro ⟨E, M₃⟩ u₃ b₃ ⟨e, st₃, shown, -, E₀, same, made⟩
  have e' := st₃.2.2
  dsimp only at e
  subst M₃ b₃
  dsimp only at shown same made ⊢
  rw [if_neg fun ⟨j, hj, o⟩ => (split hj).elim (fun x => Option.some_ne_none _ ((made j x).symm.trans o)) fun x => Option.some_ne_none _ ((shown j x).1.symm.trans o)]
  refine ends_then (ends_each (fun _ _ => ()) (I := fun u b' => u = u₃ ∧ b' = b) (A := fun _ _ => True) (e := id) injective_id
    (B := fun l y _ => y = (fixedOf w g).hash (.commit v.last l ((E l).getD default).1 ((E l).getD default).2))
    (fun l u' b' q _ => ask' (z := .inr (.commit v.last l ((E l).getD default).1 ((E l).getD default).2)) (fun _ _ q => nomatch q) ⟨q, rfl, fun _ _ => rfl⟩) ⟨rfl, rfl⟩ fun _ => trivial) ?_
  rintro y u₄ b₄ ⟨⟨e₁, e₂⟩, hy, -⟩
  subst u₄ b₄
  have sent : Sent U w g n G T L a E₀ := ⟨ha, fun j hj => ⟨hm j hj, σ j, by rw [same j hj, (shown j hj).1, hv, hen]⟩⟩
  obtain ⟨open', off'⟩ := spoils a E₀ sent
  rw [hv] at open'
  have opens : ¬ ∃ l ∈ X.crew n, y l ≠ (c l).getD default := by
    rintro ⟨l, hl, ne⟩
    refine ne ((hy l).trans ?_)
    rcases split (C := C) hl with o | o
    · rw [id, made l o, told' l o]; exact open' l o
    · rw [id, (shown l o).1, hσ l o]; rfl
  have off : ∑ l ∈ X.crew n, ((E l).getD default).1 () ≠ 0 := by
    rwa [← sum_sdiff (inter_subset_left (s₂ := C)), sdiff_inter_self_left, sum_congr rfl fun j hj => by rw [← same j hj], sum_congr (s₁ := X.crew n ∩ C) rfl fun l hl =>
      show ((E l).getD default).1 () = T.reveal E₀ l () by rw [made l hl]; rfl]
  refine ends_pure ⟨⟨v, [] ++ [(u₀, a)], fun j => (E j).getD default⟩, congrArg (·, N) (if_neg opens), rfl, off, rfl, ⟨a, E₀, sent, fun j hj => ?_⟩, st₃, fun j hj => ?_⟩
  · rw [hv, hu]; simp [Dossier.record, made j hj, ha j hj]
  obtain ⟨q₁, q₂, ⟨full, q₃⟩, q₄, q₅⟩ := shown j hj
  exact ⟨q₅.trans (by simp [Dossier.record, q₁]), q₂, q₄, _, ρ, q₃, rfl, id, id, by dsimp only; rw [q₁]; rfl, rfl⟩
/-- The reply to round 1, the commitments and the reveal. -/
theorem talked' (spoils : Spoils U w g n G T L) (flat : J.R.blocks n = none) (sub : L ⊆ (X.attempts n).toFinset) {a : p.Party → J.R.Msg} (ha : ∀ j ∈ X.crew n ∩ C, a j = T.say j)
    (hm : ∀ j ∈ X.crew n \ C, a j = message C U G n w.1 (first g n) j) {u : State J C} (st : Still key n μ G L O b u b) (got : ∀ j ∈ X.crew n \ C, mine n u j =
      ((some (first g n, .talking), fun _ => none, .ready), some ⟨first g n, [(first g n, a j)], none⟩)) :
    Ends U w Q key g t (Shown' U w key g n O b μ G L N) (talks (player T) n L 0 (first g n) [] a N) u b := by
  let u₀ : J.R.Sight := first g n
  obtain ⟨x, hx⟩ : ∃ x, replyTo n L (first g n) a = .first x L := ⟨_, if_pos rfl⟩
  have last := @revealed' p X J _ _ _ C U w Q key g t n O b μ G T L N spoils _ a rfl ha hm
  rw [talks]
  dsimp only
  rw [hx] at last ⊢
  refine ends_seq (ask' (z := .inl (.step (([] : List (J.R.Reply × J.R.Coins)).length + 1) u₀.last (.first x L))) (fun _ _ q => nomatch q) ?_)
  have hu : (fixedOf w g).next {} u₀ (.first x L) = second g n (.first x L) := Falsely.next_eq (fixedOf w g) u₀ (.first x L)
  change Ends _ _ _ _ _ _ _ (onward (player T) n _ _ fun h N => reveals (player T) n (second g n (.first x L)) ([] ++ [(u₀, a)]) h N) _ _
  have hr (j) (K : Records J) (r) (h) (e : K j n = some ⟨u₀, r, none⟩) : recordOf (fixedOf w g).g K (.reply j n (.first x L)) (some (.inr h)) =
      update K j (update (K j) n (some ⟨second g n (.first x L), r, none⟩)) := by simp [recordOf, e, u₀]; rfl
  generalize second g n (.first x L) = v at hu last hr
  rw [onward]
  refine ends_then (ends_gather' (N := N) (mine n) (I := Still key n μ G L O b) (A := fun j o => o = ((some (u₀, .talking), fun _ => none, .ready), some ⟨u₀, [(u₀, a j)], none⟩))
    (c := fun _ j => some (T.commit (.first x L) j)) (B := fun j y o => ∃ σ, y = some ((fixedOf w g).hash (.commit v.last j (entered C U G n w.2 v j) σ)) ∧
      o = ((some (v, .committed), update (fun _ => none) v.last (some (seatOf U w G n v j σ none False)), .ready), some ⟨v, [(u₀, a j)], none⟩)) (fun _ => rfl) ?_ st got) ?_
  · rintro j hj ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O'⟩ b' ⟨⟨kp, z⟩, e₁, e₂⟩ o
    subst b'
    have rec' : K j n = some ⟨u₀, [(u₀, a j)], none⟩ := congrArg (·.2) o
    refine ends_map (on_turn (Run.on_last (kp.stands (congrArg (·.1.2.2) o)) (congrArg (·.1.1) o) ⟨rfl, sub⟩ (fun c => nomatch c.1) (by simp [Course.Sight.rounds, flat]) trivial hj
      (congrFun (congrArg (·.1.2.1) o) _) fun salt => ?_))
    dsimp only
    rw [kp.ground, hu]
    refine ⟨⟨⟨⟨kp.known, kp.offers, kp.ground, kp.string, kp.true⟩, z.first, z.done, z.broken⟩, e₁, rfl⟩, ⟨salt, rfl, Prod.ext (Prod.ext (by simp [Run.own, Course.Track.put])
      (Prod.ext (funext fun κ => ?_) (congrArg (·.1.2.2) o))) (by simp [hr j K _ _ rec'])⟩, fun l hl => Prod.ext ((own_seat hl).trans (own_put hl)) (by simp [hr j K _ _ rec', hl])⟩
    by_cases c : κ = v.last
    · subst c; simp [Run.own, Committing.State.put]; rfl
    · simpa [Run.own, Committing.State.put, c] using congrArg (·.1.2.1 κ) o
  rintro ⟨c, M₂⟩ u₂ b₂ ⟨e, st₂, sat, -, _, -, told'⟩
  have e' := st₂.2.2
  dsimp only at e
  subst M₂ b₂
  dsimp only at sat told' ⊢
  choose! σ hσ sat using sat
  rw [if_neg fun ⟨j, hj, o⟩ => (split hj).elim (fun x => Option.some_ne_none _ ((told' j x).symm.trans o)) fun x => Option.some_ne_none _ ((hσ j x).symm.trans o)]
  exact last hσ told' st₂ sat
/-- From the start to the reveal. -/
theorem opened' (spoils : Spoils U w g n G T L) (flat : J.R.blocks n = none) (sub : L ⊆ (X.attempts n).toFinset) {u : State J C} (st₀ : Still key n μ G L O b u b)
    (start : ∀ j ∈ X.crew n \ C, Run.own n (outOf u.1) j = (none, fun _ => none, .ready)) : Ends U w Q key g t (Shown' U w key g n O b μ G L N) (Knit.opening (player T) n L [] N) u b := by
  let u₀ : J.R.Sight := first g n
  rw [Knit.opening, onward]
  refine ends_then (ends_gather' (N := N) (mine n) (I := Still key n μ G L O b) (A := fun _ o => o.1 = (none, fun _ => none, .ready)) (c := fun _ j => some (T.say j))
    (B := fun j x o => x = some (message C U G n w.1 u₀ j) ∧ o = ((some (u₀, .talking), fun _ => none, .ready), some ⟨u₀, [(u₀, message C U G n w.1 u₀ j)], none⟩)) (fun _ => rfl) ?_ st₀ start) ?_
  · rintro j - ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O'⟩ b' ⟨⟨kp, z⟩, e₁, e₂⟩ o
    subst b'
    refine ends_map (on_turn (Run.on_start (kp.stands (congrArg (·.2.2) o)) ⟨congrArg (·.1) o, kp.string⟩ ?_))
    rw [if_pos trivial, kp.ground]
    exact ⟨⟨⟨⟨kp.known, kp.offers, kp.ground, by simp, kp.true⟩, z.first, z.done, z.broken⟩, e₁, rfl⟩, ⟨rfl, Prod.ext (Prod.ext (by simp [Run.own, Course.Track.put]; rfl) (congrArg (·.2) o))
      (by simp [recordOf, u₀]; exact ⟨rfl, rfl⟩)⟩, fun l hl => by simp [mine, Run.own, Course.Track.put, recordOf, hl]⟩
  rintro ⟨a, M₁⟩ u₁ b₁ ⟨e, st, got, -, _, -, lied⟩
  have e' := st.2.2
  dsimp only at e
  subst M₁ b₁
  dsimp only at got lied ⊢
  rw [if_neg fun ⟨j, hj, c⟩ => (split hj).elim (fun x => Option.some_ne_none _ ((lied j x).symm.trans c)) fun x => Option.some_ne_none _ ((got j x).1.symm.trans c)]
  refine ends_seq (ask' (z := .inl (.name (n, []))) (fun _ _ c => by cases c; rw [show u₁.1.1.2.1.offers n = _ from st.1.1.offers]; nofun) ?_)
  rw [show Course.Sight.rounds J.R n - 1 = 0 by simp [Course.Sight.rounds, flat]]
  exact talked' spoils flat sub (fun j hj => by rw [lied j hj]; rfl) (fun j hj => by rw [(got j hj).1]; rfl) st fun j hj => by rw [(got j hj).2, (got j hj).1]; rfl
/-- From the state after the offer to the end of the order. The cheater `i` gives an account on its record just if `flag` holds. -/
theorem fail_ends (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : ∀ j (r : J.Record), r.said.length = 1 → Allowed C (J.account n j r)) (hi : T.i ∈ X.crew n ∩ C) (flat : J.R.blocks n = none)
    (sub : L ⊆ (X.attempts n).toFinset) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) {k} (fix : O.fixed = some k) (new : ∀ j c, O.proved j c = none)
    (names : J.Y.Stands N.front ⟨(X.attempts n).map .attempt, []⟩) (kept : Knitting.Kept U w key (routes g).low s K) (ready : Run.Prepared key n μ (outOf s))
    {flag : Bool} (gives : ∀ r, T.account (.inr (n, r)) = none ↔ flag = false) (spoils : ∀ G, Run.Alike (Run.blankGround J.R) G → Spoils U w g n G T L)
    (odd : ∀ G, Run.Alike (Run.blankGround J.R) G → ∀ a E s K, Sent U w g n G T L a E → Knitting.Kept U w key (routes g).low s K → Before key n μ G L (outOf s) →
      Odd U w key g t n T s k b ⟨second g n (replyTo n L (first g n) a), [(first g n, T.say T.i)], some (T.reveal E T.i ())⟩) :
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1 = some (j, flag) ∧ (flag → j = T.i)) ∧ r.2.off ⊆ N.off ∪ C ∧ (r.2.stalled ↔ N.stalled) ∧
      Run.Passed n (fun _ => L) ∅ (outOf u.1) ∧ ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none) (Knit.run (player T) n L N) (s, K, O) b := by
  have start := before_of (K := L) ready
  have like : Run.Alike (Run.blankGround J.R) (Run.groundOf key (outOf s).1.1 (blankKnown J.R) (blankOffer J.R, μ)) := ⟨rfl, rfl, fun a => (ready.zero a).1.symm, fun a => (ready.zero a).2.symm⟩
  generalize Run.groundOf key _ (blankKnown J.R) (blankOffer J.R, μ) = G at start like
  have offer : Ends U w Q key g t (fun _ u b' => u = (s, K, O) ∧ b' = b) (turn (.offer n (blankOffer J.R))) (s, K, O) b := by
    obtain ⟨⟨s, T, br⟩, τ, ⟨⟩⟩ := s
    refine on_turn (Run.turn_gives (x := .offer n _) (a := ()) (T' := T) (o := none) (τ' := τ) ?_ ⟨rfl, rfl⟩)
    have : ¬ (T.known ≠ none ∧ T.offers n = none ∧ ∀ a ∈ X.attempts n, s.1.names (some (.attempt a)) ≠ none) := fun c => nomatch start.1.1.offers.symm.trans c.2.1
    simp only [Run.runningBy, Course.running, if_neg this]; rfl
  refine ends_seq (A := pure ((blankOffer J.R, []), N)) (ends_pure (ends_then offer ?_))
  rintro _ u₁ b₁ ⟨e₁, e₂⟩
  subst u₁ b₁
  dsimp only
  refine ends_then ((opened' (N := { N with begun := insert n N.begun }) (spoils G like) flat sub ⟨start.1, rfl, rfl⟩ start.2).and (ends_kept fine _ kept)) ?_
  rintro _ u b₂ ⟨⟨y, rfl, e, off, one, ⟨a, E, sent, own⟩, still, held⟩, kept'⟩
  subst b₂
  refine (closed' (N := { N with begun := insert n N.begun }) fine ok hi far signs fix new (fun j _ => room j _ (by simpa [Dossier.record] using one))
    (fun r => ⟨names, fun _ c => by rw [List.mem_singleton.1 c]; exact Set.mem_insert ..⟩) off (fun s K kp st => by rw [own _ hi]; exact odd G like a E s K sent kp st) kept' still held).mono
    fun _ _ _ e => ⟨?_, e.2.1, e.2.2.1, e.2.2.2.1.2, e.2.2.2.2⟩
  have := e.1
  split_ifs at this with c
  · obtain rfl := (gives _).1 c
    exact this.imp fun j h => ⟨h.1, h.2, nofun⟩
  · obtain rfl : flag = true := by simpa using mt (gives _).2 c
    exact ⟨_, hi, this, fun _ => rfl⟩
end Failing

end RobustTables.Witness.Knitted
