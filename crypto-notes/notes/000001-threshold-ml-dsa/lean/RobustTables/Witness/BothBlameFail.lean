import RobustTables.Witness.BothBlameFailAccounts
import RobustTables.Witness.BothBlamePlayLie

/-! # Blame with the run on messages: a failed check is played -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTools (Checks Accounting Committing Lies veil only holding)
open RobustTables.Both (Fns Hid Records more keysIn boardOf worldOf statedOf recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name}
set_option linter.unusedSectionVars false
namespace Failing
open Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer own_put own_seat)
variable {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {μ : J.R.Masks} {G : J.R.Ground} {h : J.R.Dg} {i : p.Party} {L : Finset Name} {N : J.Net (dodger C i h).σ}

variable (key n μ G L O b N) in
/-- After the reveal the entries do not sum to zero, and each honest preparer holds the view and the record of the clerk. -/
def Shown' (r : (Event p ⊕ J.Dossier C) × J.Net (dodger C i h).σ) (u : State J C) (b' : Keys J.Y) : Prop := ∃ y, r = (.inr y, N) ∧ b' = b ∧ ∑ l ∈ X.crew n, (y.list l).1 () ≠ 0 ∧
  y.said.length = 1 ∧ Still key n μ G L O b u b ∧ ∀ j ∈ X.crew n \ C, u.2.1 j n = some (y.record j) ∧ (Run.own n (outOf u.1) j).1 = some (y.view, .committed) ∧
    (Run.own n (outOf u.1) j).2.2 = .ready ∧ ∃ x ρ, (Run.own n (outOf u.1) j).2.1 y.view.last = some x ∧ x.root = some ρ ∧ ¬ x.listed ∧ ¬ x.gone ∧ y.list j = (x.m, x.salt) ∧
      x.frame = ⟨X.crew n, univ, y.view.name⟩
/-- A seat in the tally on the view `v`. -/
abbrev seatAt (n : Name) (v : J.R.Sight) (m : (J.R.tallying C).commits.Entry) (s : Salt) (ρ : Option J.R.Dg) (full : Prop) : (J.R.tallying C).commits.Seat :=
  ⟨⟨X.crew n, univ, v.name⟩, m, s, ρ, False, False, full⟩
/-- Root and reveal. -/
theorem revealed' (hi : i ∈ X.crew n ∩ C) (loose : Loose w g h) {u₀ v : J.R.Sight} {a m : p.Party → J.R.Msg} (hm : ∀ j ∈ X.crew n \ C, a j = m j) {σ : p.Party → Salt} {en : p.Party → (J.R.tallying C).commits.Entry}
    {c : p.Party → Option J.R.Dg} (hσ : ∀ j ∈ X.crew n \ C, c j = some ((fixedOf w g).hash (.commit v.last j (en j) (σ j)))) (told' : ∀ j ∈ X.crew n ∩ C, c j = some h)
    {u : State J C} (st : Still key n μ G L O b u b) (sat : ∀ j ∈ X.crew n \ C, mine n u j =
      ((some (v, .committed), update (fun _ => none) v.last (some (seatAt n v (en j) (σ j) none False)), .ready), some ⟨v, [(u₀, m j)], none⟩)) :
    Ends U w Q key g t (Shown' key n O b μ G L N) (reveals (dodger C i h) n v ([] ++ [(u₀, a)]) (fun j => (c j).getD default) N) u b := by
  rw [reveals]
  refine ends_seq (ask' (z := .inr (.root v.last fun l => if l ∈ X.crew n then some ((c l).getD default) else none)) (fun _ _ q => nomatch q) ?_)
  generalize (fixedOf w g).g (.inr (.root v.last fun l => if l ∈ X.crew n then some ((c l).getD default) else none)) = ρ
  change J.R.Dg at ρ
  rw [onward]
  refine ends_then (ends_gather' (N := N) (mine n) (I := Still key n μ G L O b)
    (A := fun j o => o = ((some (v, .committed), update (fun _ => none) v.last (some (seatAt n v (en j) (σ j) none False)), .ready), some ⟨v, [(u₀, m j)], none⟩))
    (c := fun a l => some (fun _ => if l = i then 1 - ∑ j ∈ X.crew n \ C, ((a j).getD default).1 () else 0, 0))
    (B := fun j y o => y = some (en j, σ j) ∧ o.1.1 = some (v, .committed) ∧ (∃ full, o.1.2.1 v.last = some (seatAt n v (en j) (σ j) (some ρ) full)) ∧ o.1.2.2 = .ready ∧
      o.2 = some ⟨v, [(u₀, m j)], some (en j ())⟩) (fun _ => rfl) ?_ st sat) ?_
  · rintro j - ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O'⟩ b' ⟨⟨kp, z⟩, e₁, e₂⟩ o
    subst b'
    have rec' : K j n = some ⟨v, [(u₀, m j)], none⟩ := congrArg (·.2) o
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
  have opens : ¬ ∃ l ∈ X.crew n, y l ≠ (c l).getD default := by
    rintro ⟨l, hl, ne⟩
    refine ne ((hy l).trans ?_)
    rcases split (C := C) hl with o | o
    · rw [id, made l o, told' l o]; exact loose _ l (mem_inter.1 o).2 _
    · rw [id, (shown l o).1, hσ l o]; rfl
  have off : ∑ l ∈ X.crew n, ((E l).getD default).1 () ≠ 0 := by
    have e₁ : ∑ l ∈ X.crew n ∩ C, ((E l).getD default).1 () = 1 - ∑ j ∈ X.crew n \ C, ((E j).getD default).1 () := by
      rw [sum_congr rfl fun l hl => show ((E l).getD default).1 () = if l = i then 1 - ∑ j ∈ X.crew n \ C, ((E₀ j).getD default).1 () else 0 by rw [made l hl]; rfl,
        sum_ite_eq' , if_pos hi, sum_congr rfl fun j hj => by rw [same j hj]]
    rw [← sum_sdiff (inter_subset_left (s₂ := C)), sdiff_inter_self_left, e₁, add_sub_cancel]
    exact one_ne_zero
  refine ends_pure ⟨⟨v, [] ++ [(u₀, a)], fun j => (E j).getD default⟩, congrArg (·, N) (if_neg opens), rfl, off, rfl, st₃, fun j hj => ?_⟩
  obtain ⟨q₁, q₂, ⟨full, q₃⟩, q₄, q₅⟩ := shown j hj
  exact ⟨q₅.trans (by simp [Dossier.record, q₁, hm j hj]), q₂, q₄, _, ρ, q₃, rfl, id, id, by dsimp only; rw [q₁]; rfl, rfl⟩
/-- The reply to round 1, the commitments and the reveal. -/
theorem talked' (hi : i ∈ X.crew n ∩ C) (loose : Loose w g h) (flat : J.R.blocks n = none) (sub : L ⊆ (X.attempts n).toFinset) {d : J.R.Dg} {a m : p.Party → J.R.Msg}
    (hm : ∀ j ∈ X.crew n \ C, a j = m j) {u : State J C} (st : Still key n μ G L O b u b) (got : ∀ j ∈ X.crew n \ C, mine n u j =
      ((some (⟨d, d, []⟩, .talking), fun _ => none, .ready), some ⟨⟨d, d, []⟩, [(⟨d, d, []⟩, m j)], none⟩)) :
    Ends U w Q key g t (Shown' key n O b μ G L N) (talks (dodger C i h) n L 0 ⟨d, d, []⟩ [] a N) u b := by
  let u₀ : J.R.Sight := ⟨d, d, []⟩
  obtain ⟨x, hx⟩ : ∃ x, replyTo n L ⟨d, d, []⟩ a = .first x L := ⟨_, if_pos rfl⟩
  rw [talks]
  dsimp only
  rw [hx]
  refine ends_seq (ask' (z := .inl (.step (([] : List (J.R.Reply × J.R.Coins)).length + 1) d (.first x L))) (fun _ _ q => nomatch q) ?_)
  have hu := Falsely.next_eq (fixedOf w g) u₀ (.first x L)
  generalize hz : (fixedOf w g).g (.inl (.step (([] : List (J.R.Reply × J.R.Coins)).length + 1) d (.first x L))) = z
  replace hu : (fixedOf w g).next {} u₀ (.first x L) = ⟨d, z.1, [] ++ [(.first x L, z.2)]⟩ := by rw [← hz]; exact hu
  generalize hv : (⟨d, z.1, [] ++ [(.first x L, z.2)]⟩ : J.R.Sight) = v at hu
  rw [onward]
  refine ends_then (ends_gather' (N := N) (mine n) (I := Still key n μ G L O b) (A := fun j o => o = ((some (u₀, .talking), fun _ => none, .ready), some ⟨u₀, [(u₀, m j)], none⟩)) (c := fun _ _ => some h)
    (B := fun j y o => ∃ σ, y = some ((fixedOf w g).hash (.commit v.last j (entered C U G n w.2 v j) σ)) ∧
      o = ((some (v, .committed), update (fun _ => none) v.last (some (seatOf U w G n v j σ none False)), .ready), some ⟨v, [(u₀, m j)], none⟩)) (fun _ => rfl) ?_ st got) ?_
  · rintro j hj ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O'⟩ b' ⟨⟨kp, z⟩, e₁, e₂⟩ o
    subst b'
    have rec' : K j n = some ⟨u₀, [(u₀, m j)], none⟩ := congrArg (·.2) o
    refine ends_map (on_turn (Run.on_last (kp.stands (congrArg (·.1.2.2) o)) (congrArg (·.1.1) o) ⟨rfl, sub⟩ (fun c => nomatch c.1) (by simp [Course.Sight.rounds, flat]) trivial hj
      (congrFun (congrArg (·.1.2.1) o) _) fun salt => ?_))
    dsimp only
    rw [kp.ground, hu]
    refine ⟨⟨⟨⟨kp.known, kp.offers, kp.ground, kp.string, kp.true⟩, z.first, z.done, z.broken⟩, e₁, rfl⟩, ⟨salt, rfl, Prod.ext (Prod.ext (by simp [Run.own, Course.Track.put])
      (Prod.ext (funext fun κ => ?_) (congrArg (·.1.2.2) o))) (by simp [recordOf, rec', ← hv, u₀, ← hz])⟩, fun l hl => Prod.ext ((own_seat hl).trans (own_put hl)) (by simp [recordOf, rec', hl])⟩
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
  exact revealed' hi loose hm hσ told' st₂ sat
/-- From the start to the reveal. -/
theorem opened' (hi : i ∈ X.crew n ∩ C) (loose : Loose w g h) (flat : J.R.blocks n = none) (sub : L ⊆ (X.attempts n).toFinset) {u : State J C} (st₀ : Still key n μ G L O b u b)
    (start : ∀ j ∈ X.crew n \ C, Run.own n (outOf u.1) j = (none, fun _ => none, .ready)) : Ends U w Q key g t (Shown' key n O b μ G L N) (Joint.opening (dodger C i h) n L [] N) u b := by
  let d : J.R.Dg := (fixedOf w g).g (.inl (.name (n, []))); let u₀ : J.R.Sight := ⟨d, d, []⟩
  rw [Joint.opening, onward]
  refine ends_then (ends_gather' (N := N) (mine n) (I := Still key n μ G L O b) (A := fun _ o => o.1 = (none, fun _ => none, .ready)) (c := fun _ _ => some default)
    (B := fun j x o => ∃ m, x = some m ∧ o = ((some (u₀, .talking), fun _ => none, .ready), some ⟨u₀, [(u₀, m)], none⟩)) (fun _ => rfl) ?_ st₀ start) ?_
  · rintro j - ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O'⟩ b' ⟨⟨kp, z⟩, e₁, e₂⟩ o
    subst b'
    refine ends_map (on_turn (Run.on_start (kp.stands (congrArg (·.2.2) o)) ⟨congrArg (·.1) o, kp.string⟩ ?_))
    rw [if_pos trivial, kp.ground]
    exact ⟨⟨⟨⟨kp.known, kp.offers, kp.ground, by simp, kp.true⟩, z.first, z.done, z.broken⟩, e₁, rfl⟩, ⟨_, rfl, Prod.ext (Prod.ext (by simp [Run.own, Course.Track.put]; rfl) (congrArg (·.2) o))
      (by simp [recordOf, u₀, d])⟩, fun l hl => by simp [mine, Run.own, Course.Track.put, recordOf, hl]⟩
  rintro ⟨a, M₁⟩ u₁ b₁ ⟨e, st, got, -, _, -, lied⟩
  have e' := st.2.2
  dsimp only at e
  subst M₁ b₁
  dsimp only at got lied ⊢
  choose! m hm got using got
  rw [if_neg fun ⟨j, hj, c⟩ => (split hj).elim (fun x => Option.some_ne_none _ ((lied j x).symm.trans c)) fun x => Option.some_ne_none _ ((hm j x).symm.trans c)]
  refine ends_seq (ask' (z := .inl (.name (n, []))) (fun _ _ c => by cases c; rw [show u₁.1.1.2.1.offers n = _ from st.1.1.offers]; nofun) ?_)
  rw [show Course.Sight.rounds J.R n - 1 = 0 by simp [Course.Sight.rounds, flat]]
  exact talked' hi loose flat sub (fun j hj => by rw [hm j hj]; rfl) st got
/-- From the state after the offer to the end of the order. -/
theorem fail_ends (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Rowing.Roomy J) (hi : i ∈ X.crew n ∩ C) (loose : Loose w g h) (flat : J.R.blocks n = none)
    (sub : L ⊆ (X.attempts n).toFinset) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) {k} (fix : O.fixed = some k) (new : ∀ j c, O.proved j c = none)
    (names : J.Y.Stands N.front ⟨(X.attempts n).map .attempt, []⟩) (kept : Both.Kept U w key (routes g).low s K) (ready : Run.Prepared key n μ (outOf s)) :
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1 = some (j, false)) ∧ r.2.off ⊆ N.off ∪ C ∧ (r.2.stalled ↔ N.stalled) ∧ Run.Passed n (fun _ => L) ∅ (outOf u.1) ∧
      ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none)
      (Joint.run (dodger C i h) n L N) (s, K, O) b := by
  have start := before_of (K := L) ready
  generalize Run.groundOf key _ (blankKnown J.R) (blankOffer J.R, μ) = G at start
  have offer : Ends U w Q key g t (fun _ u b' => u = (s, K, O) ∧ b' = b) (turn (.offer n (blankOffer J.R))) (s, K, O) b := by
    obtain ⟨⟨s, T, br⟩, τ, ⟨⟩⟩ := s
    refine on_turn (Run.turn_gives (x := .offer n _) (a := ()) (T' := T) (o := none) (τ' := τ) ?_ ⟨rfl, rfl⟩)
    have : ¬ (T.known ≠ none ∧ T.offers n = none ∧ ∀ a ∈ X.attempts n, s.1.names (some (.attempt a)) ≠ none) := fun c => nomatch start.1.1.offers.symm.trans c.2.1
    simp only [Run.runningBy, Course.running, if_neg this]; rfl
  refine ends_seq (A := pure ((blankOffer J.R, []), N)) (ends_pure (ends_then offer ?_))
  rintro _ u₁ b₁ ⟨e₁, e₂⟩
  subst u₁ b₁
  dsimp only
  refine ends_then ((opened' (N := { N with begun := insert n N.begun }) hi loose flat sub ⟨start.1, rfl, rfl⟩ start.2).and (ends_kept fine _ kept)) ?_
  rintro _ u b₂ ⟨⟨y, rfl, e, off, one, still, held⟩, kept'⟩
  subst b₂
  exact (closed' (N := { N with begun := insert n N.begun }) fine ok room hi far signs fix new (fun r => ⟨names, fun _ c => by rw [List.mem_singleton.1 c]; exact Set.mem_insert ..⟩)
    off one kept' still held).mono fun _ _ _ e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1.2, e.2.2.2.2⟩
end Failing
open Failing Clerk

/-- **A failed check ends in accounts and an event on a cheater.** A script brings the honest preparers of a batch with no fold and a corrupt preparer to *ready* and names the streams of
accounts. The cheaters send zeros, commit, and reveal entries that make the sum 1, under a hash that opens each of their reveals. They give no account and are silent in step 4. The order
then ends in an event on a late cheater. Each honest preparer has given the account of its run. Only cheaters are noted, so it was cleared and each honest holder has answered. There is no stall, nobody has passed, and the
run is not broken. The record of the clerk holds names for the key and the attempts. -/
theorem settle_accounts (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Rowing.Roomy J) (hk : KeyTest key.2) {i : p.Party} (hi : i ∈ X.crew n ∩ C) (flat : J.R.blocks n = none)
    {L : Finset Name} (sub : L ⊆ (X.attempts n).toFinset) (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) (h : J.R.Dg) (loose : Loose w g h)
    (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) (F : X.Front) (names : F.names none ≠ none ∧ ∀ a ∈ X.attempts n, F.names (some (.attempt a)) ≠ none) :
    ∀ y ∈ (Joined.run U w Q key g t (do
        let _ ← lifted (Run.prepare n); call' (.fix {} 0)
        network (dodger C i h) (.inr (.settle n (some L))) { own := (), front := F }) (State.first J C) b).support,
      (∃ j ∈ X.crew n ∩ C, y.1.1.1 = some (j, false)) ∧ y.1.1.2.off ⊆ C ∧ ¬ y.1.1.2.stalled ∧ y.1.2.1.1.1.1.chosen n = none ∧ ¬ y.1.2.1.1.2.2 ∧
        ∀ j ∈ X.crew n \ C, ∃ r, y.1.2.2.2.proved j (.inr (n, r)) ≠ none := fun y hy => by
  have all : Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1 = some (j, false)) ∧ r.2.off ⊆ ∅ ∪ C ∧ (r.2.stalled ↔ False) ∧ Run.Passed n (fun _ => L) ∅ (outOf u.1) ∧
      ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none)
      (do let _ ← lifted (Run.prepare n); call' (.fix {} 0); Joint.run (dodger C i h) n L { own := (), front := F }) (State.first J C) b := by
    refine ends_then ((ends_lifted (s := Both.first J C) (P := fun _ u b' => (∃ μ, Run.Prepared key n μ (outOf u.1)) ∧ u.2.2 = {} ∧ b' = b) (plain_prepare n)
      ((Run.prepare_ends fine.ok hk n).mono fun _ v e => ⟨e, rfl, rfl⟩)).and (ends_kept fine _ (first_kept fine))) ?_
    rintro _ ⟨s, K, O⟩ b' ⟨⟨⟨μ, e⟩, e₁, e₂⟩, kept⟩
    dsimp only at e₁
    subst O b'
    refine ends_seq (on_fix (fail_ends (N := { own := (), front := F }) fine ok room hi loose flat sub far signs rfl (fun _ _ => rfl) ⟨names.1, fun x hx => ?_, Nat.zero_le _⟩ kept e))
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact names.2 a ha
  obtain ⟨a, c, d, e, f⟩ := all y hy
  refine ⟨a, by simpa using c, d.1, by_contra fun o => ?_, by simpa using e.broken, f⟩
  obtain ⟨K₁, o⟩ := Option.ne_none_iff_exists'.1 o
  simpa using e.first K₁ o
/-- **Its premises are met** among 4 holders with one cheater and a stock key, for each scheme and length of digests, on a batch with attempts and no fold that all four prepare. The keys
of a correct scheme sign. -/
theorem settle_accounts_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
    ∀ (Γ : Scheme) (d : ℕ), ∃ (C : Finset p.Party) (U : Sets p.Party p.f) (J : X.Joint) (n : Name) (i : p.Party), JointFits J C U Γ d ∧ J.R.blocks n = none ∧
      X.crew n = univ ∧ C = {i} ∧ X.attempts n ≠ [] ∧ (∃ (g : Fns J C) (h : J.R.Dg), (∀ w, Loose w g h) ∧ ∀ S, Far g S) ∧
      (∃ F : X.Front, F.names none ≠ none ∧ ∀ a, F.names (some (.attempt a)) ≠ none) ∧
      ((∀ k ∈ J.Y.Γ.keygen.support, ∀ m, ∀ s ∈ (J.Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks k.1 m σ) →
        ∀ b : Keys J.Y, (∀ j, b.key j ∈ J.Y.Γ.keygen.support) → ∀ j, Signs b j) := by
  obtain ⟨p, X, _, _, key, hN, hf, hs, hk, all⟩ := settle_met
  refine ⟨p, X, ‹_›, ‹_›, key, hN, hf, hs, hk, fun Γ d => ?_⟩
  obtain ⟨C, U, J, n, fits, flat, whole, one, some', -⟩ := all Γ d 1 le_rfl
  obtain ⟨i, rfl⟩ := card_eq_one.1 one
  refine ⟨_, U, J, n, i, fits, flat, whole, rfl, some', ?_, ⟨{ names := fun _ => some {} }, nofun, fun _ => nofun⟩, fun h b hb j => h _ (hb j)⟩
  let g₀ : Fns J {i} := fun z => (Both.laws J {i} (fun _ => unif Out, fun _ => .pure 0) z).support_nonempty.some
  obtain ⟨g', -, -, same, -, far⟩ := both_far_met fits.large.2 (fun | .inl (.inr (.inr _)) => (default : J.R.Dg) | z => g₀ z : Fns J {i})
  refine ⟨g', default, fun w _ _ _ _ => ?_, far⟩
  simp only [Run.Fixed.hash, fixedOf, same]; rfl

end RobustTables.Witness
