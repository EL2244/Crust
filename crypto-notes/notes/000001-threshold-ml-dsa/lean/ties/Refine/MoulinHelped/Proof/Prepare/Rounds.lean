import Refine.MoulinHelped.Proof.Channel.Take
import Refine.MoulinHelped.Proof.Prepare.Program
import Shared.Games.Base.Mean
open Common MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # The rounds of a batch, plain or packed, as far as the frame around its program reads them -/
noncomputable section
namespace Refine.Helped.Prep
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {t : MoulinHelped.Task G}

def IsBatch (t : MoulinHelped.Task G) (key : KeyInfo) : Prop := ∃ S K, t = .batch S key K
/-- The count of replies before the echo at the commit point. -/
def lockAt (t : MoulinHelped.Task G) : ℕ := if t.slots = 0 then 16 else 17
theorem IsBatch.new {key} (h : IsBatch t key) : t.receivers = ∅ := by obtain ⟨S, K, rfl⟩ := h; rfl
theorem IsBatch.attempts {key} (h : IsBatch t key) (s : Sound t) : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by
  obtain ⟨S, ⟨K, k, w, T⟩, rfl⟩ := h; have := s.task; exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
theorem IsBatch.cands {key} (h : IsBatch t key) (s : Sound t) : t.candidates ≤ 64 := by
  have := h.attempts s; unfold Task.candidates Task.audits; split <;> omega
theorem IsBatch.after {key} (h : IsBatch t key) (s : Sound t) : ∃ S K T, t.afterCommit = .batch S key ⟨K, 0, 0, T⟩ := by
  obtain ⟨S, ⟨K, k, w, T⟩, rfl⟩ := h
  cases k with
  | zero => have := s.task.2.2.2.2.2.2; obtain rfl : w = 0 := by simpa using this
            exact ⟨S, K, T, rfl⟩
  | succ k => exact ⟨_, K, T, rfl⟩
theorem after_facts {key} (h : IsBatch t key) : t.afterCommit.committee = t.committee ∧ t.afterCommit.attempts = t.attempts ∧ t.afterCommit.parties = t.holders ∧ t.afterCommit.slots = 0 ∧
    (t.slots = 0 → t.afterCommit = t) := by
  obtain ⟨S, ⟨K, k, w, T⟩, rfl⟩ := h
  cases k <;> exact ⟨rfl, rfl, rfl, rfl, fun h => by first | rfl | cases h⟩
theorem rounds_facts {key} (h : IsBatch t key) (n : ℕ) (hn : n < lockAt t) : let fs := t.rounds.getD n []
    fs ≠ [] ∧ (∀ w x, .batched w x ∉ fs) ∧ (n = 0 → fs = [.nonces, .octets (t.rounders.sort (· ≤ ·))]) ∧
    (n = 1 → fs = fs.dropLast.dropLast ++ [.octets t.partyList, .word 64]) ∧ (n = 1 ∨ n = 2 → fs[fs.length - 1]? = some (.word 64)) ∧
    (n ≠ 0 → ∀ f ∈ fs, (f matches .nonces | .ciphertexts .. | .octets _) → n = 1 ∧ f = .octets t.partyList ∨ n = 3 ∧ f = .octets (t.rounders.sort (· ≤ ·))) := by
  obtain ⟨S, ⟨K, k, w, T⟩, rfl⟩ := h
  cases k <;> simp only [lockAt, Task.slots, if_true, Nat.succ_ne_zero, if_false] at hn <;> interval_cases n <;>
    simp [Task.rounds, checkRounds]
theorem late_rounds {S : Finset (Party G)} {key K T} : let t : MoulinHelped.Task G := .batch S key ⟨K, 0, 0, T⟩
    t.rounds.getD 17 [] = [.batched "load" (false, 2816)] ∧ t.rounds.getD 18 [] = [.echo "loaded" t.partyList t.partyList [(false, t.groups 2816)]] :=
  ⟨rfl, rfl⟩
theorem hands_late (t : MoulinHelped.Task G) {n : ℕ} (hn : 11 ≤ n) (old new) : t.receives n old new = old := by
  unfold Task.receives
  split
  · exact if_neg (by omega)
  · funext b j x
    have : place t b (n + 2) = place t b (n + 1) := by
      rw [place, sum_range_succ, ← place, gives, if_neg (by omega)]
      cases b <;> simp [show n + 1 ≠ 6 by omega, show n + 1 ≠ 3 by omega]; omega
    exact if_neg (by omega)

/-- The state of a replay after the first reply: the session keys are those that were disclosed. -/
def replayAt (X : Tables) (H : Here G) (x : Cut G) (common : Bytes) : Here G := let H₁ : Here G := { H with l := H.linkAt X x common }
  { H₁ with
    named := fun j => if j ∈ (partyList H.l.task).erase H.l.party then some (H₁.arcAt X j H.l.party j, H₁.arcAt X j j H.l.party) else none
    handed := H.l.task.receives H.l.n H.handed (H₁.l.received x), past := (H.landingAt X x common).r :: H.past }
def nextAt (X : Tables) (role : Role) (H : Here G) (o : Host) (x : Cut G) (common : Bytes) : Here G :=
  if role = .replay ∧ H.l.n = 0 then replayAt X H x common else H.afterAt X o x common
theorem took_next (role : Role) (H : Here G) (o x common) : Took X H x common (nextAt X role H o x common) := by
  unfold nextAt; split
  · next c => exact ⟨rfl, rfl, rfl, rfl, fun h => absurd c.2 h, fun _ => rfl, fun h => absurd c.2 h⟩
  · exact took_afterAt X H o x common
theorem replay_named (H : Here G) (x common) : (replayAt X H x common).Named X := fun j hj u n => by
  have hj' : j ∈ (partyList H.l.task).erase H.l.party := hj
  simp only [Here.own, replayAt, if_pos hj', Option.getD_some]; exact ⟨rfl, rfl⟩
/-- The reply y passes the tests of the role, with the pieces x. -/
def Lands (X : Tables) (role : Role) (H : Here G) (y : Bytes × Bytes) (x : Cut G) : Prop := match role with
  | .live => H.testAt X y.1 y.2 = .ok x | .replay => H.l.cut y.1 y.2 = some x | .follower => y.2 = [] ∧ ∃ p, H.l.cut y.1 p = some x
theorem Takes.lands {role : Role} {H : Here G} {y good r x} (h : Takes X role H y good r) (p : Lands X role H y x) :
    ∃ d, r = .Ok d ∧ LandedIs role H.l d x y.1 ∧ good x := by
  cases role with
  | replay => simpa only [Takes, show H.l.cut y.1 y.2 = some x from p] using h
  | live => simpa only [Takes, show H.testAt X y.1 y.2 = .ok x from p] using h
  | follower =>
    obtain ⟨p1, q, p2⟩ := p
    obtain ⟨d, e, u⟩ := (if_pos ⟨((cut_isSome H.l y.1 q).1 (by rw [p2]; rfl)).1, p1⟩).mp h
    exact ⟨d, e, u q x p2⟩

/-! ## Past the commit point -/
/-- The state and the points past the commit point. -/
def passedAt (H : Here G) : Here G := if H.l.task.slots = 0 then { H with l := { H.l with runBelow := .inr 0 } } else
  { H with l := { H.l with runBelow := .inr 0, task := H.l.task.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨H.l.task, H.past⟩).past }
def keepOf (H : Here G) (κ : PrepResult G) (share : Vals) : OutputShares :=
  Function.update (κ.out H.l.party H.own + Pi.single .pad (padOver H.l.party (H.l.task.padSet H.l.party) H.own.streams .online)) .key
    (cut (2944, 1280) share)
theorem pass_next {β : Type} {key} {H : Here G} (h : IsBatch H.l.task key) (κ : PrepResult G) (share : Vals) (f : OutputShares → Run G β) (l : Line) :
    next X ((pass κ share >>= f).run H).run l = next X ((f (keepOf H κ share)).run (passedAt H)).run l := by
  obtain ⟨S, K, e⟩ := h
  obtain ⟨⟨_⟩⟩ := H
  dsimp only at e
  subst e
  unfold pass
  rw [LawfulMonad.bind_assoc, Ev.get_bind]
  dsimp only
  rw [LawfulMonad.bind_assoc, Ev.set_bind, pure_bind]
  rfl
variable (t) (i : Party G) (key : KeyInfo) (keep : OutputShares) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp))
abbrev LateRest (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G (OutputShares × ReadyBatch)
def difference (o : OutputShares) : Vals := cut (2816, 0) (o .key - o .keyMask)
def loadSent : Outgoing G OutputShares := { echo := t.parties, lists := true, spread := true, body := fun o =>
  { toCoordinator := difference o, entry := fun j => if j ∈ t.parties then codeword t.f (difference o) (G.point j) else 0 } }
def listedSent (own : ℕ → Vals) : Outgoing G OutputShares := { echo := t.parties, lists := i ∈ t.parties, body := fun _ =>
  { entry := fun _ => if i ∈ t.parties then cat (t.groups 2816, t.groups 0) (own 0) 0 else 0 } }
def poolAt (A : Mat) (a : ℕ → Vals) : ReadyBatch := ⟨key, A, fun k => (cut (2816, 0) (fun k => a (k % (t.f + 1)) (k / (t.f + 1))) k).1,
  fun τ => (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k⟩
def afterListed : LateRest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun a =>
  .ask (.matrix key.rho) fun A => .done (keep, poolAt t key word told A a)
def afterLoad : LateRest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun own =>
  .send (listedSent t i own) (afterListed t key keep word told)
theorem loading_eq : (keep, ·) <$> openMaskedKey t i key word told = .send (loadSent t) (afterLoad t i key keep word told) := by
  unfold openMaskedKey
  show PartySteps.send _ _ = _
  congr 1; funext r l
  unfold afterLoad
  show (((fitted t.parties t.f l >>= _) >>= _) >>= _) = _
  simp only [fitted]
  cases fit G.point t.parties t.f l with
  | none => rfl
  | some own =>
    show PartySteps.send _ _ = PartySteps.send _ _
    congr 1; funext r l
    unfold afterListed
    show ((((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) >>= _) = _
    simp only [fitted]
    cases fit G.point t.parties t.f l <;> rfl
end Refine.Helped.Prep
