import Refine.MoulinHelped.Proof.Batch.CoinModel
import Refine.MoulinHelped.Proof.Engine.Shows
import MoulinHelped.Proof.Redraw.SwapBase
open Moulin MoulinMajority.Check MoulinHelped
/-! # The steps of a plain batch from the deal to the commit point, and the counts of its claims -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Plain
open Classical Finset Shared.Games Moulin.Proof
open _root_.Rust (nats)
variable {G : Setup}

section counts
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {K s : ℕ} {L : List (List (S × S))}
/-- The count of segments of comparison n before step s, and the count of products of one coin in that step. -/
def segsAt (s n : ℕ) : ℕ := (if n % 15 < 13 then [23, 12, 6, 3, 2, 1] else [22, 11, 6, 3, 2, 1]).getD (s - 1) 0
def stepCount (s : ℕ) : ℕ := [320, 352, 373, 75, 30, 15].getD s 0
def Segs (K s : ℕ) (L : List (List (S × S))) : Prop := L.map List.length = (List.range (15 * K)).map (segsAt s)
theorem Segs.length (h : Segs K s L) : L.length = 15 * K := by simpa using congrArg List.length h
theorem Segs.mem (h : Segs K s L) {l} (hl : l ∈ L) : ∃ n, l.length = segsAt s n := by
  obtain ⟨n, -, e⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (f := List.length) hl); exact ⟨n, e.symm⟩
theorem Segs.two (h : Segs K s L) (h1 : 1 ≤ s) (h5 : s ≤ 5) : ∀ l ∈ L, 2 ≤ l.length := fun l hl => by
  obtain ⟨n, e⟩ := h.mem hl; rw [e, segsAt]; split <;> interval_cases s <;> decide
theorem Segs.pos (h : Segs K 6 L) : ∀ l ∈ L, 0 < l.length := fun l hl => by
  obtain ⟨n, e⟩ := h.mem hl; rw [e, segsAt]; split <;> decide
theorem segs_first (b p : ℕ → ℕ → S) : Segs K 1 ((List.range (15 * K)).map (testOf b p)) := by
  rw [Segs, List.map_map]; exact List.map_congr_left fun n _ => by rw [Function.comp, testOf_length, segsAt]; split <;> rfl
theorem Segs.next (h : Segs K s L) (h1 : 1 ≤ s) (h5 : s ≤ 5) (r : List S) : Segs K (s + 1) (joinAll L r) := by
  rw [Segs, joinAll_lengths, show (L.map fun l => l.length - l.length / 2) = (L.map List.length).map fun n => n - n / 2 by simp, h, List.map_map]
  exact List.map_congr_left fun n _ => by simp only [Function.comp, segsAt]; split <;> interval_cases s <;> rfl
theorem sum_blocks15 (f : ℕ → ℕ) (hf : ∀ n, f n = f (n % 15)) (K : ℕ) : ((List.range (15 * K)).map f).sum = ((List.range 15).map f).sum * K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, ih, List.map_map, Nat.mul_succ]
    exact congrArg _ (congrArg _ (List.map_congr_left fun n hn => by rw [Function.comp, hf, hf n]; congr 1; omega))
theorem Segs.count (h : Segs K s L) (h1 : 1 ≤ s) (h5 : s ≤ 5) (M : ℕ → ℕ → S) : (midClaims K s L M).length = stepCount s * K := by
  rw [midClaims, List.length_append, tests_length, length_flatMap_same (m := (stageSets s).length) fun _ _ => by simp [joinClaims],
    show (L.map fun l => l.length - 1) = (L.map List.length).map (· - 1) by simp, h, List.map_map,
    sum_blocks15 _ fun n => by simp [segsAt]]
  have e : ((List.range 15).map ((· - 1) ∘ segsAt s)).sum + (stageSets s).length * 2 = stepCount s := by interval_cases s <;> decide +kernel
  rw [← e]; ring
theorem round_times : ∀ (l : List (S × S)), ∀ c ∈ roundClaims l, c.mask = some false ∧ c.pairs.length = 1
  | [] | [_] => by simp [roundClaims]
  | [_, _] => by simp [roundClaims, timesClaim]
  | _ :: _ :: z :: l => by
    have := round_times (z :: l)
    simp only [roundClaims, List.mem_cons, forall_eq_or_imp]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, this⟩
theorem mid_times (L : List (List (S × S))) (M : ℕ → ℕ → S) : ∀ c ∈ midClaims K s L M, c.mask = some false ∧ c.pairs.length = 1 := fun c hc => by
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨l, -, h⟩ := List.mem_flatMap.1 h; exact round_times l c h
  · obtain ⟨k, -, h⟩ := List.mem_flatMap.1 h; obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, rfl⟩
theorem all_of_lists {n m : ℕ} {mask} {p : ℕ → Pairs S} {v : ℕ → ℕ → S} {w : ℕ} (hw : ∀ j, (p j).length = w) :
    ∀ c ∈ (List.range n).flatMap fun j => claimList mask m (p j) (v j), c.mask = mask ∧ c.pairs.length = w := fun c hc => by
  obtain ⟨j, -, h⟩ := List.mem_flatMap.1 hc; obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, by simp [hw]⟩
end counts
/-- The count of products of a list of claims. -/
def productsIn (l : List (Relation MoulinHelped.Affine)) : ℕ := (l.map (·.pairs.length)).sum
theorem productsIn_append (l l') : productsIn (l ++ l') = productsIn l + productsIn l' := by simp [productsIn]
theorem uniform {l : List (Relation MoulinHelped.Affine)} {m w} (h : ∀ c ∈ l, c.mask = m ∧ c.pairs.length = w) :
    productsIn l = w * l.length ∧ ∀ b, masksIn b l = if m = some b then l.length else 0 :=
  ⟨by rw [productsIn, List.map_congr_left fun c hc => (h c hc).2]; simp [Nat.mul_comm], fun _ => masksIn_all fun c hc => (h c hc).1⟩
def seenProducts (seen : List OpenedRelation) : ℕ := (seen.map (·.1.1.length)).sum
theorem seen_step (seen : List OpenedRelation) (c a) (r : Broadcast G) : let z := seen ++ (lessMasks c a).zip (shownBySum c.length r)
    z.length = seen.length + c.length ∧ seenProducts z = seenProducts seen + productsIn c := by
  refine ⟨by simp [lessMasks_length, shownBySum], ?_⟩
  rw [seenProducts, List.map_append, List.sum_append]
  refine congrArg _ (congrArg _ (List.ext_getElem (by simp [lessMasks_length, shownBySum]) fun j _ _ => by simp [lessMasks]))

variable (t : MoulinHelped.Task G) (i : Party G)
/-- What the batch keeps, from the outputs of its program. r is the third reply. -/
def keptOf (r : Broadcast G) (out : Outputs MoulinHelped.Affine) : PrepResult G := ⟨out.revealed, fun i o x k => (t.plan.eval t i o (out.shared x k), match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (t.plan.points t i o true k).2 else 0
    | .macKeys => let n := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
      if k < n.2 then (t.plan.points t i o true (n.1 + k)).2 else 0
    | .tagTest => if t.attempts = 0 ∧ k < 112 then (t.plan.points t i o true (2629 + k)).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (t.plan.points t i o true (2816 * candidateOf t r τ + k)).2 else 0
    | _ => 0)⟩
def lockSent : Outgoing G (PartyState G) := { echo := t.parties, step := .commit }
def closing (r : Broadcast G) (out : Outputs MoulinHelped.Affine) (_ : Unit) : PreCommit G (PrepResult G) := .send (lockSent t) fun _ _ => .done (keptOf t r out)
def finish (r : Broadcast G) (x : Outputs MoulinHelped.Affine × List OpenedRelation × ℕ) : PreCommit G (PrepResult G) := t.plan.check t i x.2.1 x.2.2 >>= closing t r x.1
def firstSeen (r : Broadcast G) : List OpenedRelation := (List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)
def dealSent : Outgoing G (PartyState G) := { body := fun o => { deal := fun b => t.plan.entry t i o b } }
def squareSent : Outgoing G (PartyState G) := { echo := t.parties, body := fun o =>
  { sum := o.padded t i 3 t.plan.signs fun n => t.plan.eval t i o (cell false n) ^ 2, toCoordinator := t.plan.roundingMessage t i o } }
def afterSquares : EarlyRest G := fun r _ =>
  if (∀ n < t.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts) then
    t.plan.openings t i (t.plan.program (signOf r) (candidateOf t r)) (startAt t.plan) (firstSeen t r) 4
      (fun o => if t.attempts = 0 then {} else t.plan.audit t i o r) >>= finish t i r else .fail
theorem engine_eq : t.plan.engine t i = .send (squareSent t i) (afterSquares t i) := by
  unfold Plan.engine
  refine congrArg (PartySteps.send _) (funext fun r => funext fun _ => ?_)
  unfold afterSquares
  show (require _ >>= _) = _
  unfold require
  split <;> rfl
theorem afterFirst_eq (hk : t.slots = 0) (hn : t.receivers = ∅) : afterFirst t i = .send (dealSent t i) fun _ _ => t.plan.engine t i := by
  show (if t.slots ≠ 0 then _ else _) = _
  rw [if_neg (by simpa using hk)]
  refine congrArg (PartySteps.send _) (funext fun r => funext fun _ => ?_)
  show (if t.receivers = ∅ then _ else _) = _
  rw [if_pos hn]
/-- The steps after a round of shows on the claims c, where the program goes on as k. -/
def afterShows (r₃ : Broadcast G) (c : List (Relation MoulinHelped.Affine)) (k : List (Fp × MoulinHelped.Affine) → Program MoulinHelped.Affine (Outputs MoulinHelped.Affine)) (a : Bool → ℕ) (seen : List OpenedRelation)
    (n : ℕ) : EarlyRest G := fun r _ =>
  t.plan.openings t i (k (resultsOf c a r)) (assign c a).2 (seen ++ (lessMasks c a).zip (shownBySum c.length r)) n (fun _ => {}) >>= finish t i r₃
def showSent (n : ℕ) (c : List (Relation MoulinHelped.Affine)) (a : Bool → ℕ) (x : PartyState G → Message G) : Outgoing G (PartyState G) :=
  { body := fun o => { x o with sum := showSum t.plan t i n c a o } }
theorem shows_send (r₃ : Broadcast G) {p : Program MoulinHelped.Affine (Outputs MoulinHelped.Affine)} {c k} (h : Unrolls p c k) (a seen n x) :
    t.plan.openings t i p a seen n x >>= finish t i r₃ = .send (showSent t i n c a x) (afterShows t i r₃ c k a seen (n + 1)) := by
  rw [shows_opens _ t i h]; rfl

/-- A plain batch of K attempts. -/
structure IsPlain (t : MoulinHelped.Task G) (K : ℕ) : Prop where
  form : ∃ S key, ∃ w : ℕ × Finset ℕ, t = .batch S key ⟨K, 0, w.1, w.2⟩
  size : 4 ≤ K ∧ K ≤ 32 ∧ K % 4 = 0
  few : #t.signers ≤ 128
variable {t} {K : ℕ}
namespace IsPlain
variable (h : IsPlain t K)
include h
theorem k : t.slots = 0 := by obtain ⟨S, key, w, rfl⟩ := h.form; rfl
theorem new : t.receivers = ∅ := by obtain ⟨S, key, w, rfl⟩ := h.form; rfl
theorem attempts : t.attempts = K := by obtain ⟨S, key, w, rfl⟩ := h.form; rfl
theorem audits : t.audits = K := by rw [Task.audits, if_pos h.k, h.attempts]
theorem cands : t.candidates = 2 * K := by rw [Task.candidates, h.audits, h.attempts]; ring
theorem keepers : t.holders = t.parties := by obtain ⟨S, key, w, rfl⟩ := h.form; rfl
theorem sizes : t.plan.signs = 62716 * K ∧ t.plan.masks = 3981 * K ∧ t.plan.kept = 6130 * K + 2816 + t.macCount.1 ∧ t.plan.keptModQ = 5632 * K + t.macCount.2 ∧
    t.plan.products = 72329 * K ∧ t.plan.firstKeptMask = 5632 * K + 2816 := by obtain ⟨S, key, w, rfl⟩ := h.form; simp only [Task.plan, and_self]
theorem run (e live) : t.plan.program e live = batchProgram t.row (cell true) e K live := by obtain ⟨S, key, w, rfl⟩ := h.form; simp only [Task.plan]
theorem kind : ∀ S key ρ, t ≠ .reshare S key ρ := by obtain ⟨S, key, w, rfl⟩ := h.form; simp
theorem counts : (t.plan.count t false).1 = 66697 * K + 32 + 16 * t.plan.k1 + 16 * t.plan.k2 ∧ t.plan.count t true = (6130 * K + 2824 + t.macCount.1, 5632 * K + 16 + t.macCount.2) := by
  obtain ⟨a, b⟩ := count_eq t.plan h.kind
  obtain ⟨s1, s2, s3, s4, -⟩ := h.sizes
  rw [a, b, s1, s2, s3, s4]; exact ⟨by ring, by congr 1 <;> ring⟩
theorem guards : t.macCount.1 = 4 + 1284 * K ∧ t.macCount.2 ≤ 1536 + 1032 * K := by
  have := h.few
  refine ⟨by rw [Task.macCount, h.attempts], ?_⟩
  rw [Task.macCount, h.attempts]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
theorem small : Plan.Small t.plan t := by
  have := h.guards
  obtain ⟨s1, -, -, -, s5, -⟩ := h.sizes
  obtain ⟨c1, c2⟩ := h.counts
  have := h.size
  have k1 : 0 < t.plan.k1 ∧ t.plan.k1 ≤ 2 ^ 16 := Check.best_le _ 16
  have k2 : t.plan.k1 + t.plan.k2 ≤ 2 ^ 11 + 2 ^ 11 := by
    have m := fun j => List.le_of_mem_argmin (m := j) (f := fun j => 2 ^ j + ceilDiv t.plan.products (2 ^ j)) (l := List.range 17) (a := 11) (by simp)
    cases e : (List.range 17).argmin fun j => 2 ^ j + ceilDiv t.plan.products (2 ^ j) with
    | none => exact absurd (List.argmin_eq_none.1 e) (by simp)
    | some j =>
      have := m j (Option.mem_def.2 e)
      have p : ceilDiv t.plan.products (2 ^ 11) ≤ 2 ^ 11 := by unfold ceilDiv; omega
      rw [Plan.k2, Plan.k1, e, Option.getD_some]; omega
  exact ⟨⟨h.k, h.new⟩, by omega, by omega, h.kind, by rw [c1, c2]; dsimp only; omega⟩
theorem rounds : t.rounds = let S := t.partyList; let R := t.rounders.sort (· ≤ ·)
    [[.nonces, .octets R], [.deal false, .deal true, .octets S, .word 64],
     [.sum t.dealers [(false, 62716 * K)], .echo "dealt" S S, .toCoordinator R [(true, 5632 * K)], .word 64],
     [.sum t.dealers [(false, 3136 * K)], .octets R, .toCoordinator S [(false, 40), (true, 40)], .image (1536 * K)],
     [.sum t.dealers [(false, 3168 * K)]], [.sum t.dealers [(false, 629 * K)]], [.sum t.dealers [(false, 75 * K)]],
     [.sum t.dealers [(false, 30 * K)]], [.sum t.dealers [(false, 15 * K)]], [.sum t.dealers [(false, 244 * K)]]] ++ checkRounds t ++
    [[.batched "load" (false, 2816)], [.echo "loaded" S S [(false, t.groups 2816)]],
     [.sum (S.filter (· ∉ t.signers)) [(false, 512 + 2788 * K), (true, (8 + 8 * #t.signers) * K)]]] := by
  obtain ⟨S, key, w, rfl⟩ := h.form; rfl
theorem live_lt {r : Broadcast G} {a} (ha : AuditIs a t r) : ∀ k < K, ∃ hk : k < a.live.val.length, a.live.val[k].val = candidateOf t r k ∧ candidateOf t r k < 2 * K := by
  intro k hk
  have len : (lives t r).length = K := (lives_length ha.card).trans h.attempts
  have e : nats a.live.val = lives t r := ha.live
  have l : k < a.live.val.length := by have := congrArg List.length e; simp [nats] at this; omega
  have g : candidateOf t r k = (lives t r)[k] := by rw [live_eq, List.getD_eq_getElem]
  refine ⟨l, ?_, by rw [g, ← h.cands]; exact (mem_lives.1 (List.getElem_mem _)).1⟩
  rw [g]; simp only [← e, nats, List.getElem_map]
end IsPlain
theorem isPlain {t : MoulinHelped.Task G} (s : Sound t) {S key K} (e : t = .batch S key K) (hk : t.slots = 0) : IsPlain t t.attempts := by
  subst e
  obtain ⟨K, k, w, T⟩ := K
  obtain rfl : k = 0 := hk
  have := s.task; have le := s.olds_le
  rw [Task.partyList, length_sort] at le
  exact ⟨⟨S, key, (w, T), rfl⟩, by simp only [Task.Ok, Task.attempts] at this ⊢; simp at this; omega, (card_le_card (Task.keepers_old _)).trans le⟩
end Refine.Helped.Plain
