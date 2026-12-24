import MoulinHelped.Adaptive.Proof.CheckOnA
/-! # The run that takes the reply -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk.Reply
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}
variable {b : PrepRun G} {i j : Party G} {u : ℕ → Pair}

/-- The run after the reply, in the game. -/
def got (z : Stand G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (u : ℕ → Pair) : PrepRun G :=
  letI := Bad.of z.fallen; heard a r (z.names c p) u
/-- The state with b at place c, and the tags τ. -/
def put (z : Stand G) (c : ℕ) (b : PrepRun G) (τ : List (Tag G)) : Stand G := { z with w := { z.w with runs := z.w.runs.set c b, tags := τ } }
/-- The private part in the view. -/
def priv (S : Spot G) (z : Stand G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) : Private G :=
  ⟨(mask S z (got z c r p a 0)).own.1.named, p.received, ∅⟩
/-- The table of the view after the reply. -/
def tab (S : Spot G) (z : Stand G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) : Table G :=
  table S (put z c (got z c r p a 0) [])

theorem sid_old (h : Takes z I c r p a k) (hp : a.transcript.past ≠ []) : a.transcript.sid = some I := by
  let := Bad.of z.fallen
  exact (Stop.rid_cons a.transcript r hp).symm.trans h.2.1
theorem takes_task (h : Takes z I c r p a k) : a.transcript.task = I.1 := by
  let := Bad.of z.fallen
  exact (Stop.rid_task h.2.1).symm
theorem takes_seat (ht : Tame z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) : S.Seat c a := by
  refine ⟨ha, takes_task h, ?_⟩
  by_cases hp : a.transcript.past = []
  · let := Bad.of z.fallen
    obtain ⟨a', e, -, hn⟩ := hears_inr.1 h.2.2
    cases h.1.symm.trans e
    have s := h.2.1
    simp only [Transcript.sid, hp, List.getLast?_singleton, Option.map_some, Option.some.injEq] at s
    rw [← s]
    simp only [(ht c a h.1).1.2, if_true, (hn (by simp [hp])).1]
  · exact ((ht c a h.1).2.1 S.I (sid_old h hp)).1
theorem takes_names (hS : S.Ok) (h : Takes z S.I c r p a k) : z.names c p = p := by
  refine if_neg fun ⟨a', e, n⟩ => n ?_
  cases h.1.symm.trans e
  rw [takes_task h]; exact hS.plain
theorem got_sid (h : Takes z I c r p a k) : (got z c r p a u).transcript.sid = some I := h.2.1
theorem got_streams (h : Takes z I c r p a k) : (owned z (got z c r p a u)).streams = (owned z (got z c r p a 0)).streams := by
  funext j
  rw [owned_streams (got_sid h), owned_streams (got_sid h)]; rfl
theorem got_old (h : Takes z I c r p a k) (hp : a.transcript.past ≠ []) : (owned z (got z c r p a u)).streams = (owned z a).streams := by
  funext j
  rw [owned_streams (got_sid h), owned_streams (sid_old h hp)]
  simp only [got, heard, List.length_eq_zero_iff, if_neg hp]
/-- The static run after the reply is the masked run after the reply. -/
theorem heard_seen (hS : S.Ok) (ht : Tame z) (hl : Live S z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) :
    (letI := Bad.of S.C; heard (seen S z c a) r (priv S z c r p a) u) = mask S z (got z c r p a u) := by
  have seat := takes_seat ht ha h
  have gs := got_streams (u := u) h
  by_cases hp : a.transcript.past = []
  · have ns : a.transcript.sid ≠ some S.I := by simp [Transcript.sid, hp]
    obtain ⟨f1, f2, -, f4⟩ := (ht c a h.1).2.2 hp
    simp only [seen, if_pos seat, if_neg ns, if_pos hp, idle, priv, mask, gs]
    simp only [got, heard, takes_names hS h, hp, f1, f2, f4, seat.2.1, List.length_nil, if_true, corrupt_of]
    congr 3
    funext j
    by_cases hC : j ∈ S.C
    · simp only [hC, true_or, if_true]
    by_cases hj : j ∈ S.I.1.parties
    · have hF : j ∉ z.fallen := fun m => disjoint_left.1 hl.1 m (mem_sdiff.2 ⟨hj, hC⟩)
      simp only [hC, hj, hF, false_or, if_true, if_false]
      split_ifs <;> rfl
    · simp only [hC, hj, if_false, ite_self]
  · have os := got_old (u := u) h hp
    simp only [seen, if_pos seat, if_pos (sid_old h hp), priv, mask, os]
    simp only [got, heard, takes_names hS h, List.length_eq_zero_iff, if_neg hp]

theorem keys_put (ht : Tame z) (seat : S.Seat c a) (hc : z.w.runs[c]? = some a) (hb : b.party = a.party) (h : b.transcript.sid = some S.I)
    (τ : List (Tag G)) : keys S (put z c b τ) i = if i = a.party then (owned z b).streams else keys S z i := by
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  split_ifs with e
  · rw [e, ← hb]
    refine keys_of (z := put z c b τ) (c := c) (List.getElem?_set_self hlt) h fun c' b' hc' e' h' => ?_
    by_contra n
    exact n (tame_one ht seat.2.2 ((List.getElem?_set_ne (Ne.symm n)).symm.trans hc') (e'.trans hb) h')
  · let := Bad.of z.fallen
    have := Stop.find?_set_map (fun x : PrepRun G => decide (x.party = i ∧ x.transcript.sid = some S.I)) (fun x => if x.party = i then some x else none)
      z.w.runs c a b hc (by simp [hb, Ne.symm e]) (by simp [hb, Ne.symm e])
    have key (l : List (PrepRun G)) : (l.find? fun x => decide (x.party = i ∧ x.transcript.sid = some S.I)).map
        (fun x => if x.party = i then some x else none) = (l.find? fun x => decide (x.party = i ∧ x.transcript.sid = some S.I)).map some := by
      generalize e : List.find? _ l = o
      rcases o with _ | x
      · rfl
      · have := List.find?_some e
        simp only [decide_eq_true_eq] at this
        simp [this.1]
    rw [key, key] at this
    have := Option.map_injective (Option.some_injective _) this
    unfold keys
    exact congrArg (fun o : Option (PrepRun G) => o.elim 0 fun b => (owned z b).streams) (by convert this; rfl)
theorem table_put (ht : Tame z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) (hb : b.party = a.party) (hs : b.transcript.sid = some S.I)
    (e : (owned z b).streams = (owned z (got z c r p a 0)).streams) (τ : List (Tag G)) : table S (put z c b τ) = tab S z c r p a := by
  have seat := takes_seat ht ha h
  funext i j
  simp only [tab, table, keys_put ht seat h.1 hb hs, keys_put ht seat h.1 (b := got z c r p a 0) rfl (got_sid h), e]
  rfl
end MoulinHelped.Adaptive.Chk.Reply
