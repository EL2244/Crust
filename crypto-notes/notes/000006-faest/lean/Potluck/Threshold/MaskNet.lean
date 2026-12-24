import Potluck.Threshold.MaskLazy
/-! # One request: what its answers show, and what `settle` does -/
namespace Faest.Thr.Masks
open Prog hiding pure bind
open Group
variable {G : Group} (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P)

theorem plus_comm (a b : G.Word) : G.plus a b = G.plus b a := Vector.ext fun _ _ => by
  simp only [plus, Vector.getElem_zipWith]; exact GF.add_comm _ _
theorem plus_assoc (a b c : G.Word) : G.plus (G.plus a b) c = G.plus a (G.plus b c) := Vector.ext fun _ _ => by
  simp only [plus, Vector.getElem_zipWith]; exact GF.add_assoc _ _ _
theorem plus_self (a b : G.Word) : G.plus a (G.plus b b) = a := Vector.ext fun _ _ => by
  simp only [plus, Vector.getElem_zipWith, GF.add_self, GF.add_zero]

theorem foldr_plus (l : List G.Word) (a d : G.Word) : l.foldr G.plus (G.plus a d) = G.plus (l.foldr G.plus a) d := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.foldr_cons, ih, plus_assoc]

theorem foldr_single {l : List G.Party} (hl : l.Nodup) (h) (g : G.Party → G.Word) (b d : G.Word) :
    (l.map fun j => if j = h then G.plus (g j) d else g j).foldr G.plus b =
      (l.map g).foldr G.plus (if h ∈ l then G.plus b d else b) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, ih hl.2, List.mem_cons]
    by_cases e : a = h
    · subst e; simp only [hl.1, ite_true, ite_false, true_or, foldr_plus, plus_assoc, plus_comm d]
    · simp only [e, Ne.symm e, ite_false, false_or]

abbrev Vs (G : Group) := G.Party → G.Word

def answerOf (r : Request G) (i : G.Party) (x : Vs G) (c : Ms G) : G.Word :=
  (((G.members r.Q).filter (· ≠ i)).map fun j => c (G.pair i j)).foldr G.plus (x i)

structure Same (r : Request G) (votes : List (Vote G)) (e : List G.Party) (x : Vs G) (c : Ms G) (x' : Vs G) (c' : Ms G) : Prop where
  y : ∀ i, G.voted votes r i = true → answerOf r i x c = answerOf r i x' c'
  out : ∀ i ∈ e, ∀ j, c (G.pair i j) = c' (G.pair i j)

def Done (votes : List (Vote G)) (e : List G.Party) (r : Request G) : Prop :=
  ∀ i ∈ G.members r.Q, i ∈ e ∨ G.voted votes r i = true

variable {r : Request G} {votes new : List (Vote G)} {e : List G.Party} {x x' : Vs G} {b : Base G}

theorem voted_iff {i} : G.voted votes r i = true ↔ ∃ v ∈ votes, v.req = r ∧ v.party = i := by simp [voted]

theorem voted_mono (h : ∀ v ∈ votes, v ∈ new) {i} (hv : G.voted votes r i = true) : G.voted new r i = true :=
  voted_iff.2 ((voted_iff.1 hv).imp fun v hv => ⟨h v hv.1, hv.2⟩)

theorem silent_none : G.silent votes e r = none ↔ Done votes e r := by
  simp only [silent, Done, List.find?_eq_none, decide_eq_true_eq, ← not_or, Classical.not_not]

theorem same_id (h : ∀ i, G.voted votes r i = true → x i = x' i) (c) : Same r votes e x c x' c :=
  ⟨fun i hi => by simp only [answerOf, h i hi], fun _ _ _ => rfl⟩

theorem remask_inj (h) (c d : Ms G) (he : G.remask votes r h x x' c = G.remask votes r h x x' d) : c = d := by
  have inv (c) : G.remask votes r h x x' (G.remask votes r h x x' c) = c := by
    funext p
    simp only [remask]
    generalize (if p.1 = h then p.2 else p.1) = i
    split
    · rw [plus_assoc, plus_self]
    · rfl
  rw [← inv c, he, inv]

theorem remask_pair {h i : G.Party} (hi : i ≠ h) (c j) : G.remask votes r h x x' c (G.pair i j) =
    if j = h ∧ G.voted votes r i = true then G.plus (c (G.pair i j)) (G.plus (x i) (x' i)) else c (G.pair i j) := by
  by_cases e : j = h
  · have : (if (G.pair i h).1 = h then (G.pair i h).2 else (G.pair i h).1) = i := by
      unfold pair; by_cases l : i ≤ h <;> simp [l, hi]
    simp only [remask, e, this]
  · have this (o) : G.pair i j ≠ G.pair o h := by unfold pair; split <;> split <;> simp [hi, e]
    simp only [remask, this, e, false_and, ite_false]

theorem same_remask {h} (hs : G.silent votes e r = some h) (hx : ∀ i ∈ e, G.voted votes r i = true → x i = x' i) (c) :
    Same r votes e x c x' (G.remask votes r h x x' c) := by
  have hm : h ∈ G.members r.Q := List.mem_of_find?_eq_some hs
  have ⟨h1, h2⟩ : h ∉ e ∧ ¬ G.voted votes r h = true := of_decide_eq_true (List.find?_some hs :)
  refine ⟨fun i hi => ?_, fun i hi j => ?_⟩
  · have ne : i ≠ h := by rintro rfl; exact h2 hi
    have nd : ((G.members r.Q).filter (· ≠ i)).Nodup := ((List.nodup_finRange _).filter _).filter _
    simp only [answerOf, remask_pair ne, hi, and_true]
    rw [foldr_single nd, ite_eq_left (List.mem_filter.2 ⟨hm, decide_eq_true ne.symm⟩), plus_comm (x' i), plus_assoc, plus_self]
  · rw [remask_pair (by rintro rfl; exact h1 hi)]
    split
    · rename_i hv; rw [hx i hi hv.2, plus_self]
    · rfl

/-- The true values of a request. -/
def truth (b : Base G) (r : Request G) : Vs G := fun i =>
  G.scaled r i (G.eval ((b.sessions.lookup r.sid).elim G.noCoins (·.2[i])).s r.mu)

def VoteOk (b : Base G) (v : Vote G) : Prop :=
  (b.sessions.lookup v.req.sid).isSome ∧ val H (G.C.digest pk v.msg) = v.req.mu

/-- A release is that of a complete request. -/
def RelOk (b : Base G) (votes : List (Vote G)) (o : Sid G × Bits × G.C.Mu) : Prop :=
  ∃ v ∈ votes, o = (v.req.sid, v.msg, v.req.mu) ∧ Done votes b.corrupt v.req

/-- New honest votes for `r`, and newly exposed corrupt parties. -/
structure Move (b : Base G) (r : Request G) (votes new : List (Vote G)) (extra : List G.Party) (vf : Vs G → Vs G) : Prop where
  sub : ∀ v ∈ votes, v ∈ new
  fresh : ∀ v ∈ new, v ∈ votes ∨ (v.req = r ∧ VoteOk H pk b v ∧ v.party ∈ G.members r.Q ∧ v.party ∉ b.corrupt)
  bad : ∀ i ∈ extra, i ∈ b.corrupt
  value : ∀ x i, vf x i = if i ∈ extra then truth b r i else x i

variable {H pk} in
theorem Move.voted {extra vf} (mv : Move H pk b r votes new extra vf) {r' i} (h : G.voted new r' i = true) :
    G.voted votes r' i = true ∨ (r' = r ∧ i ∈ G.members r.Q ∧ i ∉ b.corrupt) := by
  obtain ⟨v, hv, rfl, rfl⟩ := voted_iff.1 h
  exact (mv.fresh v hv).imp (fun h => voted_iff.2 ⟨v, h, rfl, rfl⟩) fun h => ⟨h.1, h.2.2⟩

/-- The simulator's values are true wherever the adversary could tell. -/
def Known (b : Base G) (r : Request G) (votes : List (Vote G)) (e : List G.Party) (x : Vs G) : Prop :=
  ∀ i, G.voted votes r i = true → i ∈ e ∨ Done votes e r → x i = truth b r i

theorem settle_spec {extra vf} (mv : Move H pk b r votes new extra vf) (hv : ∀ v ∈ new, VoteOk H pk b v)
    (he : ∀ i ∈ e, i ∈ b.corrupt) (hx : Known b r votes e x) (rel) :
    ∃ (x' : Vs G) (Ψ : Ms G → Ms G) (rel' : List _),
      (∀ c, (G.settle r votes new ⟨c, x, e⟩ (extra ++ e) (vf x)).simulate (core G k pk) ⟨b, rel⟩ =
        .pure (⟨Ψ c, x', extra ++ e⟩, ⟨b, rel'⟩)) ∧
      (∀ c d, Ψ c = Ψ d → c = d) ∧ (∀ c, Same r votes e x c x' (Ψ c)) ∧ Known b r new (extra ++ e) x' ∧
      ∀ o ∈ rel', o ∈ rel ∨ RelOk b new o := by
  cases h1 : G.silent votes e r with
  | none =>
    have d := silent_none.1 h1
    refine ⟨x, id, rel, fun c => by simp only [settle, h1]; rfl, fun _ _ => id, same_id fun _ _ => rfl,
      fun i hi _ => hx i ?_ (.inr d), fun _ => .inl⟩
    exact (mv.voted hi).elim id fun h => (d i h.2.1).resolve_left fun m => h.2.2 (he i m)
  | some h =>
    by_cases c : G.silent new (extra ++ e) r = none ∧ ∃ v, new.find? (·.req = r) = some v
    · obtain ⟨h2, v, h3⟩ := c
      have m := List.mem_of_find?_eq_some h3
      obtain rfl : v.req = r := of_decide_eq_true (List.find?_some h3 :)
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hv v m).1
      refine ⟨truth b v.req, _, (v.req.sid, v.msg, v.req.mu) :: rel, fun c => ?_, remask_inj h,
        same_remask h1 fun i hi hv => hx i hv (.inl hi), fun _ _ _ => rfl,
        List.forall_mem_cons.2 ⟨.inr ⟨v, m, rfl, fun i hi => (silent_none.1 h2 i hi).imp
          (fun m => (List.mem_append.1 m).elim (mv.bad i) (he i)) id⟩, fun _ => .inl⟩⟩
      unfold truth
      simp only [settle, h1, h2, h3, simulate_query, core, hs]
      rfl
    · refine ⟨vf x, _, rel, fun _ => ?_, remask_inj h, same_remask h1 fun i hi hv => ?_, fun i hi hd => ?_, fun _ => .inl⟩
      · simp only [settle, h1]
        split
        · rename_i a b; exact (c ⟨a, _, b⟩).elim
        · rfl
      · rw [mv.value, hx i hv (.inl hi), ite_self]
      · have m : i ∈ extra ++ e := hd.resolve_right fun d => c ⟨silent_none.2 d, Option.isSome_iff_exists.1
          (List.find?_isSome.2 ((voted_iff.1 hi).imp fun v h => ⟨h.1, decide_eq_true h.2.1⟩))⟩
        rw [mv.value]
        split
        · rfl
        · rename_i n
          have m := (List.mem_append.1 m).resolve_left n
          exact hx i ((mv.voted hi).resolve_right fun h => h.2.2 (he i m)) (.inl m)

end Faest.Thr.Masks
