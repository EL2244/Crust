import MoulinHelped.Adaptive.Proof.MoreTurn
/-! # A move of four rounds on both sides: states, pads and the forms of a round -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More.Pair
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {e : ℕ → Party G → OutputShares} {a : OnlineRun G} {π β : Table G} {S : Finset (Party G)}

/-! ## The left state from the right one -/
/-- The left run. -/
def upRun (e : ℕ → Party G → OutputShares) (b : OnlineRun G) : OnlineRun G := { b with own := (b.own.1, b.own.2 + e b.own.1 b.party) }
/-- The left start. -/
def upStart (e : ℕ → Party G → OutputShares) (u : Start G) : Start G := { u with a := upRun e u.a, s := lifted e u.s }
theorem up_runs : (lifted e s).runs = s.runs.map (upRun e) := rfl
theorem prelude_up (hs : z.s = lifted e z'.s) (t : Turn G) : prelude z t = (prelude z' t).map (upStart e) := by
  cases t with
  | sign c ts msg x =>
    simp only [prelude, hs, up_runs, List.getElem?_map, List.length_map]
    cases z'.s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.bind_some, upRun]
      cases a.result.join with
      | none => rfl
      | some pool =>
        simp only [Option.bind_some]
        split_ifs
        · simp only [Option.map_some, upStart, lifted, List.map_append, List.map_set]; rfl
        · rfl
  | reply c r x =>
    have : (lifted e z'.s).fast = z'.s.fast := rfl
    simp only [prelude, hs, up_runs, List.getElem?_map, this]
    cases z'.s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.bind_some]
      cases z'.s.fast.waits.lookup c with
      | none => rfl
      | some k => simp only [Option.map_some, upStart, State.onward, lifted, List.map_set]; rfl
theorem called_up {α : Type} {p : PostCommit G α} (h : ∀ key share, .store key share ∉ p.asks g) :
    (lifted e s).called g (upRun e a) p = lifted e (s.called g a p) := by
  unfold State.called
  generalize p.asks g = m at h
  induction m generalizing s with
  | nil => rfl
  | cons x m ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih fun key share k => h key share (List.mem_cons_of_mem _ k)]
    congr 1
    cases x
    case store key share => exact absurd List.mem_cons_self (h key share)
    all_goals rfl
theorem flow_asks (key share) : .store key share ∉ (flowAt g C i d).asks g := by
  let _ : Bad := ⟨fun _ => False⟩
  unfold flowAt
  dsimp only
  split
  · rw [short_eq]; simp [PartySteps.asks]
  · unfold shortGv
    simp only [PartySteps.asks]
    split_ifs <;> simp [PartySteps.asks]
  · simp [shortAcc, PartySteps.asks]
  · simp [shortShut, PartySteps.asks]
  · simp [PartySteps.asks]
theorem flew_up {c : ℕ} {f k v} : ((lifted e s).flew c (upRun e a) f k v).2 = lifted e (s.flew c a f k v).2 := by
  simp only [State.flew, lifted, List.map_set]; rfl
theorem shares_up {no : ℕ} (h : ∃ b ∈ (lifted e s).runs, b.party = i ∧ b.own.1 = no) : (lifted e s).sharesOf no i = s.sharesOf no i + e no i := by
  obtain ⟨b, hb, e1, e2⟩ := h
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
  simp only [State.sharesOf, up_runs, List.find?_map]
  have : (fun b : OnlineRun G => decide (b.party = i ∧ b.own.1 = no)) ∘ upRun e = fun b => decide (b.party = i ∧ b.own.1 = no) := rfl
  rw [this]
  rcases hx : s.runs.find? fun b => b.party = i ∧ b.own.1 = no with _ | x
  · exact absurd (decide_eq_true ⟨e1, e2⟩) (List.find?_eq_none.1 hx b₀ hb₀)
  · have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    simp only [hx, Option.map_some, Option.elim, upRun, this.1, this.2]
theorem shares_set {c : ℕ} {b : OnlineRun G} (h : s.runs[c]? = some a) (runs : s₁.runs = s.runs.set c b) (e1 : b.party = a.party) (e2 : b.own = a.own) :
    s₁.sharesOf = s.sharesOf := by
  have key (m : List (OnlineRun G)) (no i) : ((m.find? fun b => b.party = i ∧ b.own.1 = no).elim 0 (·.own.2) : OutputShares) =
      (((m.map fun b => (b.party, b.own)).find? fun b => b.1 = i ∧ b.2.1 = no).elim 0 (·.2.2)) := by
    rw [List.find?_map]
    show _ = ((m.find? fun b => b.party = i ∧ b.own.1 = no).map _).elim 0 _
    cases m.find? _ <;> rfl
  funext no i
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp only [State.sharesOf, key, runs, List.map_set, e1, e2]
  rw [← List.getElem_map (fun b : OnlineRun G => (b.party, b.own)) (h := by simpa using lt), List.set_getElem_self]

/-! ## Pads -/
/-- The stream that party i shares with k, with its sign. -/
def arc (π : Table G) (i k : Party G) : Vals := if i < k then nth (π i k .online) else -nth (π k i .online)
theorem pad_eq (hi : i ∈ S) : padAmong π S i = ∑ k ∈ S.erase i, arc π i k := by
  simp only [padAmong, padOver, if_pos hi, arc]
theorem pad_insert : padAmong π (insert i S) i = ∑ k ∈ S.erase i, arc π i k := by
  rw [pad_eq (mem_insert_self _ _), erase_insert_eq_erase]
theorem arc_swap (h : i ≠ j) : arc π j i = -arc π i j := by
  unfold arc
  rcases lt_or_gt_of_ne h with lt | lt
  · rw [if_pos lt, if_neg lt.not_gt]
  · rw [if_neg lt.not_gt, if_pos lt, neg_neg]
theorem pad_pair (h : i ≠ j) : padAmong π {i, j} i = arc π i j := by
  rw [pad_insert, erase_eq_of_notMem (by simpa using h), sum_singleton]
theorem arc_away (away : ∀ a b, a ∈ P ∨ b ∈ P → β a b = 0) (h : i ∈ P ∨ j ∈ P) : arc (π + β) i j = arc π i j := by
  simp only [arc, Pi.add_apply, away i j h, away j i h.symm, Pi.zero_apply, add_zero]
theorem pad_away (away : ∀ a b, a ∈ P ∨ b ∈ P → β a b = 0) (hi : i ∈ P) : padAmong (π + β) S i = padAmong π S i := by
  by_cases m : i ∈ S
  · rw [pad_eq m, pad_eq m]; exact sum_congr rfl fun k _ => arc_away away (.inl hi)
  · simp only [padAmong, padOver, if_neg m]
theorem pad_away' (away : ∀ a b, a ∈ P ∨ b ∈ P → β a b = 0) : padAmong (π + β) (insert i ((S ∩ P) \ F)) i = padAmong π (insert i ((S ∩ P) \ F)) i := by
  rw [pad_insert, pad_insert]
  exact sum_congr rfl fun k hk => arc_away away (.inr (mem_inter.1 (mem_sdiff.1 (mem_of_mem_erase hk)).1).2)
/-- The pad of j in the game splits into the pads with the parties outside P and with those of P. -/
theorem pad_split (hj : j ∈ S) (out : j ∉ P) (sub : F ⊆ P) :
    padAmong π (S \ F) j = padAmong π (insert j (S \ insert j P)) j + padAmong π (insert j ((S ∩ P) \ F)) j := by
  rw [pad_eq (mem_sdiff.2 ⟨hj, fun m => out (sub m)⟩), pad_insert, pad_insert, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext k
    have := @sub k
    simp only [mem_erase, mem_sdiff, mem_union, mem_insert, mem_inter]
    tauto
  · rw [disjoint_left]
    intro k h h'
    simp only [mem_erase, mem_sdiff, mem_insert, mem_inter] at h h'
    tauto
theorem pad_more (hi : i ∉ insert j P) (out : j ∉ P) (sub : F ⊆ P) : padAmong π (insert i ((S ∩ insert j P) \ F)) i =
    (if j ∈ S then padAmong π {i, j} i else 0) + padAmong π (insert i ((S ∩ P) \ F)) i := by
  have ne : i ≠ j := fun e => hi (e ▸ mem_insert_self _ _)
  rw [pad_insert, pad_insert (S := (S ∩ P) \ F)]
  split_ifs with hj
  · rw [pad_pair ne, ← sum_insert (by simp [out])]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    have := @sub k
    simp only [mem_erase, mem_sdiff, mem_insert, mem_inter]
    constructor
    · tauto
    · rintro (rfl | h)
      · exact ⟨ne.symm, ⟨hj, .inl rfl⟩, fun m => out (sub m)⟩
      · tauto
  · rw [zero_add]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_erase, mem_sdiff, mem_insert, mem_inter]
    constructor
    · rintro ⟨h1, ⟨h2, rfl | h3⟩, h4⟩
      exacts [absurd h2 hj, ⟨h1, ⟨h2, h3⟩, h4⟩]
    · tauto
theorem pads_cancel (hj : j ∉ S) : padAmong π (insert j S) j + ∑ i ∈ S, padAmong π {i, j} i = 0 := by
  rw [pad_insert, erase_eq_of_notMem hj, ← sum_add_distrib]
  refine sum_eq_zero fun k hk => ?_
  have ne : k ≠ j := fun e => hj (e ▸ hk)
  rw [pad_pair ne, arc_swap ne, neg_add_cancel]

/-! ## The forms of a round -/
variable {f : Outgoing G OutputShares} {x v y' : Vals} {L : Links G} {k : ℕ} {c : Coins G}
theorem close_keeps [Bad] (h : Goes (box G g) (Sim.close a f s n) l τ (v, n₁) l₁) : n₁.masks = n.masks ∧ n₁.sent = n.sent := by
  unfold Sim.close at h
  dsimp only at h
  split at h
  · split at h
    · split_ifs at h
      all_goals
        obtain ⟨_, _, _, _, -, -, h⟩ := goes_bind.1 h
        obtain ⟨_, _, _, _, -, -, h⟩ := goes_bind.1 h
        cases (goes_pure.1 h).2.1
        exact ⟨rfl, rfl⟩
    · cases (goes_pure.1 h).2.1; exact ⟨rfl, rfl⟩
  · cases (goes_pure.1 h).2.1; exact ⟨rfl, rfl⟩
/-- The notes with the message y of party i on d. -/
def wrote (n : Notes G) (d : Transcript G) (i : Party G) (y : Vals) : Notes G := { n with sent := update n.sent d (update (n.sent d) i y) }
theorem say_last [Bad] (h : s.Last a) : Sim.say v a f x s n = (fun r => let y := r.1 - ∑ i ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, r.2.sent a.transcript i
    (s.formed a f (y + x), wrote r.2 a.transcript a.party y)) <$> Sim.close a f s n := by
  unfold Sim.say
  dsimp only
  rw [if_pos h, map_eq_pure_bind]
  show (Sim.close a f s n >>= _ : OverIdeal _) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  rfl
theorem say_other [Bad] (h : ¬ s.Last a) : Sim.say v a f x s n = pure (s.formed a f (v + x), wrote n a.transcript a.party v) := by
  unfold Sim.say
  dsimp only
  rw [if_neg h]
  rfl
theorem goes_say [Bad] {r} (h : Goes (box G g) (Sim.say v a f x s n) l τ (r, n₁) l₁) :
    r = s.formed a f (n₁.sent a.transcript a.party + x) ∧ n₁.masks = n.masks := by
  by_cases last : s.Last a
  · rw [say_last last, goes_map] at h
    obtain ⟨⟨S, n₂⟩, h, e⟩ := h
    cases e
    exact ⟨by simp only [wrote, update_self], (close_keeps h).1⟩
  · rw [say_other last] at h
    cases (goes_pure.1 h).2.1
    exact ⟨by simp only [wrote, update_self], rfl⟩
/-- The notes after the streams and the uniform message of a round are read. -/
def drew (a : OnlineRun G) (L : Links G) (n : Notes G) : Lot G × Notes G := spend a (fun v => (v.1, 0, v.2.2)) (linked a L n).2.2
theorem spend_eq (κ : Lot G → Lot G) (hy : n.moved[a.own.1]? = some y) (hc : n.coins[y.k]? = some c) : spend a κ n = (c.round a.party a.place.1 a.place.2,
    { n with coins := n.coins.set y.k { c with round := update c.round a.party (update (c.round a.party) a.place.1
      (update (c.round a.party a.place.1) a.place.2 (κ (c.round a.party a.place.1 a.place.2)))) } }) := by
  simp only [spend, hy, hc, Option.bind_some, Option.map_some, Option.elim]
theorem linked_eq (hy : n.moved[a.own.1]? = some y) (hc : n.coins[y.k]? = some c) : let v := c.round a.party a.place.1 a.place.2; let d := a.transcript
    (linked a L n).1 = (L.lookup d).getD v.1 ∧ (linked a L n).2.1 = (if (L.lookup d).isSome then L else L ++ [(d, v.1)]) ∧
    (linked a L n).2.2.masks = (if (L.lookup d).isSome then n.masks else update n.masks d (nth v.2.2)) ∧
    (linked a L n).2.2.sent = n.sent ∧ (drew a L n).1.2.1 = v.2.1 ∧ (drew a L n).2.masks = (linked a L n).2.2.masks ∧
    (drew a L n).2.sent = n.sent ∧ (drew a L n).2.moved = n.moved ∧ (drew a L n).2.extra = n.extra ∧ (drew a L n).2.sums = n.sums := by
  intro v d
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  unfold drew linked
  rcases e : L.lookup a.transcript with _ | π
  · simp only [Option.elim, spend_eq _ hy hc]
    rw [spend_eq (y := y) _ (by exact hy) (by exact List.getElem?_set_self lt)]
    simp [v, d]
  · simp only [Option.elim, spend_eq _ hy hc]
    simp [v]
end MoulinHelped.Adaptive.More.Pair

