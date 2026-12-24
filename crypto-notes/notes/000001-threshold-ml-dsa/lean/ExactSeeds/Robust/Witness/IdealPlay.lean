import ExactSeeds.Robust.Proof.RulesBase
/-! # The robust form: the game can be played

Short programs run against the parties themselves, among four holders. With one corrupt holder, Top is refused after one honest start,
and the message is signed after two. With two corrupt holders, one honest start is enough, and one attempt takes two requests. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common
open LowerBounds.Exact (fixedHash)
open Protocol (Batch partsOf newOf)
open ExactSeeds.Robust.Proof
open ExactSeeds.Proof (leaves_bind leaves_then leaves_mono leaves_map)
namespace Play

section Tools
variable {τ : Type} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ}
  {up : (y : Empty) → Prog Empty (fun _ => Unit) Unit} {hash : Bytes → Prog Empty (fun _ => Unit) Out} {pk : Online.Key}
  {val : Values Empty (fun _ => Unit) Γ.N ρ τ} {st : State Γ τ} {b : ℕ} {B : Batch Γ.N} {i : Fin Γ.N} {r : Request Γ}
/-- The adversary that makes these asks in order. -/
def play : List (Ask Γ ρ) → Prog (Empty ⊕ Ask Γ ρ) (Two (fun _ => Unit) fun _ => Answer ρ) Unit
  | [] => pure ()
  | x :: l => call (R := Two (fun _ => Unit) fun _ : Ask Γ ρ => Answer ρ) (Sum.inr x) >>= fun _ => play l
/-- Each state in which the program can leave the host meets `P`. -/
def Does {α : Type} (P : State Γ τ → Prop) (p : Prog Empty (fun _ => Unit) (α × State Γ τ)) : Prop := Leaves (fun r => P r.2) p
theorem play_cons {x l} {P P' : State Γ τ → Prop} (h : Does P (host Γ ρ C cap up hash pk val (.inr x) st))
    (k : ∀ s, P s → Does P' ((play l).serve (host Γ ρ C cap up hash pk val) s)) :
    Does P' ((play (x :: l)).serve (host Γ ρ C cap up hash pk val) st) := leaves_bind h fun r => k r.2
theorem play_append {l l'} {P P' : State Γ τ → Prop} (h : Does P ((play l).serve (host Γ ρ C cap up hash pk val) st))
    (k : ∀ s, P s → Does P' ((play l').serve (host Γ ρ C cap up hash pk val) s)) :
    Does P' ((play (l ++ l')).serve (host Γ ρ C cap up hash pk val) st) := by
  have e : play (l ++ l') = play l >>= fun _ => play (Γ := Γ) (ρ := ρ) l' := by
    clear h
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.cons_append, play, ih, bind_assoc]
  rw [e, serve_seq]
  exact leaves_bind h fun r => k r.2
theorem not_both {α : Type} {P P' : α → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Leaves P p) (h' : Leaves P' p)
    (k : ∀ a, P a → ¬ P' a) : False := by
  induction p with
  | ret a => exact k a h h'
  | draw l _ ih => exact let ⟨b, _⟩ := l.support_nonempty; ih b (h b) (h' b)
  | ask x => exact x.elim
theorem does_approve {m} : Does (· = put st i { st.party i with approves := m :: (st.party i).approves })
    (host Γ ρ C cap up hash pk val (.inr (.approve i m)) st) := rfl
theorem does_name {q} : Does (· = { st with batches := st.batches ++ [⟨q, false, false, false⟩] })
    (host Γ ρ C cap up hash pk val (.inr (.name q)) st) := rfl
theorem does_join (hb : st.batches[b]? = some B) (hi : i ∉ C) (m : MayJoin st i b B.req) :
    Does (· = put st i (joinAt (st.party i) b B.req)) (host Γ ρ C cap up hash pk val (.inr (.join i b)) st) := by
  simp only [host, hb]; rw [if_pos ⟨hi, m⟩]; rfl
theorem does_not_join (hb : st.batches[b]? = some B) (hi : i ∈ C) :
    Does (· = st) (host Γ ρ C cap up hash pk val (.inr (.join i b)) st) := by
  simp only [host, hb]; rw [if_neg fun h => h.1 hi]; rfl
theorem does_go {z} (m : MayGo C cap st b B) : Does (fun s => ∃ n o y, s = { st with
      batches := st.batches.set b { B with going := true }, count := n, owner := o, values := y })
    (host Γ ρ C cap up hash pk val (.inr (.go b z 0)) st) := by
  simp only [host, m.1]; rw [if_pos ⟨m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2, fun _ _ => ⟨le_rfl, by simp⟩⟩]
  exact leaves_then fun _ => ⟨_, _, _, rfl⟩
theorem does_ready (hb : st.batches[b]? = some B) (hi : i ∉ C) (j : (st.party i).joined b = some true) (g : B.going = true)
    (s : B.spoiled = false) : Does (· = { put st i ((st.party i).verdict b B.req true) with
      batches := st.batches.set b { B with passed := B.passed || true } })
      (host Γ ρ C cap up hash pk val (.inr (.verdict i b true)) st) := by
  simp only [host, hb]; rw [if_pos ⟨hi, j, by simp [g, s]⟩]; rfl
theorem does_wait (hi : i ∉ C) (m : MayStart st i r) (q : ¬ Quorum C (put st i (startAt (st.party i) r)) r) :
    Does (· = put st i (startAt (st.party i) r)) (host Γ ρ C cap up hash pk val (.inr (.start i r)) st) := by
  simp only [host]; rw [if_pos ⟨hi, m⟩]
  exact (congrArg _ (if_neg q)).mpr rfl
theorem does_fire (hi : i ∉ C) (m : MayStart st i r) (q : Quorum C (put st i (startAt (st.party i) r)) r) :
    Does (fun s => ∃ l z, SignedAfter r.attempts r.msg st l ∧
      s = settleAll r.attempts r.msg (put st i (startAt (st.party i) r)) l z)
      (host Γ ρ C cap up hash pk val (.inr (.start i r)) st) := by
  simp only [host]; rw [if_pos ⟨hi, m⟩]
  exact (congrArg _ (if_pos q)).mpr (leaves_map (leaves_settle val r _) fun _ h => h)
theorem quorum_of (P : Finset (Fin Γ.N)) (c : 2 * Γ.f + 1 ≤ #P)
    (h : ∀ j ∈ P, j ∈ r.O ∧ (j ∈ C ∨ ∃ x ∈ (st.party j).runs, x.req = r)) : Quorum C st r :=
  c.trans (card_le_card fun j hj => mem_filter.2 (h j hj))
theorem not_quorum (P : Finset (Fin Γ.N)) (c : #P < 2 * Γ.f + 1) (h : ∀ j ∉ P, j ∉ C ∧ (st.party j).runs = []) :
    ¬ Quorum C st r := fun q => by
  refine absurd (q.trans (card_le_card fun j hj => by_contra fun n => ?_)) (not_le.2 c)
  simpa [h j n] using (mem_filter.1 hj).2
end Tools

/-- Four holders at the design's slots, of which one may be corrupt. -/
abbrev four : Profile := ⟨4, 1, design, true, fun _ => True⟩
theorem four_valid : four.Valid := ⟨rfl, by decide⟩
/-- A batch of all four holders, with one attempt on new parts and one gate. -/
def stock : BatchReq 4 := ⟨univ, none, 1, 1, 1, [((0, 0), (0, 0))]⟩
/-- A run on the attempt and the gate of this batch. -/
def request (O : Finset (Fin 4)) (m : Bytes) : Request four := ⟨m, O, [(0, 0)], [(0, 0)], 0, 0⟩
variable {τ : Type} {ρ : Rule} {C : Finset (Fin 4)} {up : (y : Empty) → Prog Empty (fun _ => Unit) Unit}
  {hash : Bytes → Prog Empty (fun _ => Unit) Out} {pk : Online.Key} {val : Values Empty (fun _ => Unit) 4 ρ τ} {st : State four τ}
/-- The first two holders approve a message each. The batch is named and joined, it goes on, and these two become ready. -/
def opening (z : ρ.Z) (m m' : Bytes) : List (Ask four ρ) :=
  [.approve (0 : Fin 4) m, .approve (1 : Fin 4) m', .name stock, .join (0 : Fin 4) 0, .join (1 : Fin 4) 0, .join (2 : Fin 4) 0,
    .go 0 z 0, .verdict (0 : Fin 4) 0 true, .verdict (1 : Fin 4) 0 true]
/-- The party approves `m` alone, has no run, and holds the attempt as ready and the gate as free. -/
def Primed (m : Bytes) (p : Local four) : Prop := p.approves = [m] ∧ p.runs = [] ∧ p.ready (0, 0) = true ∧ p.hold .gate (0, 0) = .free
/-- The state after these asks. -/
structure Opened (m m' : Bytes) (st : State four τ) : Prop where
  prep : st.preparers (0, 0) = some univ
  first : Primed m (st.party (0 : Fin 4))
  second : Primed m' (st.party (1 : Fin 4))
  third : (st.party (2 : Fin 4)).approves = [] ∧ (st.party (2 : Fin 4)).runs = []
  settled : st.settled (0, 0) = none
  signed : st.signed = []
  given : st.given = []
theorem mayJoin (st : State four τ) (i : Fin 4) (h : (st.party i).joined 0 = none) : MayJoin st i 0 stock :=
  ⟨mem_univ _, by decide, h, fun k => by cases k <;> simp [partsOf, newOf, stock]⟩
theorem gate_free (p : Local four) : (p.verdict 0 stock true).hold .gate (0, 0) = .free := by
  simp [Local.verdict, newOf, partsOf, stock]
theorem opened (hC : C = {3} ∨ C = {2, 3}) (z : ρ.Z) (m m' : Bytes) (x : τ) : Does (Opened m m')
    ((play (opening z m m')).serve (host four ρ C 1 up hash pk val) (State.start x)) := by
  have all : ∀ j : Fin 4, j ≠ 3 → j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hC with rfl | rfl <;>
  · refine play_cons does_approve ?_; rintro _ rfl
    refine play_cons does_approve ?_; rintro _ rfl
    refine play_cons does_name ?_; rintro _ rfl
    refine play_cons (does_join rfl (by decide) (mayJoin _ _ rfl)) ?_; rintro _ rfl
    refine play_cons (does_join rfl (by decide) (mayJoin _ _ rfl)) ?_; rintro _ rfl
    first
      | refine play_cons (does_join rfl (by decide) (mayJoin _ _ rfl)) ?_
      | refine play_cons (does_not_join rfl (by decide)) ?_
    rintro _ rfl
    refine play_cons (does_go ⟨rfl, rfl, by decide, fun j _ k => ?_, le_rfl⟩) ?_
    · rcases all j (fun e => k (by rw [e]; decide)) with rfl | rfl | rfl <;>
        first | exact Option.some_ne_none true | exact absurd (by decide) k
    rintro _ ⟨n, o, y, rfl⟩
    refine play_cons (does_ready rfl (by decide) rfl rfl rfl) ?_; rintro _ rfl
    refine play_cons (does_ready rfl (by decide) rfl rfl rfl) ?_; rintro _ rfl
    exact ⟨rfl, ⟨rfl, rfl, rfl, gate_free _⟩, ⟨rfl, rfl, rfl, gate_free _⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
theorem mayStart {i : Fin 4} {O m} (p : st.preparers (0, 0) = some univ) (s : Primed m (st.party i)) (hi : i ∈ O) (c : 3 ≤ #O) :
    MayStart st i (request O m) :=
  ⟨hi, c, by simp [request], by simp [request], by simp [request], ⟨by simp [request], Subset.rfl⟩, by simpa [request] using s.2.2.1,
    by simpa [request] using s.2.2.2, by simp [request, p], trivial, by simp [request, s.1]⟩
theorem mem_startAt (p : Local four) (r : Request four) : ∃ x ∈ (startAt p r).runs, x.req = r := ⟨⟨r, [], true⟩, by simp [startAt], rfl⟩

/-- One holder is corrupt and all four are online. The first holder starts. -/
def oneStart (z : ρ.Z) (m : Bytes) : List (Ask four ρ) := opening z m m ++ [.start (0 : Fin 4) (request univ m)]
/-- The second holder starts too. -/
def twoStarts (z : ρ.Z) (m : Bytes) : List (Ask four ρ) := oneStart z m ++ [.start (1 : Fin 4) (request univ m)]
theorem oneStart_waits (z : ρ.Z) (m : Bytes) (x : τ) :
    Does (fun s => ∃ s₀, Opened m m s₀ ∧ s = put s₀ (0 : Fin 4) (startAt (s₀.party (0 : Fin 4)) (request univ m)))
      ((play (oneStart z m)).serve (host four ρ ({3} : Finset (Fin 4)) 1 up hash pk val) (State.start x)) := by
  refine play_append (opened (.inl rfl) z m m x) fun s o => play_cons (does_wait (by decide)
    (mayStart o.prep o.first (mem_univ _) (by decide)) (not_quorum ({0, 3} : Finset (Fin 4)) (by decide) fun j hj => ?_)) ?_
  · rcases (by decide : ∀ j : Fin 4, j ∉ ({0, 3} : Finset (Fin 4)) → j = 1 ∨ j = 2) j hj with rfl | rfl
    exacts [⟨by decide, o.second.2.1⟩, ⟨by decide, o.third.2⟩]
  · rintro _ rfl; exact ⟨s, o, rfl⟩
theorem twoStarts_signs (z : ρ.Z) (m : Bytes) (x : τ) :
    Does (fun s => s.settled (0, 0) = some m ∧ (∀ y, y ∈ s.signed ↔ y = m) ∧ s.given = [] ∧
        (s.party (2 : Fin 4)).approves = [] ∧ (s.party (2 : Fin 4)).runs = [])
      ((play (twoStarts z m)).serve (host four ρ ({3} : Finset (Fin 4)) 1 up hash pk val) (State.start x)) := by
  refine play_append (oneStart_waits z m x) ?_
  rintro _ ⟨s, o, rfl⟩
  refine play_cons (does_fire (by decide) (mayStart o.prep o.second (mem_univ _) (by decide))
    (quorum_of ({0, 1, 3} : Finset (Fin 4)) (by decide) fun j hj => ⟨mem_univ _, ?_⟩)) ?_
  · rcases (by decide : ∀ j : Fin 4, j ∈ ({0, 1, 3} : Finset (Fin 4)) → j = 0 ∨ j = 1 ∨ j = 3) j hj with rfl | rfl | rfl
    exacts [.inr (mem_startAt _ _), .inr (mem_startAt _ _), .inl (by decide)]
  · rintro _ ⟨l, y, hl, rfl⟩
    exact ⟨if_pos ⟨.head _, o.settled⟩, fun w => (hl w).trans (by simp [put, request, o.signed, o.settled]), o.given, o.third⟩
/-- Two holders are corrupt. Each of the other two starts alone beside them, on a request of its own. -/
def splitStarts (z : ρ.Z) (m m' : Bytes) : List (Ask four ρ) :=
  opening z m m' ++ [.start (0 : Fin 4) (request {0, 2, 3} m), .start (1 : Fin 4) (request {1, 2, 3} m')]
theorem splitStarts_both (z : ρ.Z) (m m' : Bytes) (x : τ) :
    Does (fun s => m ∈ s.signed ∧ (s.party (1 : Fin 4)).approves = [m'] ∧
        Quorum ({2, 3} : Finset (Fin 4)) s (request {0, 2, 3} m) ∧ Quorum ({2, 3} : Finset (Fin 4)) s (request {1, 2, 3} m'))
      ((play (splitStarts z m m')).serve (host four ρ ({2, 3} : Finset (Fin 4)) 1 up hash pk val) (State.start x)) := by
  have q (i : Fin 4) (m) (s : State four τ) (h : ∃ x ∈ (s.party i).runs, x.req = request {i, 2, 3} m)
      (c : 3 ≤ #({i, 2, 3} : Finset (Fin 4))) : Quorum ({2, 3} : Finset (Fin 4)) s (request {i, 2, 3} m) :=
    quorum_of ({i, 2, 3} : Finset (Fin 4)) c fun j hj => ⟨hj, (mem_insert.1 hj).elim (fun e => .inr (e ▸ h)) .inl⟩
  refine play_append (opened (.inr rfl) z m m' x) fun s o => play_cons (does_fire (by decide)
    (mayStart o.prep o.first (by decide) (by decide)) (q 0 m _ (mem_startAt _ _) (by decide))) ?_
  rintro _ ⟨l, y, hl, rfl⟩
  refine play_cons (does_fire (by decide) (mayStart o.prep o.second (by decide) (by decide)) (q 1 m' _ (mem_startAt _ _) (by decide))) ?_
  rintro _ ⟨l', y', hl', rfl⟩
  exact ⟨(hl' _).2 (.inl ((hl _).2 (.inr ⟨rfl, _, .head _, o.settled⟩))), o.second.1, q 0 m _ (mem_startAt _ _) (by decide),
    q 1 m' _ (mem_startAt _ _) (by decide)⟩
/-- A rule with no hidden coins. -/
def noCoins : Rule := ⟨Unit, Unit, fun _ _ => .pure (), fun _ _ _ _ => (none, none), fun _ _ _ _ _ => 0⟩
/-- The form of `Always` that lets the corrupt set have `f + 1` members. -/
def OneMore (P : (Γ : Profile) → (ρ : Rule) → Finset (Fin Γ.N) → State Γ (Held ρ) → Prop) : Prop :=
  ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : Prog (Empty ⊕ Ask Γ ρ) (Two (fun _ => Unit) fun _ => Answer ρ) α), Γ.Valid → #C ≤ Γ.f + 1 →
  Leaves (fun r : α × State Γ (Held ρ) => P Γ ρ C r.2)
    (B.serve (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
      (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))
end Play
open Play

section Starts
variable {τ : Type} {ρ : Rule} (up : (y : Empty) → Prog Empty (fun _ => Unit) Unit) (hash : Bytes → Prog Empty (fun _ => Unit) Out)
  (pk : Online.Key) (val : Values Empty (fun _ => Unit) 4 ρ τ) (z : ρ.Z) (m : Bytes) (x : τ)
/-- Witness: among four holders with one corrupt, all online, one honest party has started a run, nothing is signed and Top is refused.
This holds for any values behind the engine. -/
theorem top_refused_after_one : Leaves (fun r => (∃ y ∈ (r.2.party (0 : Fin 4)).runs, y.req = request univ m) ∧ r.2.signed = [] ∧
      host four ρ ({3} : Finset (Fin 4)) 1 up hash pk val (.inr (.top (0, 0))) r.2 = pure (.refused, r.2))
    ((play (oneStart z m)).serve (host four ρ ({3} : Finset (Fin 4)) 1 up hash pk val) (State.start x)) :=
  leaves_mono (oneStart_waits z m x) fun _ ⟨_, o, e⟩ => ⟨e ▸ mem_startAt _ _, e ▸ o.signed, if_neg (not_not.2 (e ▸ o.settled))⟩
/-- Witness: after a second honest start on the same request the message is signed and Top shows, while the third honest online
party has approved nothing and has started no run. This holds for any values behind the engine. -/
theorem signed_after_two : Leaves (fun r => m ∈ r.2.signed ∧ (r.2.party (2 : Fin 4)).approves = [] ∧ (r.2.party (2 : Fin 4)).runs = [] ∧
      host four ρ ({3} : Finset (Fin 4)) 1 up hash pk val (.inr (.top (0, 0))) r.2 = pure (.tops (val.top (0, 0) r.2.values), r.2))
    ((play (twoStarts z m)).serve (host four ρ ({3} : Finset (Fin 4)) 1 up hash pk val) (State.start x)) :=
  leaves_mono (twoStarts_signs z m x) fun _ h => ⟨(h.2.1 m).2 rfl, h.2.2.2.1, h.2.2.2.2, if_pos (by simp [h.1])⟩
end Starts
/-- Control: at `f = 1` the count of approvals of a signed message cannot be raised from `2f + 1 - |C|` to `2f + 2 - |C|`. -/
theorem approvals_tight :
    ¬ Always fun _ Γ _ C _ st => Γ.f = 1 → ∀ m ∈ st.signed, 2 * Γ.f + 2 ≤ #C + #{j ∉ C | m ∈ (st.party j).approves} := fun h =>
  not_both (twoStarts_signs (ρ := noCoins) () [] _) (h 0 four noCoins _ 1 0 0 _ _ four_valid le_rfl) fun r k e => by
    have := (e rfl [] ((k.2.1 _).2 rfl)).trans (Nat.add_le_add_left (card_le_card (t := ({0, 1} : Finset (Fin 4))) fun j hj => ?_) _)
    · exact absurd this (by decide)
    · rcases (by decide : ∀ j : Fin 4, j ∈ ({3} : Finset (Fin 4))ᶜ → j = 2 ∨ j ∈ ({0, 1} : Finset (Fin 4))) j (mem_filter.1 hj).1
        with rfl | o
      · simpa [k.2.2.2.1] using (mem_filter.1 hj).2
      · exact o
/-- Control: at `f = 1` with two corrupt holders, a message can be signed that fewer than `f + 1` honest holders have approved. -/
theorem approvals_need_bound :
    ¬ OneMore fun Γ _ C st => Γ.f = 1 → ∀ m ∈ st.signed, Γ.f + 1 ≤ #{j ∉ C | m ∈ (st.party j).approves} := fun h =>
  not_both (splitStarts_both (ρ := noCoins) () [] [0] _) (h 0 four noCoins _ 1 0 0 _ _ four_valid (by decide)) fun r k e => by
    have := (e rfl [] k.1).trans (card_le_card (t := ({0} : Finset (Fin 4))) fun j hj => ?_)
    · exact absurd this (by decide)
    · rcases (by decide : ∀ j : Fin 4, j ∈ ({2, 3} : Finset (Fin 4))ᶜ → j = 1 ∨ j ∈ ({0} : Finset (Fin 4))) j (mem_filter.1 hj).1
        with rfl | o
      · simpa [k.2.1] using (mem_filter.1 hj).2
      · exact o
/-- Control: at `f = 1` with two corrupt holders, two requests on one attempt can both reach a quorum. -/
theorem one_request_needs_bound : ¬ OneMore fun Γ _ C st => Γ.f = 1 →
    ∀ r r' a, Quorum C st r → Quorum C st r' → a ∈ r.attempts → a ∈ r'.attempts → r = r' := fun h =>
  not_both (splitStarts_both (ρ := noCoins) () [] [0] _) (h 0 four noCoins _ 1 0 0 _ _ four_valid (by decide)) fun r k e =>
    absurd (congrArg Request.msg (e rfl _ _ (0, 0) k.2.2.1 k.2.2.2 (.head _) (.head _))) (by simp [request])
end ExactSeeds.Robust.Witness
