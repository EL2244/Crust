import ExactSeeds.Robust.Proof.Join.StartJoined
/-! # The party that joins -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Start
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Protocol (partsOf)

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} {l : List α} {l' : List β} (e : List.Forall₂ R l l')
    (k : ∀ a ∈ l, ∀ b, R a b → S a b) : List.Forall₂ S l l' := by
  induction e with
  | nil => exact .nil
  | cons r _ ih => exact .cons (k _ List.mem_cons_self _ r) (ih fun a ha => k a (List.mem_cons_of_mem _ ha))

variable {Γ : Profile} {G : Engine Γ}
/-- The parts in the requests of a party's batches have numbers among its batches. -/
theorem parts_le {J : Setup Γ G} {p : J.Party} (U : Usable p) {n : ℕ} {B : J.Book} (hB : p.books[n]? = some B) :
    ∀ y ∈ B.req.attempts, y.1.1 ≤ n ∧ y.2.1 ≤ n := fun y hy => by
  obtain ⟨h1, h2⟩ := (U.carried n B hB).2 y hy
  constructor
  · by_cases e : y.1.1 = n
    exacts [e.le, (h1 e).1.le]
  · by_cases e : y.2.1 = n
    exacts [e.le, (h2 e).1.le]
theorem parts_lt {J : Setup Γ G} {p : J.Party} (U : Usable p) {B : J.Book} (hB : B ∈ p.books) :
    ∀ y ∈ B.req.attempts, y.1.1 < p.books.length ∧ y.2.1 < p.books.length := fun y hy => by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
  have := parts_le U hn y hy
  have := (List.getElem?_eq_some_iff.1 hn).1
  omega
section More
variable {J : Setup Γ G} {p : J.Party} (U : Usable p) {φ φ' : ℕ → ℕ} (e : ∀ b < p.books.length, φ' b = φ b) (B : J.Book)
include U e
theorem seens_more {r : Request Γ} {x : Name} {y y' : G.Seen} (S : Seens φ (mem p.books p.notes) r x y y')
    (k : ∀ x ∈ r.attempts ++ r.gates, x.1 < p.books.length) : Seens φ' (mem (p.books ++ [B]) p.notes) r x y y' := by
  obtain ⟨p1, p2, p3, p4⟩ := S.own
  have lx : x.1 < p.books.length := by
    by_contra l
    simp only [mem, List.getElem?_map, List.getElem?_eq_none (not_lt.1 l), Option.map_none, Option.bind_none, reduceCtorEq] at p3
  have hb : (p.books ++ [B])[x.1]? = p.books[x.1]? := List.getElem?_append_left lx
  have q3 := p3
  simp only [mem, List.getElem?_map, List.getElem?_eq_getElem lx, Option.map_some, Option.bind_some] at q3
  have := parts_lt U (List.getElem_mem lx) _ (List.mem_of_getElem? q3)
  refine { S with
    own := ⟨p1, ?_, ?_, ?_⟩
    names := ⟨by rw [S.names.1, onName_congr e lx], by rw [S.names.2.1, onName_congr e this.1], by rw [S.names.2.2, onName_congr e this.2]⟩
    gate := S.gate.imp id fun g => ⟨g.1, by rw [g.2, onName_congr e (k _ (List.mem_append_right _ g.1))]⟩ }
  · rw [p2]; simp only [Engine.Mem.tag, mem, hb]
  · rw [← p3]; simp only [mem, List.getElem?_map, hb]
  · simpa only [mem, hb] using p4
theorem sights_more {u u' : G.Sight} (S : Sights φ (mem p.books p.notes) u u')
    (k : ∀ r l, u.task = .run r l → ∀ x ∈ r.attempts ++ r.gates, x.1 < p.books.length)
    (k' : ∀ l, u.task = .audit l → ∀ y ∈ l, ∀ x ∈ y.req.attempts ++ y.req.gates, x.1 < p.books.length) :
    Sights φ' (mem (p.books ++ [B]) p.notes) u u' := { S with
  task := S.task.trans (by
    cases ht : u.task with
    | run r l => simp only [onTask, onRun_congr e (k r l ht)]
    | audit l => exact congrArg Engine.Task.audit (List.map_congr_left fun y hy => (onRefusal_congr e (k' l ht y hy)).symm))
  run := fun r l ht a x hx => seens_more U e B (S.run r l ht a x hx) (k r l ht)
  audit := fun l ht a y hy => seens_more U e B (S.audit l ht a y hy) (k' l ht y (List.mem_of_getElem? hy)) }
end More

variable {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {a : Rho × Mat} {s : Pair} {u : Left J h a} {v : Right J h a} (R : Rel H s u v) {i : G.H} {x : (J a.2).E.Name}
include R

/-- The numbers of the party's batches with one more. -/
def numbers (u : Left J h a) (v : Right J h a) (i : G.H) (x : (J a.2).E.Name) : ℕ → ℕ :=
  update (v.1.number i) (u.1.st.party i).books.length (v.1.names.idxOf x)
omit R in
theorem numbers_lt {b : ℕ} (k : b < (u.1.st.party i).books.length) : numbers u v i x b = v.1.number i b := update_of_ne k.ne ..
omit R in
theorem numbers_self : numbers u v i x (u.1.st.party i).books.length = v.1.names.idxOf x := update_self ..
theorem request_numbers : (J a.2).request x (v.1.names.idxOf x) (fun rid => v.1.number i <$> byName (v.1.books i) rid) =
    ((J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books)).map (onBatch (numbers u v i x)) := by
  rw [← request_map, numbers_self, byName_eq R]
  congr 1
  funext rid
  cases k : byName (u.1.st.party i).books rid with
  | none => rfl
  | some n => exact congrArg some (numbers_lt (byName_lt k)).symm
theorem number_joined (hx : x ∈ v.1.names) (rid r w) : (joinedClerk v.1 i x rid r w).number i = numbers u v i x := by
  have hl := (R.party i).books.length_eq
  funext n
  simp only [Clerk.number, joinedClerk, namesWith, if_pos hx, update_self]
  rcases lt_trichotomy n (u.1.st.party i).books.length with l | rfl | l
  · rw [numbers_lt l, List.getElem?_append_left (hl ▸ l)]; rfl
  · rw [numbers_self, hl, List.getElem?_concat_length]; rfl
  · rw [numbers, update_of_ne l.ne', List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega),
      Clerk.number, List.getElem?_eq_none (by omega)]

theorem beside_self {y : (J a.2).E.Request} (ht : Taken u.2.2.1 ((J a.2).holder i) x y) {rid : (J a.2).E.Dg}
    (f : Free u.2.2.1.desk.state.1 ((J a.2).holder i) x y rid) (hx : x ∈ v.1.names) (hi : i ∉ G.corrupt) {r : BatchReq Γ.N}
    (hT : ∃ T ∈ v.2.1.2.1.batches[v.1.names.idxOf x]?, T.req = onBatch (numbers u v i x) r) (w) {p' : Local Γ}
    (M : Minds (numbers u v i x) ((u.1.st.party i).books.length + 1) (joins (u.1.st.party i).mind (u.1.st.party i).books.length r) p')
    (U : Usable ((joinedState u.1.st i x rid r).party i)) :
    Beside (deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid)
      (joinedClerk v.1 i x rid r w) (v.2.1.1, { v.2.1.2.1 with party := update v.2.1.2.1.party i p' }, v.2.1.2.2) i
      ((joinedState u.1.st i x rid r).party i) := by
  have P := R.party i
  have nb := number_joined (i := i) R hx rid r w
  have hl := P.books.length_eq
  have lt (b) (k : b < (u.1.st.party i).books.length) : numbers u v i x b = v.1.number i b := numbers_lt k
  have idle := R.tidy.idle ((J a.2).holder i) _ (Or.inr ⟨rfl, by rw [ht.2.2.1]; simp⟩)
  have run {n : ℕ} {B : (J a.2).Book} (hB : (u.1.st.party i).books[n]? = some B) :
      B.run ≠ u.2.2.1.desk.state.1.count ((J a.2).holder i) := fun e => by
    have := (P.record n B hB).2.2.2.1
    rw [RunsOn, e, idle] at this
    exact this
  have cases' {n : ℕ} {B B₀ : (J a.2).Book} (hB : ((u.1.st.party i).books ++ [B₀])[n]? = some B) :
      (u.1.st.party i).books[n]? = some B ∨ (n = (u.1.st.party i).books.length ∧ B = B₀) := by
    rcases lt_or_ge n (u.1.st.party i).books.length with l | l
    · exact Or.inl ((List.getElem?_append_left l).symm.trans hB)
    · rw [List.getElem?_append_right l, List.getElem?_singleton] at hB
      split_ifs at hB with z
      exact Or.inr ⟨by omega, (Option.some.inj hB).symm⟩
  simp only [joinedState, State.put, update_self] at U ⊢
  refine { P with
    salts := ⟨P.salts.1, after_count f ▸ P.salts.2⟩, waits := fun n => ?_, books := ?_, record := fun n B hB => ?_
    joined := fun z Z hZ hp => ?_, minds := ?_, tasks := fun au => ?_, ended := ?_, usable := U }
  · simp only [joinedClerk, update_self, joins, ← hl]
    by_cases e : n = (u.1.st.party i).books.length
    · simp only [e, update_self]
    · simp only [update_of_ne e]; exact P.waits n
  · simp only [joinedClerk, update_self]
    exact List.rel_append P.books (.cons ⟨rfl, P.salts.1, rfl, rfl, rfl, rfl⟩ .nil)
  · rw [nb]
    rcases cases' hB with hB₀ | ⟨rfl, rfl⟩
    · obtain ⟨-, ⟨Z, hZ, hz, hp⟩, ⟨T, q1, q2⟩, p4, p5, p6, p7⟩ := P.record n B hB₀
      have l := (List.getElem?_eq_some_iff.1 hB₀).1
      have ne : ¬ ((J a.2).holder i = (J a.2).holder i ∧ B.run = u.2.2.1.desk.state.1.count ((J a.2).holder i)) :=
        fun e => run hB₀ e.2
      refine ⟨hi, ⟨_, after_old f hZ, hz, ?_⟩, ⟨T, by rw [lt n l]; exact q1, q2.trans ?_⟩, after_runs f ne p4,
        fun o ho => after_passed f (p5 o ho), ?_, fun n' B' hB' e => ?_⟩
      · dsimp only
        split_ifs
        · simp
        · exact hp
      · exact (onBatch_congr lt (parts_lt P.usable (List.mem_of_getElem? hB₀))).symm
      · rw [after_stand f ne]
        simp only [joins, update_of_ne l.ne]
        exact p6
      · rcases cases' hB' with hB₁ | ⟨-, rfl⟩
        · exact p7 n' B' hB₁ e
        · exact absurd (e.symm.trans P.salts.2.symm) (run hB₀)
    · have j := after_joined f
      rw [P.salts.2] at j
      refine ⟨hi, after_here f, numbers_self (u := u) (v := v) (i := i) (x := x) ▸ hT, (by rw [RunsOn, j]), fun o ho => (by cases ho),
        fun _ o => (by rw [j]; simp), fun n' B' hB' e => ?_⟩
      rcases cases' hB' with hB₁ | ⟨e', -⟩
      · exact absurd (e.trans P.salts.2.symm) (run hB₁)
      · exact e'
  · by_cases e : z = rid
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), e.symm⟩
    · rcases after_new f hZ with ⟨B₀, hB₀, rfl⟩ | ⟨e', -⟩
      · obtain ⟨B, hB, q⟩ := P.joined z B₀ hB₀ (by simpa only [if_neg e] using hp)
        exact ⟨B, List.mem_append_left _ hB, q⟩
      · exact absurd e' e
  · rw [nb]; simpa only [update_self, List.length_append, List.length_singleton] using M
  · rw [nb]
    refine forall₂_imp_mem (P.tasks au) fun o ho o' k => ?_
    rcases o with _ | z <;> rcases o' with _ | z' <;> try exact k
    obtain ⟨n, hn⟩ := List.getElem?_of_mem ho
    refine sights_more P.usable lt _ k (fun q l e => ?_) fun l e q hq => ?_
    · obtain ⟨⟨q', hq', rfl⟩, -⟩ := (P.usable.tasks.2 au n z hn).2 q l e
      exact P.minds.inside.2.2.1 q' (List.mem_of_getElem? hq')
    · obtain ⟨m, hm⟩ := List.getElem?_of_mem hq
      obtain ⟨⟨q', hq', e'⟩, -⟩ := P.usable.audited au n z hn l e m q hm
      exact e' ▸ P.minds.inside.2.2.1 q' hq'
  · rw [nb]
    refine forall₂_imp_mem P.ended fun z hz z' k => ?_
    obtain ⟨⟨q, hq, e⟩, -⟩ := P.usable.ended z hz
    have below := e ▸ P.minds.inside.2.2.1 q hq
    exact ⟨k.1.trans (onRefusal_congr lt below).symm, k.2.1, seens_more P.usable lt _ k.2.2 below⟩
end ExactSeeds.Robust.Join.Proof.Start
