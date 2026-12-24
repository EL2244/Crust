import ExactSeeds.SlotBatch.Proof.Joined.StartJoined
/-! # The party that joins -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Start
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Protocol (Local partsOf)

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
theorem sights_more {J : Setup Γ G} {p : J.Party} (U : Usable p) {φ φ' : ℕ → ℕ} (e : ∀ b < p.books.length, φ' b = φ b)
    {t : Vec 6 Fq} {u u' : G.Sight} (S : Sights φ t p.mem u u') (k : ∀ x ∈ u.req.attempts ++ u.req.gates, x.1 < p.books.length)
    (B : J.Book) (mind : Local Γ.N) : Sights φ' t (Party.mem { p with mind := mind, books := p.books ++ [B] }) u u' where
  req := S.req.trans (onRun_congr e k).symm
  plan := S.plan
  same := S.same
  seen := S.seen
  names n x hx := by
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := S.names n x hx
    have lx := k x (List.mem_append_left _ (List.mem_of_getElem? hx))
    have hb : (p.books ++ [B])[x.1]? = p.books[x.1]? := List.getElem?_append_left lx
    have q3 := p3
    simp only [Party.mem, List.getElem?_map, List.getElem?_eq_getElem lx, Option.map_some, Option.bind_some] at q3
    have := parts_lt U (List.getElem_mem lx) _ (List.mem_of_getElem? q3)
    refine ⟨p1, ?_, ?_, by rw [p4, onName_congr e lx], by rw [p5, onName_congr e this.1], by rw [p6, onName_congr e this.2]⟩
    · rw [p2]; simp only [Engine.Mem.tag, Party.mem, hb]
    · rw [← p3]; simp only [Party.mem, List.getElem?_map, hb]
  gate n g := ⟨(S.gate n g).1, by rw [(S.gate n g).2, onName_congr e (k _ (List.mem_append_right _ (S.gate n g).1))]⟩

variable {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {C : Finset G.H}
  {a : Rho × Mat} {s : Pair} {u : Left J h a} {v : Right J h a} (R : Rel H C s u v) {i : G.H} {x : (J a.2).E.Name}
include R

/-- The numbers of the party's batches with one more. -/
def numbers (u : Left J h a) (v : Right J h a) (i : G.H) (x : (J a.2).E.Name) : ℕ → ℕ :=
  update (v.1.number i) (u.1.party i).books.length (v.1.names.idxOf x)
omit R in
theorem numbers_lt {b : ℕ} (k : b < (u.1.party i).books.length) : numbers u v i x b = v.1.number i b := update_of_ne k.ne ..
omit R in
theorem numbers_self : numbers u v i x (u.1.party i).books.length = v.1.names.idxOf x := update_self ..
theorem request_numbers : (J a.2).request x (v.1.names.idxOf x) (fun rid => v.1.number i <$> byName (v.1.books i) rid) =
    ((J a.2).request x (u.1.party i).books.length (byName (u.1.party i).books)).map (onBatch (numbers u v i x)) := by
  rw [← request_map, numbers_self, byName_eq R]
  congr 1
  funext rid
  cases k : byName (u.1.party i).books rid with
  | none => rfl
  | some n => exact congrArg some (numbers_lt (byName_lt k)).symm
theorem number_joined (hx : x ∈ v.1.names) (rid r w) : (joinedClerk v.1 i x rid r w).number i = numbers u v i x := by
  have hl := (R.party i).books.length_eq
  funext n
  simp only [Clerk.number, joinedClerk, namesWith, if_pos hx, update_self]
  rcases lt_trichotomy n (u.1.party i).books.length with l | rfl | l
  · rw [numbers_lt l, List.getElem?_append_left (hl ▸ l)]; rfl
  · rw [numbers_self, hl, List.getElem?_concat_length]; rfl
  · rw [numbers, update_of_ne l.ne', List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega),
      Clerk.number, List.getElem?_eq_none (by omega)]

theorem beside_self {y : (J a.2).E.Request} (ht : Taken u.2.2.1 ((J a.2).holder i) x y) {rid : (J a.2).E.Dg}
    (f : Free u.2.2.1.desk.state.1 ((J a.2).holder i) x y rid) (hx : x ∈ v.1.names) (hi : i ∉ C) {r : BatchReq Γ.N}
    (hT : ∃ T ∈ v.2.1.2.batches[v.1.names.idxOf x]?, T.req = onBatch (numbers u v i x) r) (w) {p' : Local Γ.N}
    (M : Minds (numbers u v i x) ((u.1.party i).books.length + 1) (joins (u.1.party i).mind (u.1.party i).books.length r) p')
    (U : Usable ((joinedState u.1 i x rid r).party i)) :
    Beside C (image a.2 s) (deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid)
      (joinedClerk v.1 i x rid (onBatch (numbers u v i x) r) w) (v.2.1.1, { v.2.1.2 with party := update v.2.1.2.party i p' }) i
      ((joinedState u.1 i x rid r).party i) := by
  have P := R.party i
  have nb := number_joined (i := i) R hx rid (onBatch (numbers u v i x) r) w
  have hl := P.books.length_eq
  have lt (b) (k : b < (u.1.party i).books.length) : numbers u v i x b = v.1.number i b := numbers_lt k
  have idle := R.tidy.idle ((J a.2).holder i) _ (Or.inr ⟨rfl, by rw [ht.2.2.1]; simp⟩)
  have run {n : ℕ} {B : (J a.2).Book} (hB : (u.1.party i).books[n]? = some B) :
      B.run ≠ u.2.2.1.desk.state.1.count ((J a.2).holder i) := fun e => by
    have := (P.record n B hB).2.2.2.1
    rw [RunsOn, e, idle] at this
    exact this
  have cases' {n : ℕ} {B B₀ : (J a.2).Book} (hB : ((u.1.party i).books ++ [B₀])[n]? = some B) :
      (u.1.party i).books[n]? = some B ∨ (n = (u.1.party i).books.length ∧ B = B₀) := by
    rcases lt_or_ge n (u.1.party i).books.length with l | l
    · exact Or.inl ((List.getElem?_append_left l).symm.trans hB)
    · rw [List.getElem?_append_right l, List.getElem?_singleton] at hB
      split_ifs at hB with z
      exact Or.inr ⟨by omega, (Option.some.inj hB).symm⟩
  simp only [joinedState, State.put, update_self] at U ⊢
  refine ⟨⟨P.salts.1, after_count f ▸ P.salts.2⟩, fun n => ?_, ?_, fun n B hB => ?_, fun z Z hZ hp => ?_, ?_, ?_, U⟩
  · simp only [joinedClerk, update_self, joins, ← hl]
    by_cases e : n = (u.1.party i).books.length
    · simp only [e, update_self]
    · simp only [update_of_ne e]; exact P.waits n
  · rw [nb]
    simp only [joinedClerk, update_self]
    refine List.rel_append (forall₂_imp_mem P.books fun B hB B' k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.trans ?_⟩)
      (.cons ⟨rfl, P.salts.1, rfl, rfl, rfl⟩ .nil)
    exact (onBatch_congr lt (parts_lt P.usable hB)).symm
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
    refine forall₂_imp_mem P.sights fun o ho o' k => ?_
    rcases o with _ | ⟨b, z⟩ <;> rcases o' with _ | z' <;> try exact k
    obtain ⟨n, hn⟩ := List.getElem?_of_mem ho
    obtain ⟨q, hq, e⟩ := P.usable.sights.2 n b z hn
    exact ⟨k.1, sights_more P.usable lt k.2 (e ▸ P.minds.inside.2.2 q (List.mem_of_getElem? hq)) _ _⟩
end ExactSeeds.SlotBatch.Joined.Proof.Start
