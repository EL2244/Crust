import Seed.Proof.EpochLateRealExec
/-! # The session's state, apart from the tails that were shown or tested -/
noncomputable section
namespace Seed.Session.Frame
open Classical Finset
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ}
  {u : Frame p Pr A K G Col k} [Fintype Pr] {B : u.Book} {a T₀ T₁ : Finset (u.τ.Run × V)} {q : u.τ.Run × V}
/-! ## The rule -/
theorem safe_move (c : u.Call) {r v t} (h : Safe (B.move c) r v t) : Safe B r v t := by
  have m : ∀ {X X' : Finset Pr}, X ⊆ X' → u.exposedIn X r ⊆ u.exposedIn X' r := fun h j hj => by
    simp only [exposedIn, mem_filter] at hj ⊢
    obtain ⟨h1, x, hx, h2⟩ := hj
    exact ⟨h1, x, hx, fun ⟨π, h3, h4⟩ => h2 ⟨π, fun c => h3 (h c), h4⟩⟩
  cases c with
  | corrupt a =>
    refine ⟨(card_le_card ?_).trans h.1, (card_le_card fun j hj => ?_).trans_lt h.2⟩
    · cases t <;> exact m subset_union_left
    · rw [mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.imp mem_insert_of_mem (Or.imp_left fun e => m subset_union_left e)⟩
  | vote =>
    refine ⟨h.1, (card_le_card fun j hj => ?_).trans_lt h.2⟩
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.imp_right (Or.imp_right mem_insert_of_mem)⟩
  | tail | testTail => simp only [Book.move] at h; split_ifs at h <;> exact h
  | _ => exact h
/-- The row can no longer be named. -/
def Off (q : u.τ.Run × V) (B : u.Book) : Prop := q ∉ B.tailTests ∧ (q ∈ B.tails ∨ ¬ Safe B q.1 q.2 true)
theorem Off.step {q} (h : Off q B) (c : u.Call) : Off q (B.step Safe c) := by
  unfold Book.step
  split_ifs with d
  swap
  · exact h
  have t : B.tails ⊆ (B.move c).tails := by
    cases c <;> simp only [Book.move] <;> (try split_ifs) <;> simp
  refine ⟨fun e => ?_, h.2.imp (t ·) fun e f => e (safe_move c f)⟩
  refine h.2.elim (fun f => ?_) fun f => f (safe_move c (d.2 q e))
  cases c <;> simp only [Book.move] at e <;> try exact h.1 e
  all_goals split_ifs at e with g <;> try exact h.1 e
  exact (mem_insert.1 e).elim (fun e => g (e ▸ f)) h.1
def Book.ret (B : u.Book) (a T : Finset (u.τ.Run × V)) : u.Book := { B with tails := a, tailTests := T }
/-- B is the book with the late name and the tests T₀, and B.ret a T₁ the one with the early name. -/
structure Near (B : u.Book) (a T₀ T₁ : Finset (u.τ.Run × V)) : Prop where
  seeds : B.seedTests = ∅
  tests : B.tailTests = T₀
  sub : T₀ = ∅ ∨ T₀ = T₁
  live : ∀ q ∈ T₁, q ∉ a ∧ q ∉ B.tails ∧ Safe B q.1 q.2 true
  same : T₁ = ∅ → a = B.tails
  read : ∀ π, p.party (u.attempt π) (u.point π) ∈ B.corrupt → (π ∉ B.wiped → π ∈ B.exposed) ∧
    (π ∉ B.cleared → π ∈ B.exposedTail)
theorem Near.le (h : Near B a T₀ T₁) : T₀ ⊆ T₁ := by rcases h.sub with e | e <;> simp [e]
theorem step_take {c : u.Call} (h1 : (B.move c).seedTests = ∅)
    (h2 : ∀ q ∈ (B.move c).tailTests, Safe (B.move c) q.1 q.2 true) : B.step Safe c = B.move c :=
  if_pos ⟨by simp [h1], h2⟩
def Acts : u.Call → Prop | .corrupt _ | .vote .. | .erase .. => True | _ => False
theorem Near.act (h : Near B a T₀ T₁) {c : u.Call} (hc : Acts c) :
    ((B.ret a T₁).step Safe c = (B.step Safe c).ret a T₁ ∧ Near (B.step Safe c) a T₀ T₁ ∧
      (T₀ = ∅ → B.step Safe c = B.move c)) ∨
    (T₀ = ∅ ∧ (B.ret a T₁).step Safe c = B.ret a T₁ ∧ B.move c ≠ B ∧ (∀ π b, c ≠ .erase π b) ∧
      ∃ q ∈ T₁, Off q (B.step Safe c)) := by
  have e : (B.ret a T₁).move c = (B.move c).ret a T₁ ∧ (B.move c).seedTests = ∅ ∧ (B.move c).tailTests = T₀ ∧
      (B.move c).tails = B.tails := by cases c <;> first | exact hc.elim | exact ⟨rfl, h.seeds, h.tests, rfl⟩
  have rd : ∀ π, p.party (u.attempt π) (u.point π) ∈ (B.move c).corrupt → (π ∉ (B.move c).wiped →
      π ∈ (B.move c).exposed) ∧ (π ∉ (B.move c).cleared → π ∈ (B.move c).exposedTail) := fun π hπ => by
    cases c <;> first | exact hc.elim | exact h.read π hπ | skip
    · simp only [Book.move, mem_insert, mem_union, mem_filter, mem_compl] at hπ ⊢
      rcases hπ with e | e
      · exact ⟨fun c => .inr ⟨c, e⟩, fun c => .inr ⟨c, e⟩⟩
      · exact ⟨fun c => .inl ((h.read π e).1 c), fun c => .inl ((h.read π e).2 c)⟩
    · refine ⟨fun c => (h.read π hπ).1 fun d => c (mem_insert_of_mem d), fun c => (h.read π hπ).2 fun d => c ?_⟩
      simp only [Book.move]
      split_ifs <;> simp [d]
  have free : T₀ = ∅ → B.step Safe c = B.move c := fun z => step_take e.2.1 (by simp [e.2.2.1, z])
  by_cases ok : ∀ q ∈ T₁, Safe (B.move c) q.1 q.2 true
  · have l : B.step Safe c = B.move c := step_take e.2.1 fun q hq => ok q (h.le (e.2.2.1 ▸ hq))
    refine .inl ⟨?_, ?_, free⟩
    · rw [l, ← e.1]
      exact step_take (e.1 ▸ e.2.1) (e.1 ▸ ok)
    · rw [l]
      exact ⟨e.2.1, e.2.2.1, h.sub, fun q hq => ⟨(h.live q hq).1, e.2.2.2 ▸ (h.live q hq).2.1, ok q hq⟩,
        fun z => e.2.2.2 ▸ h.same z, rd⟩
  have no : (B.ret a T₁).step Safe c = B.ret a T₁ := if_neg fun d => ok (by have := d.2; rwa [e.1] at this)
  rcases h.sub with z | z
  · push_neg at ok
    obtain ⟨q, hq, ok⟩ := ok
    refine .inr ⟨z, no, fun d => ok (by rw [d]; exact (h.live q hq).2.2), fun π b d => ok ?_, q, hq, ?_⟩
    · subst d
      exact (h.live q hq).2.2
    · rw [free z]
      exact ⟨by simp [e.2.2.1, z], .inr ok⟩
  · have l : B.step Safe c = B := if_neg fun d => ok (by have := d.2; rwa [e.2.2.1, z] at this)
    refine .inl ⟨by rw [no, l], l.symm ▸ h, fun y => absurd (fun q hq => ?_) ok⟩
    simp [← z, y] at hq
theorem new_vote {r v j x c} (e : B.move (.vote r v j x c) ≠ B) : (r, v, j) ∉ B.votes :=
  fun d => e (by simp only [Book.move, insert_eq_of_mem d])
theorem Near.new_corrupt (h : Near B a T₀ T₁) {x} (e : B.move (.corrupt x) ≠ B) : x ∉ B.corrupt := fun d => e (by
  simp only [Book.move, insert_eq_of_mem d]
  rw [union_eq_left.2 fun π hπ => ?_, union_eq_left.2 fun π hπ => ?_]
  all_goals simp only [mem_filter, mem_compl] at hπ
  exacts [(h.read π (hπ.2 ▸ d)).2 hπ.1, (h.read π (hπ.2 ▸ d)).1 hπ.1])
/-- The early book alone takes a tail as shown. -/
theorem Near.mark (h : Near B a T₀ T₁) (hq : q ∉ T₁) :
    (B.ret a T₁).step Safe (.tail q.1 q.2) = B.ret (insert q a) T₁ := by
  have e : (B.ret a T₁).move (.tail q.1 q.2) = B.ret (insert q a) T₁ := if_pos hq
  rw [← e]
  exact step_take (e ▸ h.seeds) (e ▸ fun y hy => (h.live y hy).2.2)
theorem Near.marked (h : Near B a T₀ T₁) (hq : q ∉ T₁) (n : T₁ ≠ ∅) : Near B (insert q a) T₀ T₁ :=
  ⟨h.seeds, h.tests, h.sub, fun y hy => ⟨fun c => (mem_insert.1 c).elim (fun e => hq (e ▸ hy)) (h.live y hy).1,
    (h.live y hy).2⟩, fun z => absurd z n, h.read⟩
theorem Near.tail (h : Near B a T₀ T₁) (hq : q ∉ T₀) :
    B.step Safe (.tail q.1 q.2) = B.ret (insert q B.tails) T₀ ∧
      (q ∉ T₁ → Near (B.ret (insert q B.tails) T₀) (insert q a) T₀ T₁) := by
  have e : B.move (.tail q.1 q.2) = B.ret (insert q B.tails) T₀ :=
    (if_pos (h.tests ▸ hq)).trans (by rw [← h.tests]; rfl)
  refine ⟨e ▸ step_take (e ▸ h.seeds) (e ▸ fun y hy => (h.live y (h.le hy)).2.2), fun n => ⟨h.seeds, rfl, h.sub,
    fun y hy => ⟨fun c => ?_, fun c => ?_, (h.live y hy).2.2⟩, fun z => congrArg _ (h.same z), h.read⟩⟩
  exacts [(mem_insert.1 c).elim (fun e => n (e ▸ hy)) (h.live y hy).1,
    (mem_insert.1 c).elim (fun e => n (e ▸ hy)) (h.live y hy).2.1]
theorem tail_idle (hq : q ∈ B.tailTests) : B.step Safe (.tail q.1 q.2) = B := by
  have e : B.move (.tail q.1 q.2) = B := if_neg (not_not.2 hq)
  rw [Book.step, e, ite_self]
theorem test_take (h1 : B.seedTests = ∅) (h2 : B.tailTests = ∅) (h3 : q ∉ B.tails) (h4 : Safe B q.1 q.2 true) :
    B.step Safe (.testTail q.1 q.2) = B.ret B.tails {q} := by
  have e : B.move (.testTail q.1 q.2) = B.ret B.tails {q} := (if_pos h3).trans (by rw [h2]; rfl)
  exact e ▸ step_take (e ▸ h1) (e ▸ fun y hy => mem_singleton.1 hy ▸ h4)
theorem Off.test (h : Off q B) : B.step Safe (.testTail q.1 q.2) = B := by
  unfold Book.step
  split_ifs with d
  · by_cases c : q ∈ B.tails
    · exact if_neg (not_not.2 c)
    · have e : q ∈ (B.move (.testTail q.1 q.2)).tailTests := by simp [Book.move, c]
      exact absurd (safe_move _ (d.2 q e)) (h.2.resolve_left c)
  · rfl
end Seed.Session.Frame

namespace Seed.Session.Real
open Classical Finset
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Dg Y : Type} {A : Kinds} {k : ℕ}
  {u : Frame p Pr A K G Col k} [Fintype Pr] {σ : State u Dg}
/-- A process that got T echoes has a record for its run. -/
def Recorded (σ : State u Dg) : Prop := ∀ π, (σ.mem π).passed → σ.record (u.attempt π, (σ.mem π).joins) ≠ none
theorem kept_record (h : Recorded σ) {z : Draws u Dg Y} {r j} (e : (kept z σ r j).isSome) : σ.record r ≠ none := by
  simp only [kept, Option.isSome_iff_exists, Option.bind_eq_some_iff] at e
  obtain ⟨t, π, -, e⟩ := e
  split_ifs at e with c
  rw [carry] at e
  split_ifs at e with d
  exact c.1 ▸ h π d.1
end Seed.Session.Real

namespace Seed.EpochReal.Naming
open World
open Classical Finset Common Seed.Keys Seed.Go Seed.Session Seed.Session.Real
open Session.Frame (Safe Off Near)
variable {w : World} (y : w.Seeds × w.KeysDraws)

abbrev fr := withSecrets w.seed (expand y.1.2).1.1 (onSeeds w.kem)
abbrev Seen := Real.State (fr y) w.Dg
def st (xs : List w.SeedCall) : Seen y :=
  sState (signing (phaseKeys y.1.1)) w.kem (expand y.1.2) (xs.filterMap XCall.signed?)
def told (xs : List w.SeedCall) := said (xs.filterMap XCall.signed?)
def nxt (σ : Seen y) : w.SeedCall → Seen y
  | .signed z => sStep (signing (phaseKeys y.1.1)) (keysOf (signing (phaseKeys y.1.1)) (expand y.1.2).2) (fr y)
      (expand y.1.2).1.2 σ z
  | _ => σ
def ans (σ : Seen y) (l : List (w.P × (w.S × Zp × w.Root ⊕ w.O))) : (x : w.SeedCall) → x.Reply w.Y w.Ss
  | .signed x => let sg := signing (phaseKeys y.1.1); let d := expand y.1.2; let vk := keysOf sg d.2
      sReply sg vk (fr y) true d.1.2 σ d.2 l ((asked sg vk (fr y) d.1.2 σ x).map fun r => signWith sg d.2 r.1 r.2) x
  | .processSeed π => if π ∈ σ.book.exposed then some (y.1.2.2.1 π) else none
  | .longTerm a => if a ∈ σ.book.corrupt then some (y.1.2.2.2.1 a) else none
  | x => xAnswer (signing (phaseKeys y.1.1)) true w.kem y.1.2 [] x
variable {y}
theorem st_cons (x xs) : st y (x :: xs) = nxt y (st y xs) x := by cases x <;> rfl
theorem told_cons (x : w.SeedCall) (xs) : told (x :: xs) = told [x] ++ told xs := by
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> rfl
theorem ans_eq (x xs) : xAnswer (signing (phaseKeys y.1.1)) true w.kem y.1.2 xs x = ans y (st y xs) (told xs) x := by
  cases x <;> rfl
def retail (σ : Seen y) (a b : Finset (w.Run × w.V)) : Seen y :=
  { σ with book := σ.book.ret a b }
/-- The calls that the rule reads. -/
def Booked : w.SeedCall → Prop
  | .signed (.kem (.game (.testSeed ..))) | .signed (.kem (.game (.testTail ..))) | .signed (.kem (.game (.tail ..)))
  | .signed (.kem (.game (.corrupt _))) | .signed (.kem (.game (.vote ..))) | .signed (.kem (.game (.erase ..))) => True
  | _ => False
variable {σ : Seen y} {a b : Finset (w.Run × w.V)}
theorem nxt_bare {x} (c : KCall.Bare (.game x)) : nxt y σ (.signed (.kem (.game x))) = σ := if_pos c
theorem nxt_game {x} (c : ¬ KCall.Bare (.game x)) : nxt y σ (.signed (.kem (.game x))) =
    step ((expand y.1.2).1.2.to (fr y)) σ Safe (x.to (fr y)) := if_neg c
theorem ans_retail {x : w.SeedCall} (h : ¬ Booked x) (l) : ans y (retail σ a b) l x = ans y σ l x := by
  rcases x with ((x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> try rfl
  cases x <;> first | exact absurd trivial h | rfl
theorem nxt_free {x : w.SeedCall} (h : ¬ Booked x) :
    nxt y (retail σ a b) x = retail (nxt y σ x) a b ∧ (nxt y σ x).book = σ.book := by
  rcases x with ((x | _ | _ | _ | _) | ⟨π, x, s, c⟩ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;>
    try exact ⟨rfl, rfl⟩
  · by_cases c : KCall.Bare (.game x)
    · rw [nxt_bare c, nxt_bare c]
      exact ⟨rfl, rfl⟩
    rw [nxt_game c, nxt_game c]
    rcases x with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | exact absurd trivial h | exact absurd trivial c | exact ⟨rfl, rfl⟩ | cases x <;> exact ⟨rfl, rfl⟩
  · have e : sOut (signing (phaseKeys y.1.1)) (keysOf (signing (phaseKeys y.1.1)) (expand y.1.2).2) (fr y)
        (expand y.1.2).1.2 (retail σ a b) π x s = sOut _ _ (fr y) (expand y.1.2).1.2 σ π x s := rfl
    simp only [nxt, sStep, e]
    split <;> exact ⟨rfl, rfl⟩
  · simp only [nxt, sStep]
    split_ifs <;> exact ⟨rfl, rfl⟩
theorem nxt_record (x : w.SeedCall) :
    (∀ r, σ.record r ≠ none → (nxt y σ x).record r ≠ none) ∧ (Recorded σ → Recorded (nxt y σ x)) := by
  rcases x with ((x | _ | _ | _ | _) | ⟨π, x, s, c⟩ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;>
    try exact ⟨fun _ => id, id⟩
  · have : (nxt y σ (onGame x)).record = σ.record ∧ (nxt y σ (onGame x)).mem = σ.mem := by
      by_cases c : KCall.Bare (.game x)
      · rw [nxt_bare c]
        exact ⟨rfl, rfl⟩
      rw [nxt_game c]
      rcases x with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | exact absurd trivial c | exact ⟨rfl, rfl⟩ | cases x <;> exact ⟨rfl, rfl⟩
    exact ⟨fun _ h => this.1 ▸ h, fun h π => by rw [this.1, this.2]; exact h π⟩
  · simp only [nxt, sStep]
    split
    · rename_i m o _
      have keep : ∀ r, σ.record r ≠ none → (if m.passed ∧ r = ((fr y).attempt π, m.joins) ∧ σ.record r = none then
          some (m.counted, m.files) else σ.record r) ≠ none := fun r h => by rwa [if_neg fun c => h c.2.2]
      refine ⟨keep, fun h ρ hp => ?_⟩
      by_cases e : ρ = π
      · subst e
        simp only [Function.update_self] at hp ⊢
        split_ifs with c
        · nofun
        · exact fun d => c ⟨hp, trivial, d⟩
      · simp only [Function.update_of_ne e] at hp ⊢
        rw [if_neg fun c => h ρ hp c.2.2]
        exact h ρ hp
    · exact ⟨fun _ => id, id⟩
  · simp only [nxt, sStep]
    split_ifs <;> exact ⟨fun _ => id, id⟩
theorem nxt_book (x : w.SeedCall) : (nxt y σ x).book = σ.book ∨ ∃ c, (nxt y σ x).book = σ.book.step Safe c := by
  by_cases h : Booked x
  · rcases x with ((x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> try exact h.elim
    cases x <;> first | exact h.elim | (rw [nxt_game (by exact id)]; exact .inr ⟨_, rfl⟩)
  · exact .inl (nxt_free (a := ∅) (b := ∅) h).2
theorem off_nxt {q} (h : Off q σ.book) (x) : Off q (nxt y σ x).book := by
  rcases nxt_book (σ := σ) x with e | ⟨c, e⟩ <;> rw [e]
  exacts [h, h.step c]
end Seed.EpochReal.Naming
