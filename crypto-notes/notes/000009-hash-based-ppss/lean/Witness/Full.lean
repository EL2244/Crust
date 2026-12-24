import OneRound.LowerBoundFull
import OneRound.Secure
import OneRound.HashCommitProof
import Mathlib.Algebra.Field.ZMod

/-! What `lower_bound_full` gives at the edges of its hypotheses, each time more than the optimal bound, and a protocol
that satisfies the hypotheses. -/

open scoped Classical
open Finset Fintype

namespace OneRound.Witness

open Scheme.Game

section Edges

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server W K D : Type}
  [Fintype Server] [Fintype K] [Nonempty K] [Fintype D]

/-- Six servers, `f₀ = 3`, two passwords, `q = 1` and `π = 255 / 256`. The bound is above `1 / 2`. -/
theorem full_two (P : Scheme Y Server 6 W K) (all : ∀ x, P.Public x) (S : Sets Server 6) (word : D ↪ W)
    (hq : (P.oneRound S word).Queries 1) (hD : card D = 2) (hK : card K = 1024)
    (hπ : ∀ pw, 255 / 256 ≤ Pr ((P.oneRound S word).Recovers pw)) :
    ∃ M : Finset S.1, #M ≤ 3 ∧ ∃ (A : (P.oneRound S word).Adversary M) (qU : ℕ), qU ≤ 1 ∧
      (∀ real ω, (result (A.full all qU) real ω).2.requests.length + #M ≤ 6 ∧
        (result (A.full all qU) real ω).2.asked.length ≤ 2 ^ 28) ∧ 1 / 2 + 5 / 512 ≤ advantage (A.full all qU) := by
  obtain ⟨M, hM, A, qU, hU, counts, bound⟩ :=
    lower_bound_full P all S word (f₀ := 3) hq (by simp) (by simp) (by simp) (by simp [hD])
      fun pw => (hπ pw).trans_eq (Pr_inst _ _ _)
  refine ⟨M, by omega, A, qU, by omega, fun real ω => ⟨?_, ?_⟩, ?_⟩
  · exact (Nat.add_le_add_right (counts real ω).1 _).trans (by omega)
  · exact (counts real ω).2.trans (by norm_num)
  · exact le_trans (by norm_num [hD, hK]) bound

/-- Three servers, `f₀ = 2`, three passwords, `q = 32` and `π = 1`. The bound is above `(qU + 1) / 3`. -/
theorem full_three (P : Scheme Y Server 3 W K) (all : ∀ x, P.Public x) (S : Sets Server 3) (word : D ↪ W)
    (hq : (P.oneRound S word).Queries 32) (hD : card D = 3) (hK : card K = 2 ^ 128)
    (hπ : ∀ pw, 1 ≤ Pr ((P.oneRound S word).Recovers pw)) :
    ∃ M : Finset S.1, #M ≤ 2 ∧ ∃ (A : (P.oneRound S word).Adversary M) (qU : ℕ), qU ≤ 1 ∧
      (∀ real ω, (result (A.full all qU) real ω).2.requests.length + #M ≤ 3 ∧
        (result (A.full all qU) real ω).2.asked.length ≤ 2 ^ 43) ∧
      (qU + 1) / 3 + (1 / 96 - 2 / 2 ^ 128) ≤ advantage (A.full all qU) := by
  obtain ⟨M, hM, A, qU, hU, counts, bound⟩ :=
    lower_bound_full P all S word (f₀ := 2) hq (by simp) (by simp) (by simp) (by simp [hD])
      fun pw => (hπ pw).trans_eq (Pr_inst _ _ _)
  refine ⟨M, by omega, A, qU, by omega, fun real ω => ⟨?_, ?_⟩, ?_⟩
  · exact (Nat.add_le_add_right (counts real ω).1 _).trans (by omega)
  · exact (counts real ω).2.trans (by norm_num)
  · exact le_trans (by norm_num [hD, hK]; linarith) bound

end Edges

/-- A recovery in which the client has an output in its second step and none in its first. -/
private theorem recovers_second {X Server W K : Type} {Y : X → Type} {T : ℕ} {P : Scheme Y Server T W K} {O stored pw r key now replies st}
    (h : P.Recovers O stored pw r key now replies st) (first : ((P.next now pw r replies).run O).2.2 = none)
    (second : ∀ got, ((P.next ((P.next now pw r replies).run O).1 pw r got).run O).2.2 ≠ none) :
    ((P.next ((P.next now pw r replies).run O).1 pw r fun k => (((P.next now pw r replies).run O).2.1 k).bind fun req =>
      ((P.serve k (stored k) (st k).1 (st k).2 req).run O).1).run O).2.2 = some (some key) := by
  cases h with
  | done h => simp [first] at h
  | round step served h =>
    rw [step] at second ⊢
    generalize e : (fun k => _) = got at h
    cases h with
    | round next => exact (second _ (congrArg (·.2.2) next)).elim
    | done h =>
      rw [← h, ← e]
      congr 5
      funext k
      rw [served k]
      dsimp only
      split <;> simp [*]

section Open

open Sharing

variable {X : Type} {Y : X → Type} {Server F : Type} (π : Params Y Server F) (V Key : Type)
  [Fintype Server] [Field F] [Fintype F] [Fintype Key] [Nonempty Key]

/-- The one-round protocol with its PRF read as a further domain of the oracle, which the adversary may query. -/
@[reducible] noncomputable def opened : Scheme (Value π V Key) Server π.T F V :=
  { scheme π V Key with Public _ := True }

noncomputable instance [Fintype X] : Fintype (Call π Key) :=
  .ofEquiv (X ⊕ (F × F) ⊕ Name π × Key × Label π)
    ⟨fun | .inl x => .pub x | .inr (.inl p) => .h₂ p | .inr (.inr (n, k, ℓ)) => .prf n k ℓ,
     fun | .pub x => .inl x | .h₂ p => .inr (.inl p) | .prf n k ℓ => .inr (.inr (n, k, ℓ)),
     fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl, fun | .pub _ | .h₂ _ | .prf .. => rfl⟩

noncomputable instance [∀ x, Fintype (Y x)] [Fintype V] : ∀ x, Fintype (Value π V Key x)
  | .pub _ | .h₂ _ | .prf .. => inferInstance

instance [∀ x, Nonempty (Y x)] [Nonempty V] : ∀ x, Nonempty (Value π V Key x)
  | .pub _ | .h₂ _ | .prf .. => inferInstance

variable {π V Key} {D : Type} (S : Sets Server π.T) (word : D ↪ F)

omit [Fintype F] [Fintype Key] [Nonempty Key] in
private theorem asked_of_fresh (O : Oracle (Value π V Key)) (pw r replies) :
    ∃ ℓ, ℓ.1 = S ∧ ((next π (.fresh S) pw r replies).run O).1 = .asked ℓ pw :=
  ⟨_, rfl, by simp only [next, Alg.run_bind', Alg.run_pure]; rfl⟩

/-- The output step counts with its one query, without those of the first move. -/
theorem opened_finish (mem replies) : (((opened π V Key).oneRound S word).finish mem replies).Queries 1 := by
  simp only [Scheme.oneRound]
  split_ifs with h
  · obtain ⟨O, h⟩ := h
    obtain ⟨ℓ, -, e⟩ := asked_of_fresh S O mem.2.1 mem.2.2 fun _ => none
    refine .fmap ?_ _
    rw [← h, e]
    simp only [next]
    split_ifs
    exacts [.map (.query _) _, trivial]
  · trivial

theorem opened_queries (com : ∀ c x ρ, (π.Com.commit c x ρ).Queries 1) (test : ∀ c γ x ω, (π.Com.opens c γ x ω).Queries 1) :
    ((opened π V Key).oneRound S word).Queries
      (2 + card Server + π.T * (1 + (card Server).choose π.f₀ + card Server)) := by
  have pub {α} {B : Alg Y α} {m} (h : B.Queries m) : (pub π (V := V) (Key := Key) B).Queries m :=
    (h.sub (c := 1) (f := fun x => Alg.query (Y := Value π V Key) (.pub x)) fun _ => .query _).mono (mul_one m).le
  have one (st : Stored π V Key) (ℓ n) : (eval π st ℓ n).Queries 1 := by
    unfold eval
    split
    exacts [.query _, trivial]
  have fresh (pw r) : (next π (V := V) (Key := Key) (.fresh S) pw r fun _ => none).Queries (card Server) := by
    refine Alg.Queries.mono (.map (.each _ (n := fun _ => 1) fun k => ?_) _) (by simp)
    split_ifs
    exacts [.fmap (pub (com ..)) _, trivial]
  refine ⟨1, card Server, 1, fun _ => 1 + (card Server).choose π.f₀ + card Server, ?_,
    fun pw r => .fmap (.map (.query _) _) _, fun pw _ r => .fmap (fresh ..) _, opened_finish S word, fun k st m _ => ?_⟩
  · simp [S.2]
  · cases m with
    | none => trivial
    | some req =>
      refine .fmap ?_ _
      change (serve π _ _ _ _ _).Queries _
      unfold serve
      split
      · trivial
      · split_ifs
        · rw [add_assoc]
          refine .bind' (pub (test ..)) fun o => ?_
          split_ifs
          · refine .map (Alg.Queries.mono (.bind' (.each _ (n := fun _ => 1) fun A => one ..) fun _ =>
              .map (.each _ (n := fun _ => 1) fun i => ?_) _) (by simp)) _
            split_ifs
            exacts [one .., trivial]
          · trivial
        · trivial

theorem opened_recovers (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (cap : 0 < π.B) (pw ω) :
    ((opened π V Key).oneRound S word).Recovers pw ω := by
  obtain ⟨O, ⟨r₀, _⟩, ⟨_, r⟩, _⟩ := ω
  have h := recovers_second (Sharing.recovers high nonzero O (word pw) r₀ r S (fun _ => 0) fun _ _ => cap)
    (by simp [next]) fun got => by
      obtain ⟨ℓ, -, e⟩ := asked_of_fresh S O (word pw) r fun _ => none
      simp only [e]
      simp only [next]
      split_ifs <;> simp
  have out (k) (hk : k ∉ S.1) : ((next π (.fresh S) (word pw) r fun _ => none).run O).2.1 k = none := by
    simp [next, hk]
  simp only [Protocol.Recovers, Scheme.oneRound, Alg.run_map]
  rw [ite_eq_left ⟨O, rfl⟩, Alg.run_map]
  refine congrArg Option.join (Eq.trans ?_ h)
  congr 4
  funext k
  by_cases hk : k ∈ S.1
  · simp only [hk, dite_true]
    split <;> simp [*]
  · simp [hk, out k hk]

end Open

section Instance

open Sharing

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Word := ZMod (2 ^ 128)

/-- The parameters for 3 of 3 servers, shares of degree 1 in a field `F` and 256-bit hash commitments. -/
@[reducible] noncomputable def small {F : Type} (point : Fin 3 ↪ F) :=
  hashed (Ctx := Fin 3) (T := 3) (fun _ : Empty => Unit) Word (Word × Word) Word 1 1 Fin.valEmbedding point fun _ k => k

def everyone : Sets (Fin 3) 3 := ⟨univ, rfl⟩

variable {F : Type} [Field F] [Fintype F] (point word : Fin 3 ↪ F) (nonzero : ∀ k, point k ≠ 0)
include nonzero

/-- With them `opened` meets the hypotheses of `full_three`. -/
theorem opened_meets : ((opened (small point) Word Word).oneRound everyone word).Queries 32 ∧
    ∀ pw ω, ((opened (small point) Word Word).oneRound everyone word).Recovers pw ω := by
  obtain ⟨a, b, c, s, le, h⟩ := opened_queries (π := small point) (V := Word) (Key := Word) everyone word
    (fun _ _ _ _ => trivial) fun _ _ _ _ _ => trivial
  exact ⟨⟨a, b, c, s, le.trans (by simp), h⟩, opened_recovers (π := small point) everyone word (by simp) nonzero (by simp)⟩

/-- The bound against two corrupt servers. -/
theorem full_opened :
    let P := opened (small point) Word Word
    ∃ M : Finset everyone.1, #M ≤ 2 ∧ ∃ (A : (P.oneRound everyone word).Adversary M) (qU : ℕ), qU ≤ 1 ∧
      (∀ real ω, (result (A.full (fun _ => trivial) qU) real ω).2.requests.length + #M ≤ 3 ∧
        (result (A.full (fun _ => trivial) qU) real ω).2.asked.length ≤ 2 ^ 43) ∧
      (qU + 1) / 3 + (1 / 96 - 2 / 2 ^ 128) ≤ advantage (A.full (fun _ => trivial) qU) :=
  have ⟨queries, recovers⟩ := opened_meets point word nonzero
  full_three _ _ everyone word queries (by simp) (by simp) fun pw => by simp [Pr, recovers pw]

end Instance

/-- Such points exist in the field of five elements. -/
theorem points_five : ∃ point : Fin 3 ↪ ZMod 5, ∀ k, point k ≠ 0 :=
  ⟨⟨![1, 2, 3], by decide⟩, by decide⟩

/-- The protocol `clearText` for six of six servers, two passwords and 1024 keys, in the full game. -/
@[reducible] noncomputable def clearSix {X : Type} (Y : X → Type) : Scheme Y (Fin 6) 6 (Fin 2) (ZMod 1024) where
  Stored := Fin 2 → ZMod 1024
  State := Unit
  Session := Unit
  Req := Fin 2
  Rep := ZMod 1024
  Shown := Unit
  Client := Bool
  Coins₀ := Fin 6 → Fin 2 → ZMod 1024
  Coins := Unit
  Public _ := True
  Counted _ := True
  setup pw w := .ret (∑ k, w k pw, w)
  state := ()
  session := ()
  serve _ w _ _ pw := .ret (some (w pw), (), ())
  Last _ := True
  shown _ := ()
  start _ := false
  next
    | false, pw, _, _ => .ret (true, fun _ => some pw, none)
    | true, _, _, replies => .ret (true, fun _ => none, some (some (∑ k, (replies k).getD 0)))

/-- It meets the hypotheses of `full_two`. -/
theorem clearSix_meets {X : Type} (Y : X → Type) : (∀ x, (clearSix Y).Public x) ∧
    ((clearSix Y).oneRound ⟨univ, rfl⟩ (.refl _)).Queries 1 ∧
    ∀ pw ω, ((clearSix Y).oneRound ⟨univ, rfl⟩ (.refl _)).Recovers pw ω := by
  refine ⟨fun _ => trivial, ⟨0, 0, 0, 0, by simp, fun _ _ => trivial, fun _ _ _ => trivial, fun ⟨now, _⟩ _ => ?_,
    fun _ _ m _ => by cases m <;> trivial⟩, fun pw ⟨O, ⟨w, _⟩, _⟩ => ?_⟩
  · simp only [Scheme.oneRound]
    split_ifs
    · cases now <;> trivial
    · trivial
  · simp only [Protocol.Recovers, Scheme.oneRound, Alg.run_map]
    rw [ite_eq_left ⟨O, rfl⟩]
    simp

end OneRound.Witness
