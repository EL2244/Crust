import OneRound.LowerBound
import OneRound.Tight

/-! Two small protocols: the hypotheses of the lower bounds can hold, and they are needed. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

section Clear

variable {X : Type} (Y : X → Type) (Server D K : Type) [Fintype Server] [Fintype D] [AddCommGroup K] [Fintype K]

/-- Each server holds a table with a share for each password, and the client sends its password in the clear. -/
noncomputable def clearText : Protocol Y Server D K where
  Pub := Unit
  State := D → K
  Msg := D
  Reply := K
  Mem := Unit
  Coins := Server → D → K
  setup pw w := .ret (∑ k, w k pw, (), w)
  first pw _ _ := .ret (fun _ => pw, ())
  serve _ w pw _ := .ret (w pw)
  finish _ replies := .ret (some (∑ k, replies k))

theorem clearText_queries (q : ℕ) : (clearText Y Server D K).Queries q :=
  ⟨0, 0, 0, 0, by simp, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩

theorem clearText_recovers (pw ω) : (clearText Y Server D K).Recovers pw ω := rfl

variable {Y Server D K} {M : Finset Server} (A : (clearText Y Server D K).Adversary M) (honest : ↥Mᶜ)

/-- The password, the independent key, the oracle and the coins. -/
abbrev ClearSample (Y : X → Type) (Server D K : Type) :=
  D × K × Oracle Y × (Server → D → K) × (Server → D → K) × (Server → Server → D → K)

/-- Exchanges the key and the independent key by a change of the share of one server. -/
noncomputable def clearSwap (k₀ : Server) : ClearSample Y Server D K → ClearSample Y Server D K
  | (pw, ρ, O, w, rest) => (pw, ∑ k, w k pw, O, w + Pi.single k₀ (Pi.single pw (ρ - ∑ k, w k pw)), rest)

omit [Fintype D] [Fintype K] in
theorem sum_single (k₀ : Server) (pw : D) (c : K) (w : Server → D → K) :
    ∑ k, (w + (Pi.single k₀ (Pi.single pw c) : Server → D → K)) k pw = ∑ k, w k pw + c := by
  simp [sum_add_distrib, ← Finset.sum_apply]

omit [Fintype D] [Fintype K] in
theorem clearSwap_involutive (k₀ : Server) : Function.Involutive (clearSwap (Y := Y) (D := D) (K := K) k₀) := by
  intro ⟨pw, ρ, O, w, rest⟩
  simp only [clearSwap, sum_single]
  simp [add_assoc, ← Pi.single_add]

/-- The password that the adversary sends to the server `honest`, in the game with the independent key. -/
noncomputable def clearGuess : ClearSample Y Server D K → D
  | (pw, ρ, O, w, _) => ((A.send ρ () (fun k => w k) fun _ => pw).run O).1 honest

theorem accepts_clearSwap (ω) (good : clearGuess A honest ω ≠ ω.1) :
    A.Accepts true (clearSwap honest.1 ω) ↔ A.Accepts false ω := by
  obtain ⟨pw, ρ, O, w, rc, r⟩ := ω
  let w' : Server → D → K := w + Pi.single honest.1 (Pi.single pw (ρ - ∑ k, w k pw))
  have key : ∑ k, w' k pw = ρ := by simp only [w', sum_single, add_sub_cancel]
  have state : (fun k : M => w' k) = fun k : M => w k := funext fun k => by
    have : k.1 ≠ honest.1 := fun h => mem_compl.1 honest.2 (h ▸ k.2)
    simp [w', this]
  have reply (m : ↥Mᶜ → D) (hm : m honest ≠ pw) : (fun k : ↥Mᶜ => w' k (m k)) = fun k : ↥Mᶜ => w k (m k) :=
    funext fun k => by
      by_cases h : k = honest <;> simp [w', h, hm, Subtype.ext_iff.not.1]
  let sent (κ : K) (w : Server → D → K) := (A.send κ () (fun k => w k) fun _ => pw).run O
  change (A.guess (sent (∑ k, w' k pw) w').2 fun k => w' k ((sent (∑ k, w' k pw) w').1 k)).run O = true ↔
    (A.guess (sent ρ w).2 fun k => w k ((sent ρ w).1 k)).run O = true
  simp only [sent, key, state]
  rw [reply _ good]

variable [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Nonempty D]

theorem Pr_clearGuess (blind : A.recoveries = 0) :
    Pr (fun ω => clearGuess A honest ω = ω.1) ≤ 1 / Fintype.card D := by
  obtain ⟨pw₀⟩ := ‹Nonempty D›
  have same : ∀ key pub st m m', A.send key pub st m = A.send key pub st m' := by
    simpa [Protocol.Adversary.recoveries] using blind
  exact Pr_guess_le (.refl D) _ (fun _ => .refl _) (fun b => clearGuess A honest (pw₀, b)) fun pw b =>
    congrArg (fun B : Alg Y _ => (B.run b.2.1).1 honest) (same ..)

end Clear

/-- With one honest server and no honest recovery, no adversary against `clearText` has advantage above `1 / |D|`. -/
theorem clear {X : Type} (Y : X → Type) [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    (Server D K : Type) [Fintype Server] [Fintype D] [Nonempty D] [AddCommGroup K] [Fintype K] :
    (clearText Y Server D K).Queries 0 ∧ (∀ pw ω, (clearText Y Server D K).Recovers pw ω) ∧
      ∀ M ≠ univ, ∀ A : (clearText Y Server D K).Adversary M, A.recoveries = 0 →
        A.advantage ≤ 1 / Fintype.card D := by
  refine ⟨clearText_queries .., clearText_recovers _ _ _ _, fun M hM A blind => ?_⟩
  obtain ⟨k, hk⟩ : Mᶜ.Nonempty := by simpa [nonempty_iff_ne_empty] using hM
  refine (abs_Pr_sub_le _ (clearSwap_involutive k).injective.injOn (accepts_clearSwap A ⟨k, hk⟩)).trans ?_
  simpa using Pr_clearGuess A ⟨k, hk⟩ blind

section Hashed

variable (Server D K : Type) [Fintype Server]

/-- The key is the value of the oracle at the password, and the servers do nothing. -/
def hashOnly : Protocol (fun _ : D => K) Server D K where
  Pub := Unit
  State := Unit
  Msg := Unit
  Reply := Unit
  Mem := D
  Coins := Unit
  setup pw _ := .ask pw fun key => .ret (key, (), fun _ => ())
  first pw _ _ := .ret (fun _ => (), pw)
  serve _ _ _ _ := .ret ()
  finish pw _ := .ask pw fun key => .ret (some key)

variable {Server D K} {M : Finset Server} (A : (hashOnly Server D K).Adversary M)

/-- The adversary on the challenge `κ`, as one algorithm. -/
def hashedRun (κ : K) : Alg (fun _ : D => K) Bool :=
  (A.send κ () (fun _ => ()) fun _ => ()).bind fun x => A.guess x.2 fun _ => ()

theorem hashedRun_queries {n : ℕ} (h : A.Queries n) (κ : K) : (hashedRun A κ).Queries n :=
  let ⟨_, _, le, send, guess⟩ := h
  ((send ..).bind fun _ => guess ..).mono le

/-- Exchanges the key and the independent key. -/
noncomputable def hashedSwap {R : Type} : D × K × (D → K) × R → D × K × (D → K) × R
  | (pw, ρ, O, rest) => (pw, O pw, Function.update O pw ρ, rest)

theorem hashedSwap_involutive {R : Type} : Function.Involutive (hashedSwap (D := D) (K := K) (R := R)) :=
  fun _ => by simp [hashedSwap]

theorem accepts_hashedSwap (ω : D × K × (hashOnly Server D K).World)
    (good : ω.1 ∉ (hashedRun A ω.2.1).queried ω.2.2.1) : A.Accepts true (hashedSwap ω) ↔ A.Accepts false ω := by
  obtain ⟨pw, ρ, O, rest⟩ := ω
  have run (real ρ O) : A.Accepts real (pw, ρ, O, rest) ↔ (hashedRun A (if real then O pw else ρ)).run O = true := by
    rw [hashedRun, Alg.run_bind]; rfl
  have same : (hashedRun A ρ).run (Function.update O pw ρ) = (hashedRun A ρ).run O :=
    Alg.run_congr _ fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx good) ..
  simp [hashedSwap, run, same]

end Hashed

/-- An adversary against `hashOnly` with `n` queries has advantage at most `n / |D|`, whichever servers it corrupts. -/
theorem hashed (Server D K : Type) [Fintype Server] [Fintype D] [Nonempty D] [Fintype K] [Nonempty K] :
    (hashOnly Server D K).Queries 2 ∧ (∀ pw ω, (hashOnly Server D K).Recovers pw ω) ∧
      ∀ M, ∀ A : (hashOnly Server D K).Adversary M, ∀ n, A.Queries n → A.advantage ≤ n / Fintype.card D := by
  refine ⟨⟨1, 0, 1, 0, by simp, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ _ => trivial⟩, fun _ _ => rfl, fun M A n h => ?_⟩
  refine (abs_Pr_sub_le _ hashedSwap_involutive.injective.injOn (accepts_hashedSwap A)).trans ?_
  simp only [not_not]
  exact Pr_mem_set_le (fun b : K × (hashOnly Server D K).World => (hashedRun A b.1).queried b.2.1)
    fun b => (hashedRun_queries A h b.1).card_queried b.2.1

/-- With two passwords the conclusion of `lower_bound_recoveries` fails for `clearText` with two servers and `f₀ = 1`. -/
theorem three_needed {X : Type} (Y : X → Type) [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    (D K : Type) [Fintype D] [AddCommGroup K] [Fintype K] (hD : Fintype.card D = 2) (hK : 128 < Fintype.card K)
    (M : Finset (Fin 2)) (hM : M.card ≤ 1) (A : (clearText Y (Fin 2) D K).Adversary M) :
    A.advantage < (A.recoveries + 1 + 1 / 32) / Fintype.card D - (1 - 1) - 2 / Fintype.card K := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  have small : (2 : ℝ) / Fintype.card K < 2 / 128 := by gcongr; exact_mod_cast hK
  have bound : A.advantage ≤ (A.recoveries + 1) / 2 := by
    by_cases blind : A.recoveries = 0
    · simpa [hD, blind] using (clear Y _ D K).2.2 M (by rintro rfl; simp at hM) A blind
    · have : (1 : ℝ) ≤ A.recoveries := by exact_mod_cast Nat.pos_of_ne_zero blind
      linarith [A.advantage_le_one]
  rw [hD]
  push_cast
  linarith

/-- For three passwords and 128-bit keys, `lower_bound_recoveries` gives an adversary above `(recoveries + 1) / 3`. -/
theorem three_suffices {X : Type} (Y : X → Type) [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] :
    ∃ M : Finset (Fin 2), M.card ≤ 1 ∧ ∃ A : (clearText Y (Fin 2) (Fin 3) (ZMod (2 ^ 128))).Adversary M,
      A.Queries (2 ^ 28) ∧ (A.recoveries + 1) / 3 < A.advantage := by
  obtain ⟨M, hM, A, hA, adv⟩ := lower_bound_recoveries (clearText Y (Fin 2) (Fin 3) (ZMod (2 ^ 128))) (f₀ := 1) (π := 1)
    (clearText_queries _ _ _ _ 1) le_rfl (by simp) (by simp) (by simp) fun pw => by simp [Pr, clearText_recovers]
  refine ⟨M, hM, A, by simpa using hA, lt_of_lt_of_le ?_ adv⟩
  simp only [ZMod.card, Fintype.card_fin]
  push_cast
  linarith

end OneRound
