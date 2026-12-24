import OneRound.Evidence
import OneRound.EvidenceTools
import OneRound.SharingHit

/-! What the adversaries of Evidence.lean achieve against the one-round protocol and a variant. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {F V Key D Ctx : Type} [Field F] [Fintype F] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D]
  {point : Fin 3 ↪ F} {Com : Commitment Nil Ctx F} {ctx : Sets (Fin 3) 3 → Fin 3 → Ctx}
  {serve' : Serve V Key point Com ctx} (PRF : Key → Label (three point Com ctx) → Alg Nil F) (word : D ↪ F)

local notation "π₃" => three point Com ctx
local notation "𝔾" => arena serve' PRF word

/-- With the server of the protocol, this is the game of Theorem 5. -/
theorem arena_eq : arena (serve π₃) PRF word = game π₃ V PRF {2} Unit word fun _ : Unit => word := rfl

section Run
variable (nonzero : ∀ k, point k ≠ 0) (H₂ : F × F → V × V) (pw : D) (s : F) (cs : Poly F 2) (cp : Poly F 1)
  (key : Name (three point Com ctx) → Key) (real : Bool) (random : V) (coins : Unit → Poly F 1 × (Fin 3 → Com.Rand))

noncomputable def kept (k : Fin 3) : Stored π₃ V Key :=
  ⟨share π₃ cs s k, share π₃ cp (word pw) k, (H₂ (s, word pw)).1, fun n => if Holds π₃ k n then some (key n) else none⟩

variable (serve') in
/-- The honest parties after the set-up. -/
noncomputable def trioPlain : (𝔾).Plain where
  ask := oracle π₃ PRF (nil, H₂)
  key := (H₂ (s, word pw)).2
  hide k := if real then k else random
  serve k _ a b r := (serve' k (kept word H₂ pw s cs cp key k) a b r).run (oracle π₃ PRF (nil, H₂))
  next c _ now r := (next π₃ now (word pw) (coins c) r).run (oracle π₃ PRF (nil, H₂))

local notation "ω₀" => ((nil, H₂), pw, random, (s, cs, cp, key), coins)
local notation "shown" => ite (real = true) (Prod.snd (H₂ (s, word pw))) random

theorem result_trio (A : (𝔾).Adversary) : result A real ω₀ = (A shown fun k => kept word H₂ pw s cs cp key k).steer
    (trioPlain serve' PRF word H₂ pw s cs cp key real random coins).step (Run.init _) := result_steer ..

/-- The prescribed value of `k`. -/
noncomputable def due (ℓ : Label π₃) (k : Fin 3) (x : F) : F :=
  val π₃ ℓ.1.1 (fun n => (PRF (key n) ℓ).run nil) k (share π₃ cs s k) (share π₃ cp (word pw) k) x

omit [Fintype F] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D] in
theorem value_kept (H) (ℓ k x) : (value π₃ k (kept word H₂ pw s cs cp key k) ℓ x).run (oracle π₃ PRF (nil, H)) =
    due PRF word pw s cs cp key ℓ k x := run_value ..

omit [Fintype F] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D] in
include nonzero in
theorem sum_due (γ) (c : Poly F 1) (x : F) :
    due PRF word pw s cs cp key (trio, γ) 0 (share π₃ c x 0) + due PRF word pw s cs cp key (trio, γ) 1 (share π₃ c x 1) +
      due PRF word pw s cs cp key (trio, γ) 2 (share π₃ c x 2) =
    s + (∑ A, (PRF (key (.inl A)) (trio, γ)).run nil) * (word pw - x) := by
  rw [← sum_val π₃ (show 2 * 1 < 3 by decide) nonzero trio (fun n => (PRF (key n) (trio, γ)).run nil) cs cp c s (word pw) x]
  exact (Fin.sum_univ_three fun k => due PRF word pw s cs cp key (trio, γ) k (share π₃ c x k)).symm

omit [Fintype F] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D] in
include nonzero in
theorem sum_due' (γ) (x : F) : due PRF word pw s cs cp key (trio, γ) 0 x + due PRF word pw s cs cp key (trio, γ) 1 x +
    due PRF word pw s cs cp key (trio, γ) 2 x = s + (∑ A, (PRF (key (.inl A)) (trio, γ)).run nil) * (word pw - x) := by
  simpa [share] using sum_due PRF word nonzero pw s cs cp key γ 0 x

/-- The label of commitments to `y`. -/
noncomputable def marked (y : F) : Label π₃ :=
  (trio, fun k => some ((Com.commit (ctx trio k) y (Classical.arbitrary _)).run nil).1)

omit [Fintype V] [Fintype Key] [Nonempty Key] [Fintype F] [Field F] in
theorem passes_iff (k count) (x : Fin 3 → F) (ρ : Fin 3 → Com.Rand) :
    Passes (π := π₃) (fun x => oracle π₃ PRF (nil, H₂) (.pub x)) k count false
      ⟨(trio, fun k => some ((Com.commit (ctx trio k) (x k) (ρ k)).run nil).1), x k,
        ((Com.commit (ctx trio k) (x k) (ρ k)).run nil).2⟩ ↔ count < 2 :=
  ⟨fun h => h.choose_spec.2.1.2.2, fun h => ⟨_, rfl, ⟨rfl, fun i => by simp [trio], h⟩, Com.complete nil ..⟩⟩

include nonzero

theorem run_guess (d₀ : D) : let r := result (guess (serve' := serve π₃) PRF word d₀) real ω₀
    (r.1 = true ↔ (H₂ (s + (∑ A, (PRF (key (.inl A)) (marked (word d₀))).run nil) * (word pw - word d₀), word d₀)).2 = shown) ∧
      r.2.answers = 2 ∧ r.2.hashes = 1 ∧ r.2.tests = 0 := by
  have pass (k count) := passes_iff PRF H₂ k count (fun _ => word d₀) fun _ => Classical.arbitrary _
  rw [result_trio]
  simp only [guess, total, bind_assoc', make, Alg.steer_move, Alg.steer_pure, pure_bind', trioPlain, own, value_kept]
  simp [Plain.step, Run.init, run_serve, pass, value_kept, Run.served, oracle, Run.answers, Run.hashes,
    sum_due' PRF word nonzero, marked]

theorem run_twice : let r := result (twice (serve' := noOpening) PRF word) real ω₀
    let a := ∑ A, (PRF (key (.inl A)) (marked 0)).run nil
    (r.1 = true ↔ ∃ d, (H₂ (s + a * (word pw - word d), word d)).2 = shown) ∧
      r.2.answers = 4 ∧ r.2.hashes = Fintype.card D ∧ r.2.tests = 0 := by
  have (a p w : F) : s + a * p - (s + a * p - (s + a * (p - 1))) * w = s + a * (p - w) := by ring
  rw [result_trio]
  simp only [twice, total, bind_assoc', make, Alg.steer_move, pure_bind']
  rw [steer_each]
  simp only [Alg.steer_pure, trioPlain, own, value_kept]
  simp [Plain.step, Run.init, noOpening, value_kept, Run.served, oracle, Run.answers, Run.hashes,
    sum_due' PRF word nonzero, marked, Function.comp_def, this, -add_sub_add_left_eq_sub]

theorem run_watch : let r := result (watch (serve' := serve π₃) PRF word) real ω₀
    r.1 = true ∧ ¬ r.2.wrong ∧ r.2.answers = 0 ∧ r.2.hashes = 0 ∧ r.2.tests = 1 := by
  let x := share π₃ (coins ()).1 (word pw)
  let made (k) := (Com.commit (ctx trio k) (x k) ((coins ()).2 k)).run nil
  let ℓ : Label π₃ := (trio, fun k => some (made k).1)
  have fresh (r) : (next π₃ (.fresh trio) (word pw) (coins ()) r).run (oracle π₃ PRF (nil, H₂)) =
      (.asked ℓ (word pw), fun k => some ⟨ℓ, x k, (made k).2⟩, none) := by
    simp [next, pub, show trio.1 = univ from rfl]
    exact ⟨rfl, funext fun _ => rfl⟩
  have served (k) : (serve π₃ k (kept word H₂ pw s cs cp key k) 0 false ⟨ℓ, x k, (made k).2⟩).run (oracle π₃ PRF (nil, H₂)) =
      (some ((H₂ (s, word pw)).1, due PRF word pw s cs cp key ℓ k (x k)), 1, true) := by
    rw [run_serve, ite_eq_left ((passes_iff PRF H₂ k 0 x (coins ()).2).2 (by decide)), value_kept]
    rfl
  have asked (r : Fin 3 → Option (V × F)) (h : ∀ k, r k = some ((H₂ (s, word pw)).1, due PRF word pw s cs cp key ℓ k (x k))) :
      (next π₃ (.asked ℓ (word pw)) (word pw) (coins ()) r).run (oracle π₃ PRF (nil, H₂)) =
        (.done, fun _ => none, some (some (H₂ (s, word pw)).2)) := by
    have ex : ∃ C, ∀ k ∈ trio.1, (r k).map Prod.fst = some C := ⟨_, fun k _ => by rw [h]; rfl⟩
    have := ex.choose_spec 0 (mem_univ _)
    rw [h] at this
    simp only [next, ℓ, dite_eq_left ex, ← Option.some.inj this, h₂, Alg.run_bind', Alg.run_pure, Alg.run_query, oracle]
    rw [show ∑ k ∈ trio.1, ((r k).map Prod.snd).getD 0 = s by
      simpa [h, show trio.1 = univ from rfl, Fin.sum_univ_three] using
        sum_due PRF word nonzero pw s cs cp key ℓ.2 (coins ()).1 (word pw)]
    simp
  rw [result_trio]
  simp only [watch, make, Alg.steer_move, Alg.steer_pure, trioPlain, own]
  simp [Plain.step, Run.init, fresh, served, value_kept, Run.served, Run.answers, Run.hashes, Run.Waits, Run.moved,
    Run.keep, Run.Tests, seen, Fin.forall_fin_succ, Fin.exists_fin_succ]
  rw [asked _ fun k => by fin_cases k <;> simp [Run.replies, kept]]
  simp

end Run

variable (nonzero : ∀ k, point k ≠ 0) [Nonempty V]
include nonzero

/-- Two answers test one password: the first term of Theorem 5(c) is attained. -/
theorem guess_wins (d₀ : D) : Within (guess (V := V) (serve' := serve π₃) PRF word d₀) 2 1 0 ∧
    1 / Fintype.card D - 1 / Fintype.card V ≤ advantage (guess (V := V) (serve' := serve π₃) PRF word d₀) := by
  have : Nonempty D := ⟨d₀⟩
  constructor
  · intro real
    rintro ⟨⟨O, H₂⟩, pw, random, ⟨s, cs, cp, key⟩, coins⟩
    obtain rfl : O = nil := funext fun x => x.elim
    have := (run_guess PRF word nonzero H₂ pw s cs cp key real random coins d₀).2
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  refine le_trans (by simp) (le_advantage_of_word _ (n := 1) (fun b => {(b.1.2 (b.2.2.1.1 +
    (∑ A, (PRF (b.2.2.1.2.2.2 (.inl A)) (marked (word d₀))).run nil) * (word b.2.1 - word d₀), word d₀)).2})
    (fun _ => (card_singleton _).le) ?_ d₀ ?_)
  · rintro ⟨⟨O, H₂⟩, pw, random, ⟨s, cs, cp, key⟩, coins⟩ e
    obtain rfl : O = nil := funext fun x => x.elim
    exact mem_singleton.2 ((run_guess PRF word nonzero H₂ pw s cs cp key false random coins d₀).1.1 e).symm
  · rintro ⟨⟨O, H₂⟩, pw, random, ⟨s, cs, cp, key⟩, coins⟩ e
    obtain rfl : O = nil := funext fun x => x.elim
    obtain rfl : pw = d₀ := e
    refine (run_guess PRF word nonzero H₂ pw s cs cp key true random coins pw).1.2 ?_
    rw [sub_self, mul_zero, add_zero, ite_eq_left rfl]

/-- Without the test of the opening, four answers and `|D|` queries give the key. -/
theorem twice_wins [Nonempty D] : Within (twice (V := V) (serve' := noOpening) PRF word) 4 (Fintype.card D) 0 ∧
    1 - Fintype.card D / Fintype.card V ≤ advantage (twice (V := V) (serve' := noOpening) PRF word) := by
  refine ⟨fun real => ?_, le_advantage_of_all _ (fun b => univ.image fun d => (b.1.2 (b.2.2.1.1 +
    (∑ A, (PRF (b.2.2.1.2.2.2 (.inl A)) (marked 0)).run nil) * (word b.2.1 - word d), word d)).2)
    (fun _ => card_image_le) ?_ ?_⟩
  · rintro ⟨⟨O, H₂⟩, pw, random, ⟨s, cs, cp, key⟩, coins⟩
    obtain rfl : O = nil := funext fun x => x.elim
    have := (run_twice PRF word nonzero H₂ pw s cs cp key real random coins).2
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  · rintro ⟨⟨O, H₂⟩, pw, random, ⟨s, cs, cp, key⟩, coins⟩ e
    obtain rfl : O = nil := funext fun x => x.elim
    obtain ⟨d, hd⟩ := (run_twice PRF word nonzero H₂ pw s cs cp key false random coins).1.1 e
    exact mem_image.2 ⟨d, mem_univ _, hd⟩
  · rintro ⟨⟨O, H₂⟩, pw, random, ⟨s, cs, cp, key⟩, coins⟩
    obtain rfl : O = nil := funext fun x => x.elim
    refine (run_twice PRF word nonzero H₂ pw s cs cp key true random coins).1.2 ⟨pw, ?_⟩
    rw [sub_self, mul_zero, add_zero, ite_eq_left rfl]

omit [Nonempty V] in
/-- An honest recovery that the adversary schedules returns the challenge key for both bits, and counts as one test. -/
theorem watch_sees (real) : ∀ ω, let r := result (watch (V := V) (serve' := serve π₃) PRF word) real ω
    r.1 = true ∧ ¬ r.2.wrong ∧ r.2.answers = 0 ∧ r.2.hashes = 0 ∧ r.2.tests = 1 := by
  rintro ⟨⟨O, H₂⟩, pw, random, ⟨s, cs, cp, key⟩, coins⟩
  obtain rfl : O = nil := funext fun x => x.elim
  exact run_watch PRF word nonzero H₂ pw s cs cp key real random coins

end OneRound.Sharing
