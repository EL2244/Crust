import OneRound.Evidence
import OneRound.EvidenceTools
import OneRound.Correct

/-! What the adversaries of Evidence.lean achieve against the two-round protocol and its variants. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Tickets

open Scheme.Game

variable {W V Key D : Type} [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D]
  {serve' : Serve W V Key} {next' : Next W V Key} (F : Key → Input Bool V 2 1 → Alg Nil V) (word : D ↪ W)

local notation "𝔾" => arena serve' next' F word

/-- With the server and the client of the protocol, this is the game of Theorem 1. -/
theorem arena_eq : arena (serve 1) next F word = game 1 F {true} Unit word fun _ : Unit => word := rfl

theorem least_empty : leastOutside (∅ : Finset (Fin 1)) = some 0 := by decide

section Run
variable (H₁ : Salted Bool W V 2 1 → V) (H₂ : V × W → V × V) (pw : D) (s : V) (σ : Bool → Key)

noncomputable def pairSalt (k : Bool) : V := (F (σ k) (.inl ticket)).run nil
noncomputable def pairDig (w : W) : V := H₁ (ticket, fun k => some (pairSalt F σ k), w)
noncomputable def pairAns (k : Bool) (d : V) : V := (F (σ k) (.inr (ticket, d))).run nil
noncomputable def pairMask : V := s + (pairAns F σ true (pairDig F H₁ σ (word pw)) + pairAns F σ false (pairDig F H₁ σ (word pw)))

omit [Fintype W] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D] in
theorem setup_pair : (setup (word pw) (s, σ)).run (oracle F (nil, H₁, H₂)) = ((H₂ (s, word pw)).2, fun k =>
    ⟨σ k, (H₂ (s, word pw)).1, fun _ => some (pairMask F word H₁ pw s σ)⟩) := by
  rw [setup_eq]
  refine Prod.ext rfl (funext fun k => ?_)
  dsimp only
  congr 1
  funext ⟨⟨S, hS⟩, j⟩
  obtain rfl : S = univ := eq_univ_of_card S hS
  obtain rfl : j = 0 := Subsingleton.elim ..
  simp [masked, oracle, pairMask, pairAns, pairDig, pairSalt, ticket, pair]

variable (real : Bool) (random : V) (coins : Unit → Unit)

local notation "ω₀" => ((nil, H₁, H₂), pw, random, (s, σ), coins)
local notation "shown" => ite (real = true) (Prod.snd (H₂ (s, word pw))) random

variable (serve' next') in
/-- The honest parties after the set-up. -/
noncomputable def pairPlain : (𝔾).Plain where
  ask := oracle F (nil, H₁, H₂)
  key := (H₂ (s, word pw)).2
  hide k := if real then k else random
  serve k _ a b r :=
    (serve' k ⟨σ k, (H₂ (s, word pw)).1, fun _ => some (pairMask F word H₁ pw s σ)⟩ a b r).run (oracle F (nil, H₁, H₂))
  next _ _ now r := (next' now (word pw) r).run (oracle F (nil, H₁, H₂))

local notation "parties" => pairPlain serve' next' F word H₁ H₂ pw s σ real random

theorem result_pair (A : (𝔾).Adversary) : result A real ω₀ =
    (A shown fun k => ⟨σ k, (H₂ (s, word pw)).1, fun _ => some (pairMask F word H₁ pw s σ)⟩).steer (parties).step (Run.init _) := by
  rw [result_steer, Adversary.at, honest]
  erw [setup_pair]
  rfl

theorem run_guess (d₀ : D) : let r := result (guess (serve' := serve 1) (next' := next) F word d₀) real ω₀
    let d := pairDig F H₁ σ (word d₀)
    (r.1 = true ↔ (H₂ (pairMask F word H₁ pw s σ - (pairAns F σ true d + pairAns F σ false d), word d₀)).2 = shown) ∧
      r.2.answers = 1 ∧ r.2.hashes = 2 ∧ r.2.tests = 0 := by
  have : (fun k : Bool => some (if k = true then (F (σ true) (.inl ticket)).run nil else (F (σ false) (.inl ticket)).run nil)) =
      fun k => some (pairSalt F σ k) := funext fun k => by cases k <;> rfl
  rw [result_pair]
  simp only [guess, make, Alg.steer_move, Alg.steer_pure, pairPlain]
  simp [Plain.step, Run.init, serve, least_empty, Run.served, prf, oracle, saltOf, answerOf, Run.answers, Run.hashes,
    show (pair, (0 : Fin 1)) = ticket from rfl, this, pairAns, pairDig]

omit [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] in
theorem agree_pair {parts : Bool → Option (Part V 1)} {u : Bool → V} {c C : V} (h : ∀ k, parts k = some ⟨0, u k, c, C, ∅⟩)
    (w : W) : agree (Y := Nil) (Key := Key) pair parts w = digest ⟨ticket, fun k => some (u k), c, C, []⟩ w := by
  have ex : ∃ t : Fin 1 × V × V, ∀ k ∈ pair.1, ∃ p, parts k = some p ∧ (p.j, p.c, p.C) = t :=
    ⟨(0, c, C), fun k _ => ⟨_, h k, rfl⟩⟩
  have t : ex.choose = (0, c, C) := by
    obtain ⟨p, e, e'⟩ := ex.choose_spec true (mem_univ _)
    obtain rfl := Option.some.inj (e.symm.trans (h true))
    exact e'.symm
  rw [agree, dite_eq_left ex, t]
  simp [h, pair, ticket]

/-- The state after `overhear`. -/
theorem run_overhear
    (hs : ∀ st, serve' false st (∅, 0) ∅ (.salt pair none) = serve 1 false st (∅, 0) ∅ (.salt pair none))
    (hn : ∀ r, next' (.fresh pair) (word pw) r = next (.fresh pair) (word pw) r ∧
      next' (.opened pair) (word pw) r = next (.opened pair) (word pw) r) :
    (overhear F word ⟨σ true, (H₂ (s, word pw)).1, fun _ => some (pairMask F word H₁ pw s σ)⟩).steer (parties).step
      (Run.init _) = (pairDig F H₁ σ (word pw), { Run.init 𝔾 with
      state := Function.update (fun _ => (∅, 0)) false ({ticket}, 0)
      session := Function.update (fun _ _ => ∅) false (Function.update (fun _ => ∅) (.inr ()) {ticket})
      client _ := some (.asked ⟨ticket, fun k => some (pairSalt F σ k), pairMask F word H₁ pw s σ, (H₂ (s, word pw)).1, [word pw]⟩ (word pw))
      sent _ _ := some (.digest ticket (pairDig F H₁ σ (word pw))) }) := by
  simp only [overhear, make, Alg.steer_move, Alg.steer_pure, pairPlain]
  simp [Plain.step, Run.init, serve, least_empty, Run.served, prf, oracle, hs, hn, next, Run.Waits, Run.moved, Run.keep,
    Run.replies, Run.Tests, show (pair, (0 : Fin 1)) = ticket from rfl, show pair.1 = univ from rfl]
  rw [agree_pair (u := pairSalt F σ) (c := pairMask F word H₁ pw s σ) (C := (H₂ (s, word pw)).1) fun k => by cases k <;> simp [pairSalt]]
  simp [digest, h₁, oracle, seen, digestOf, pairDig, show ticket.1.1 = univ from rfl, funext_iff]

theorem run_replay (h : serve' = anySession ∨ serve' = noMarks) :
    let r := result (replay (serve' := serve') (next' := next) F word) real ω₀
    (r.1 = true ↔ ∃ d, (H₂ (s, word d)).2 = shown) ∧ r.2.answers = 1 ∧ r.2.hashes = Fintype.card D ∧ r.2.tests = 0 := by
  rw [result_pair, replay, Alg.steer_bind', run_overhear _ _ _ _ _ _ _ _ _ (by rcases h with rfl | rfl <;> exact fun _ => rfl)
    fun _ => ⟨rfl, rfl⟩]
  simp only [make, Alg.steer_move]
  rw [steer_each]
  simp only [Alg.steer_pure, pairPlain]
  rcases h with rfl | rfl <;>
    simp [Plain.step, Run.init, anySession, noMarks, serve, Run.served, prf, oracle, answerOf, Run.answers, Run.hashes,
      show (pair, (0 : Fin 1)) = ticket from rfl, pairMask, pairAns, Function.comp_def]

theorem run_watch (δ : V) :
    let r := result (watch (serve' := serve 1) (next' := next) F word δ) real ω₀
    (δ = 0 → r.1 = true ∧ ¬ r.2.wrong) ∧ r.2.answers = 0 ∧ r.2.hashes = 0 ∧ r.2.tests = 1 := by
  rw [result_pair, watch, Alg.steer_bind', run_overhear _ _ _ _ _ _ _ _ _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩]
  simp only [make, Alg.steer_move, Alg.steer_pure, pairPlain]
  simp [Plain.step, Run.init, serve, Run.served, prf, oracle, Run.answers, Run.hashes, next, Run.Waits, Run.moved,
    Run.keep, Run.replies, Run.Tests, show ticket.1.1 = univ from rfl, seen, h₂, pairMask, pairAns]
  rintro rfl
  simp

theorem run_noCheck (δ : V) :
    let r := result (watch (serve' := serve 1) (next' := noCheck) F word δ) real ω₀
    (r.2.wrong ↔ (H₂ (s - δ, word pw)).2 ≠ (H₂ (s, word pw)).2) ∧ r.2.answers = 0 ∧ r.2.hashes = 0 ∧ r.2.tests = 1 := by
  rw [result_pair, watch, Alg.steer_bind', run_overhear (next' := noCheck) _ _ _ _ _ _ _ _ _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩]
  simp only [make, Alg.steer_move, Alg.steer_pure, pairPlain]
  have (a b : V) : s + (a + b) - (a + δ + b) = s - δ := by abel
  simp [Plain.step, Run.init, serve, Run.served, prf, oracle, Run.answers, Run.hashes, noCheck, Run.Waits, Run.moved,
    Run.keep, Run.replies, Run.Tests, show ticket.1.1 = univ from rfl, h₂, pairMask, pairAns, this]

theorem run_cut : (result (cut (serve' := serve 1) (next' := next) F word) real ω₀).1 = true := by
  rw [result_pair]
  simp only [cut, make, Alg.steer_move, Alg.steer_pure, pairPlain]
  simp [Plain.step, Run.init, next, Run.Waits, Run.moved, Run.keep, Run.replies, show pair.1 = univ from rfl, seen, stop]

end Run

/-- One answer tests one password: the first term of Theorem 1 is attained. -/
theorem guess_wins (d₀ : D) : Within (guess (serve' := serve 1) (next' := next) F word d₀) 1 2 0 ∧
    1 / Fintype.card D - 1 / Fintype.card V ≤ advantage (guess (serve' := serve 1) (next' := next) F word d₀) := by
  have : Nonempty D := ⟨d₀⟩
  constructor
  · intro real
    rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
    obtain rfl : O = nil := funext fun x => x.elim
    have := (run_guess F word H₁ H₂ pw s σ real random coins d₀).2
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  refine le_trans (by simp) (le_advantage_of_word _ (n := 1) (fun b => {(b.1.2.2 (pairMask F word b.1.2.1 b.2.1 b.2.2.1.1 b.2.2.1.2 -
      (pairAns F b.2.2.1.2 true (pairDig F b.1.2.1 b.2.2.1.2 (word d₀)) + pairAns F b.2.2.1.2 false (pairDig F b.1.2.1 b.2.2.1.2 (word d₀))),
      word d₀)).2}) (fun _ => (card_singleton _).le) ?_ d₀ ?_)
  swap
  · rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩ e
    obtain rfl : O = nil := funext fun x => x.elim
    obtain rfl : pw = d₀ := e
    exact (run_guess F word H₁ H₂ pw s σ true random coins pw).1.2 (by simp [pairMask])
  · rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩ e
    obtain rfl : O = nil := funext fun x => x.elim
    exact mem_singleton.2 ((run_guess F word H₁ H₂ pw s σ false random coins d₀).1.1 e).symm

/-- Without the test of the session, or without marks, one answer and `|D|` queries give the key. -/
theorem replay_wins [Nonempty D] (h : serve' = anySession ∨ serve' = noMarks) :
    Within (replay (serve' := serve') (next' := next) F word) 1 (Fintype.card D) 0 ∧
      1 - Fintype.card D / Fintype.card V ≤ advantage (replay (serve' := serve') (next' := next) F word) := by
  refine ⟨fun real => ?_, le_advantage_of_all _ (fun b => univ.image fun d => (b.1.2.2 (b.2.2.1.1, word d)).2)
    (fun _ => card_image_le) ?_ ?_⟩
  rotate_left
  swap
  rotate_right
  · rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
    obtain rfl : O = nil := funext fun x => x.elim
    have := (run_replay F word H₁ H₂ pw s σ real random coins h).2
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  · rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
    obtain rfl : O = nil := funext fun x => x.elim
    exact (run_replay F word H₁ H₂ pw s σ true random coins h).1.2 ⟨pw, rfl⟩
  · rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩ e
    obtain rfl : O = nil := funext fun x => x.elim
    obtain ⟨d, hd⟩ := (run_replay F word H₁ H₂ pw s σ false random coins h).1.1 e
    exact mem_image.2 ⟨d, mem_univ _, hd⟩

/-- An honest recovery that the adversary schedules returns the challenge key for both bits, and counts as one test. -/
theorem watch_sees (real) : ∀ ω, let r := result (watch (serve' := serve 1) (next' := next) F word 0) real ω
    r.1 = true ∧ ¬ r.2.wrong ∧ r.2.answers = 0 ∧ r.2.hashes = 0 ∧ r.2.tests = 1 := by
  rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
  obtain rfl : O = nil := funext fun x => x.elim
  have := run_watch F word H₁ H₂ pw s σ real random coins 0
  exact ⟨(this.1 rfl).1, (this.1 rfl).2, this.2⟩

/-- The adversary sees requests to honest servers, a client waits for all replies, and a refusal gives `⊥`. -/
theorem cut_sees (real) : ∀ ω, (result (cut (serve' := serve 1) (next' := next) F word) real ω).1 = true := by
  rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
  obtain rfl : O = nil := funext fun x => x.elim
  exact run_cut F word H₁ H₂ pw s σ real random coins

/-- The protocol refuses the replayed digest, and a refusal is no answer. -/
theorem replay_refused (real) : ∀ ω, let r := result (replay (serve' := serve 1) (next' := next) F word) real ω
    r.2.requests.map (·.2.2) = [false, false] ∧ r.2.answers = 0 := by
  rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
  obtain rfl : O = nil := funext fun x => x.elim
  rw [result_pair, replay, Alg.steer_bind', run_overhear _ _ _ _ _ _ _ _ _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩]
  simp only [make, Alg.steer_move]
  rw [steer_each]
  simp [Alg.steer_pure, pairPlain, Plain.step, Run.init, serve, Run.served, Run.answers,
    show (pair, (0 : Fin 1)) = ticket from rfl]

/-- A step on a refusal gives `⊥` and is no test. -/
theorem starve_sees (real) : ∀ ω, let r := result (starve (serve' := serve 1) (next' := next) F word) real ω
    r.1 = true ∧ r.2.tests = 0 := by
  rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
  obtain rfl : O = nil := funext fun x => x.elim
  rw [result_pair, starve, Alg.steer_bind', run_overhear _ _ _ _ _ _ _ _ _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩]
  simp [make, Alg.steer_move, Alg.steer_pure, pairPlain, Plain.step, Run.init, next, Run.Waits, Run.moved, Run.keep,
    Run.replies, Run.Tests, show ticket.1.1 = univ from rfl, seen, stop]

/-- Queries to the oracle under the PRF are answered and do not count for `q_H`. -/
theorem pub_free {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] (F : Key → Input Bool V 2 1 → Alg Y V) (x : X)
    (test : Y x → Bool) (real ω) :
    let r := result (G := game 1 F {true} Unit word fun _ : Unit => word)
      (fun _ _ => .ask (.query (.pub x) trivial) fun y => .ret (test y)) real ω
    r.1 = test (ω.1.1 x) ∧ r.2.hashes = 0 := by
  rw [result_steer]
  simp [Adversary.at, Alg.steer, Plain.step, honest, Run.init, Run.hashes]
  rfl

/-- A client that does not compare the check values returns a false key. -/
theorem noCheck_wrong [Nonempty D] {δ : V} (hδ : δ ≠ 0) (real) :
    Within (watch (serve' := serve 1) (next' := noCheck) F word δ) 0 0 1 ∧
      1 - 1 / Fintype.card V ≤ Pr fun ω => (result (watch (serve' := serve 1) (next' := noCheck) F word δ) real ω).2.wrong := by
  constructor
  · intro real
    rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
    obtain rfl : O = nil := funext fun x => x.elim
    have := (run_noCheck F word H₁ H₂ pw s σ real random coins δ).2
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  let Ω := (arena (serve 1) noCheck F word).Ω × (arena (serve 1) noCheck F word).Draw
  let p (ω : Ω) : V × W := (ω.2.2.2.1.1 - δ, word ω.2.1)
  obtain ⟨same, hs⟩ : ∃ q : Ω → Prop, q = fun ω => (ω.1.2.2 (p ω)).2 = (ω.1.2.2 (ω.2.2.2.1.1, word ω.2.1)).2 := ⟨_, rfl⟩
  have ne (ω : Ω) : (ω.2.2.2.1.1, word ω.2.1) ≠ p ω := fun e => hδ (sub_eq_self.1 (congrArg Prod.fst e).symm)
  have few := card_bad_le (fun ω : Ω => (ω.1.2.2 (p ω)).2)
    (fun ω v => ((ω.1.1, ω.1.2.1, Function.update ω.1.2.2 (p ω) ((ω.1.2.2 (p ω)).1, v)), ω.2)) univ same 1
    (fun _ _ _ => mem_univ _) (fun ω _ v => by simp [p]) (fun ω _ v => by simp [p])
    fun ω _ => card_le_one.2 fun v hv v' hv' => by
      have a := (mem_filter.1 hv).2
      have b := (mem_filter.1 hv').2
      simp only [hs, p, Function.update_self] at a b
      rw [Function.update_of_ne (ne ω)] at a b
      exact a.trans b.symm
  have : Pr same ≤ 1 / Fintype.card V := by
    rw [Pr_eq_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    simpa using few
  refine le_trans ?_ (Pr_mono (p := fun ω => ¬ same ω) ?_)
  · rw [Pr_not]
    linarith
  · rintro ⟨⟨O, H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩ e
    obtain rfl : O = nil := funext fun x => x.elim
    exact (run_noCheck F word H₁ H₂ pw s σ real random coins δ).1.2 (by simpa only [hs] using e)

end OneRound.Tickets
