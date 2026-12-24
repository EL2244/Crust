import OneRound.SharingPins
import OneRound.SharingSteps4
import OneRound.Tickets

/-! Statements that pin down the named adversaries against the primitives: `Tickets.keys` in the proof of Theorem 1, and
`Sharing.keys`, `hider` and `binder` with the games of Steps 2 to 4 in the proof of Theorem 5(c). They fix outputs, plus
queries wherever a game depends on them; the theorems `queries_keys`, `queries_hider` and `queries_binder` bound the counts. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Pins

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server V Key C D I : Type} [Fintype Server]
  [Fintype V] [Fintype Key] [Nonempty Key] [Fintype C] [Fintype D] {M : Finset Server} (qS qH qU : ℕ)

/-! ### Two rounds -/

namespace Tickets
open OneRound.Tickets

variable {W : Type} {T L B : ℕ} [Fintype W] [AddCommGroup V] {F : Key → Input Server V T L → Alg Y V} {word : D ↪ W}
  {typed : I → D → W} (real : Bool) (O : Oracle Y) (f : ↥Mᶜ × Input Server V T L → V) (H : Hashes Server W V T L)
  (draw : (game B F M C word typed).Draw)

/-- The output is that of the game stopped at the three bounds, in which the second oracle stands for the PRF of each
honest server. All other calls are answered as in the game. -/
theorem keys_run (A) (Q : Oracle (Value Y Server W V Key T L))
    (honest : ∀ (k : ↥Mᶜ) key x, Q (.prf k key x) = f (k, x))
    (others : ∀ x, (∀ k key y, x = .prf k key y → k ∈ M) → Q x = oracle F (O, H) x) :
    (keys A qS qH qU real (H, draw)).run (O.both f) =
      ((Scheme.Game.play A (fun s => s.answers ≤ qS ∧ s.hashes ≤ qH ∧ s.tests ≤ qU) real draw).run Q).1 := by
  simp only [keys, Alg.run_map, Alg.run_sub]
  congr
  funext x
  cases x with
  | prf k key x =>
    by_cases h : k ∈ Mᶜ
    · simp [h, ← honest ⟨k, h⟩ key x]
    · rw [others _ fun _ _ _ e => by cases e; simpa using h]; simp [h, oracle]
  | _ => rw [others _ fun _ _ _ e => by cases e]; rfl

/-- A query to `H₂` passes if and only if `qH` allows it. -/
theorem keys_stops (p) : (keys (fun _ _ => .ask (.query (.h₂ p) trivial) fun _ => .ret true) qS qH qU real (H, draw)).run
    (O.both f) = true ↔ 1 ≤ qH := by
  by_cases h : 1 ≤ qH <;>
    simp [keys, Scheme.Game.play, Alg.drive, Scheme.Game.Parties.step, Scheme.Game.Run.Within, Scheme.Game.Run.answers,
      Scheme.Game.Run.hashes, Scheme.Game.Run.init, h]

end Tickets

/-! ### One round -/

namespace Sharing
open OneRound.Sharing

variable {F : Type} [Field F] [Fintype F] {π : Params Y Server F} {PRF : Key → Label π → Alg Y F} {word : D ↪ F}
  {typed : I → D → F} (A : (game π V PRF M C word typed).Adversary) (pw : D) (random : V) (s : F) (cs cp names)
  (coins : C → Poly F π.f₀ × (Server → π.Com.Rand))

local notation "𝔾" => game π V PRF M C word typed
local notation "draw" => ((pw, random, (s, cs, cp, names), coins) : Scheme.Game.Draw 𝔾)

section
variable {X' : Type} {Y' : X' → Type} (call : ∀ x, Alg Y' (Value π V Key x))
  (commit : C → ∀ S : Sets Server π.T, S.1 → F → Alg Y' π.Com.Γ) (O : Oracle Y') (key : V)
  (stored : Server → Stored π V Key) (c : C) (m : I) (S : Sets Server π.T)

local notation "H" => parties call commit draw key stored
local notation "o" => (fun x => Alg.run O (call x) : Oracle (Value π V Key))

/-- Queries go to `call`, and the adversary sees the random key in place of every key. -/
theorem parties_fields (k) : (H).ask = call ∧ (H).key = key ∧ (H).hide k = random := ⟨rfl, rfl, rfl⟩

/-- In a session of the adversary a server follows the protocol. -/
theorem parties_serve (k n count replied req) :
    ((H).serve k (.inl n) count replied req).run O = (serve π k (stored k) count replied req).run o := Alg.run_sub ..

/-- For an honest client a server makes no call and reads nothing of the request. It answers once, below the cap, with `C`
and no value. -/
theorem parties_serve_client (k count replied req) : let r := (H).serve k (.inr c) count replied req
    (replied = false → count < π.B → r = pure (some ((stored k).C, 0), count + 1, true)) ∧
      (replied = true ∨ π.B ≤ count → r = pure (none, count, true)) := by
  refine ⟨fun h h' => by simp [parties, h, h'], fun h => ?_⟩
  have : ¬ (replied = false ∧ count < π.B) := by rcases h with h | h <;> simp [h]
  simp [parties, this]

/-- Up to the value, this is the reply of the protocol to the request of a client that follows the protocol. -/
theorem parties_serve_agrees (k count replied pw' replies req req')
    (sent : ((next π (.fresh S) pw' (coins c) replies).run o).2.1 k = some req') :
    let r := ((H).serve k (.inr c) count replied req).run O
    let r' := (serve π k (stored k) count replied req').run o
    r.1.map Prod.fst = r'.1.map Prod.fst ∧ r.2 = r'.2 := by
  simp only [next_fresh, Option.ite_none_right_eq_some, Option.some.injEq] at sent
  obtain ⟨hk, rfl⟩ := sent
  by_cases h : replied = false ∧ count < π.B
  · simp [serve_cases, parties, h, hk, π.Com.complete, apply_ite Option.isSome]
  · rw [serve_cases, ite_eq_right fun g => h ⟨g.1, g.2.2.1⟩]
    simp [parties, h]

/-- Line 1: corrupt members get their shares, commitments and openings as in the protocol. The string for an honest member
comes from `commit`, and its request holds neither share nor opening. -/
theorem parties_fresh (replies) : let x := share π (coins c).1 (typed m pw)
    let made k := (π.Com.commit (π.ctx S k) (x k) ((coins c).2 k)).run fun x => o (.pub x)
    let ℓ : Label π := (S, fun k => if h : k ∈ S.1 then
      some (if k ∈ M then (made k).1 else (commit c S ⟨k, h⟩ (x k)).run O) else none)
    ((H).next c m (.fresh S) replies).run O = (.asked ℓ (typed m pw), fun k =>
      if k ∈ S.1 then some (if k ∈ M then ⟨ℓ, x k, (made k).2⟩ else ⟨ℓ, 0, default⟩) else none, none) := by
  simp only [parties, Alg.run_bind', Alg.run_each, Alg.run_pure, apply_dite (Alg.run O), Alg.run_ite, Alg.run_map,
    Alg.run_sub, pub, Alg.run_query]
  congr!
  all_goals split_ifs <;> simp
  all_goals (funext; split_ifs <;> simp)

/-- Line 4 as in Step 2: without refusals, the client returns the key if it has the password, each check value is the
stored one and the values of the corrupt members differ from those of line 3 by a total of 0. Otherwise it returns `⊥`. -/
theorem parties_asked (ℓ : Label π) (pw' replies) (C' : Server → V) (r' : Server → F)
    (h : ∀ k ∈ ℓ.1.1, replies k = some (C' k, r' k)) :
    let r k := (value π k (stored k) ℓ (share π (coins c).1 pw' k)).run o
    ((H).next c m (.asked ℓ pw') replies).run O = (.done, fun _ => none, some
      (if pw' = word pw ∧ (∀ k ∈ ℓ.1.1, C' k = (stored k).C) ∧ ∑ k ∈ ℓ.1.1 with k ∈ M, (r' k - r k) = 0
        then some key else none)) := by
  simp only [parties, Alg.run_bind', Alg.run_each, Alg.run_pure, Alg.run_ite, Alg.run_sub, sum_ite_mem, univ_inter,
    filter_mem_eq_inter, sum_sub_distrib, sub_eq_zero]
  congr! 6
  · exact forall₂_congr fun k hk => by simp [h k hk]
  · rw [sum_congr rfl fun k hk => by rw [h k (mem_inter.1 hk).1]]; rfl

/-- A refusal gives `⊥`, and a finished client does nothing. -/
theorem parties_refused (ℓ : Label π) (pw' replies) {k} (hk : k ∈ ℓ.1.1) (h : replies k = none) :
    ((H).next c m (.asked ℓ pw') replies).run O = (.done, fun _ => none, some none) ∧
      ((H).next c m .done replies).run O = (.done, fun _ => none, none) := by
  refine ⟨?_, rfl⟩
  simp only [parties, Alg.run_bind', Alg.run_pure]
  rw [ite_eq_right fun g => by simpa [h] using g.2.1 k hk]

/-- A client calls `commit` for the honest members only, on their shares, and computes line 3 for the corrupt members only. -/
theorem parties_queries (ℓ : Label π) (pw' replies p) : let x := share π (coins c).1 (typed m pw)
    (p ∈ ((H).next c m (.fresh S) replies).queried O ↔ ∃ k : S.1,
      if k.1 ∈ M then p ∈ ((pub π (π.Com.commit (π.ctx S k) (x k) ((coins c).2 k))).sub call).queried O
      else p ∈ (commit c S k (x k)).queried O) ∧
    (p ∈ ((H).next c m (.asked ℓ pw') replies).queried O ↔ ∃ k ∈ ℓ.1.1, k ∈ M ∧
      p ∈ ((value π k (stored k) ℓ (share π (coins c).1 pw' k)).sub call).queried O) := by
  simp only [parties, bind, Alg.queried_bind, pure, Alg.queried, union_empty, Alg.mem_queried_each, Subtype.exists]
  constructor <;> refine exists_congr fun k => ?_ <;> by_cases k ∈ M
  all_goals split_ifs <;> simp_all [Functor.map, Alg.queried_bind, Alg.queried]

/-- The adversary starts from the random key and the values that the set-up on the password gives to the corrupt servers.
It plays against these parties until a move would pass one of the three bounds. -/
theorem blind_run (set : (setup π (word pw) (s, cs, cp, names)).run o = (key, stored)) :
    (blind A qS qH qU call commit draw).run O = (((A random fun k => stored k).play (H).step
      (fun t => t.answers ≤ qS ∧ t.hashes ≤ qH ∧ t.tests ≤ qU) (.init _)).run O).2 := by
  simp only [blind, Alg.run_bind', Alg.run_sub, set, Alg.run_map]
  rfl

/-- The last state depends only on the values of the calls and commitments. -/
theorem blind_congr {X'' : Type} {Y'' : X'' → Type} {call' commit'} (O' : Oracle Y'') (d : Scheme.Game.Draw 𝔾)
    (h : ∀ x, (call x).run O = (call' x).run O') (h' : ∀ c S k x, (commit c S k x).run O = (commit' c S k x).run O') :
    (blind A qS qH qU call commit d).run O = (blind A qS qH qU call' commit' d).run O' := by
  simp only [run_blind, h, h']

end

/-- The event Hit of part (c): the adversary queried `H₂` at the secret and the password of the set-up. -/
theorem hit_iff (t) : hit draw t = true ↔ .h₂ (s, word pw) ∈ t.asked := decide_eq_true_iff

variable (star : Sets Server π.f₀)

omit [Fintype X] [∀ x, Fintype (Y x)] [Fintype Server] [Field F] [Fintype F] in
/-- Step 3 hides `κ_A` for one set, and `μ_ik` for two different honest servers. -/
theorem hidden_iff (B i k) :
    (Hidden M star (.inl B) ↔ B = star) ∧ (Hidden M star (.inr s(i, k)) ↔ i ≠ k ∧ i ∉ M ∧ k ∉ M) := by simp [Hidden]

omit [Fintype X] [∀ x, Fintype (Y x)] [Fintype Server] [Field F] [Fintype F] in
/-- No corrupt server holds a hidden key. -/
theorem hidden_unheld (hM : M ⊆ star.1) {k} (hk : k ∈ M) {n} (h : Hidden M star n) : ¬ Holds π k n := by
  obtain B | e := n
  · exact fun held => held (h ▸ hM hk)
  · exact fun held => h.2 k held.1 hk

variable (O : Oracle Y) (H₂ : F × F → V × V) (f : Subtype (Hidden M star) → Label π → F)

omit [Fintype X] [∀ x, Fintype (Y x)] [Fintype Server] [Fintype V] [Fintype Key] [Nonempty Key] [Field F] [Fintype F] in
/-- The functions `f` stand for the PRF under the hidden keys. All other calls are answered as in the game. -/
theorem ideal_values : (∀ (n : Subtype (Hidden M star)) key ℓ, (ideal PRF M star H₂ f (.prf n key ℓ)).run O = f n ℓ) ∧
    ∀ x, (∀ n key ℓ, x = .prf n key ℓ → ¬ Hidden M star n) → (ideal PRF M star H₂ f x).run O = oracle π PRF (O, H₂) x := by
  refine ⟨fun n _ _ => by simp [ideal, n.2], fun x h => ?_⟩
  cases x with
  | prf n key ℓ => simp [ideal, h n key ℓ rfl, oracle]
  | _ => rfl

/-- The last state of the game with the functions `f` and the strings `γ` for honest servers. -/
noncomputable def ended (γ : C → ∀ S : Sets Server π.T, S.1 → F → π.Com.Γ) (d : Scheme.Game.Draw 𝔾) : Scheme.Game.Run 𝔾 :=
  (blind A qS qH qU (ideal PRF M star H₂ f) (fun c S k x => .ret (γ c S k x)) d).run O

/-- One query to `H₂` is a hit if and only if it is at this point and `qH` allows it. -/
theorem hit_one (γ p) : hit draw (ended qS qH qU (fun _ _ => .ask (.query (.h₂ p) trivial) fun _ => .ret false) star O H₂ f γ
    draw) = true ↔ p = (s, word pw) ∧ 1 ≤ qH := by
  by_cases h : 1 ≤ qH <;>
    simp [hit, ended, blind, Alg.drive, Scheme.Game.Parties.step, Scheme.Game.Run.Within, Scheme.Game.Run.answers,
      Scheme.Game.Run.hashes, Scheme.Game.Run.init, h, eq_comm (a := p)]

local notation "com" => fun c S k x => Prod.fst (Alg.run O (π.Com.commit (π.ctx S k) x (Prod.snd (coins c) k)))

/-- Step 3: the second oracle answers for the hidden keys, and clients commit to their shares. -/
theorem keys_run : (keys A qS qH qU star (H₂, draw)).run (O.both fun p => f p.1 p.2) =
    hit draw (ended qS qH qU A star O H₂ f (fun c S k x => com c S k x) draw) := by
  refine (Alg.run_map ..).trans (congrArg _ (blind_congr _ _ _ _ _ _ _ _ _ (fun x => ?_) (by simp)))
  cases x with
  | prf n key ℓ => by_cases h : Hidden M star n <;> simp [ideal, h]
  | _ => rfl

/-- Step 4: the second oracle makes the commitment named `i`, from its context and share. Those in `J` are to 0, and the
others to the shares. -/
theorem hider_run (J i) (Z : π.Ctx × F → π.Com.Γ) (γ : C → ∀ S : Sets Server π.T, S.1 → F → π.Com.Γ)
    (h : ∀ c S k x, let name := (c, S.1.equivFinOfCardEq S.2 k)
      (name = i → γ c S k x = Z (π.ctx S k, x)) ∧ (name ≠ i → name ∈ J → γ c S k x = com c S k 0) ∧
        (name ≠ i → name ∉ J → γ c S k x = com c S k x)) :
    (hider A qS qH qU star J i (H₂, f, draw)).run (O.both Z) = hit draw (ended qS qH qU A star O H₂ f γ draw) := by
  refine (Alg.run_map ..).trans (congrArg _ (blind_congr _ _ _ _ _ _ _ _ _ (by simp) fun c S k x => ?_))
  obtain ⟨a, b, c⟩ := h c S k x
  simp only [Alg.run_ite]
  split_ifs <;> simp [*]

/-- The second oracle is asked for the commitment named `i` and for nothing else. -/
theorem hider_asks (J i) : ∃ commit, hider A qS qH qU star J i (H₂, f, draw) =
      hit draw <$> blind A qS qH qU (fun x => (ideal PRF M star H₂ f x).left) commit draw ∧
    ∀ c S k x, let name := (c, S.1.equivFinOfCardEq S.2 k)
      (name = i → commit c S k x = .inr (π.ctx S k, x)) ∧
        (name ≠ i → ∃ B : Alg Y (π.Com.Γ × π.Com.Opening), commit c S k x = Prod.fst <$> B.left) :=
  ⟨_, rfl, fun _ _ _ _ => ⟨fun h => ite_eq_left h, fun h => ⟨_, ite_eq_right h⟩⟩⟩

/-- The game of hiding gives later queries the answer to the first one. This changes nothing, as a client commits once. -/
theorem hider_once (J i) (Z : π.Ctx × F → π.Com.Γ) (r) :
    (hider A qS qH qU star J i r).once.run (O.both Z) = (hider A qS qH qU star J i r).run (O.both Z) := by
  rw [run_hider]
  simp only [hider, Alg.run_map, run_blind, Alg.run_left, Alg.run_ite, Alg.run_inr]
  rfl

/-- The game after Step 4, in which all these commitments are to 0. -/
theorem zero_run : (zero A qS qH qU star (H₂, f, draw)).run O =
    ended qS qH qU A star O H₂ f (fun c S k _ => com c S k 0) draw :=
  blind_congr _ _ _ _ _ _ _ _ _ (by simp) (by simp)

/-- The event Bind of Step 5, in the game after Step 4: two served requests to one server on one label with different
shares. The output holds their string, contexts, shares and openings, and there is none without the event. -/
theorem binder_run (r) : let t := (zero A qS qH qU star r).run O
    let Bind k (a b : Req π) := (k, a, true) ∈ t.requests ∧ (k, b, true) ∈ t.requests ∧ a.ℓ = b.ℓ ∧ a.x ≠ b.x
    let out := (binder A qS qH qU star r).run O
    ((∀ k a b, ¬ Bind k a b) → out = none) ∧ ((∃ k a b, Bind k a b) → ∃ k a b, Bind k a b ∧
      out = (a.ℓ.2 k).map fun γ => (γ, (π.ctx a.ℓ.1 k, a.x, a.ω), π.ctx a.ℓ.1 k, b.x, b.ω)) := by
  intro t Bind
  simp only [binder, Alg.run_bind', Alg.run_pure]
  refine ⟨fun no => dite_eq_right fun ⟨u, h⟩ => no u.1 u.2.1 u.2.2 h, fun ⟨k, a, b, h⟩ => ?_⟩
  have ex : ∃ u : Server × Req π × Req π, Bind u.1 u.2.1 u.2.2 := ⟨(k, a, b), h⟩
  refine ⟨_, _, _, ex.choose_spec, (dite_eq_left ex).trans ?_⟩
  simp only [ex.choose_spec.2.2.1]

/-- A served request has a string that opens to its share. -/
theorem zero_served (r) {k req} (h : (k, req, true) ∈ ((zero A qS qH qU star r).run O).requests) :
    ∃ γ, req.ℓ.2 k = some γ ∧ (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run O = true := by
  simp only [zero, blind, Alg.run_bind', Alg.run_map, Scheme.Game.Parties.run_play] at h
  revert k req
  refine Alg.drive_inv (Good := fun t : Scheme.Game.Run 𝔾 => ∀ {k req}, (k, req, true) ∈ t.requests →
      ∃ γ, req.ℓ.2 k = some γ ∧ (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run O = true)
    (fun t x old _ _ k req h => ?_) _ _ (fun h => absurd h List.not_mem_nil) (Alg.not_ever _ _)
  rw [Scheme.Game.Plain.requests_step] at h
  split at h
  · split_ifs at h
    · exact old h
    · refine (List.mem_cons.1 h).elim (fun e => ?_) old
      simp only [Prod.mk.injEq, Scheme.Game.Parties.plain, parties, Alg.run_sub, serve_cases] at e
      obtain ⟨rfl, rfl, e⟩ := e
      split_ifs at e with ok
      exacts [ok.2.2.2, nomatch e]
  · exact old h

/-- The adversary wins the game of binding exactly on this event. -/
theorem binder_wins (r) : let t := (zero A qS qH qU star r).run O
    (∃ γ c x ω c' x' ω', (binder A qS qH qU star r).run O = some (γ, (c, x, ω), c', x', ω') ∧ x ≠ x' ∧
      (π.Com.opens c γ x ω).run O = true ∧ (π.Com.opens c' γ x' ω').run O = true) ↔
    ∃ k a b, (k, a, true) ∈ t.requests ∧ (k, b, true) ∈ t.requests ∧ a.ℓ = b.ℓ ∧ a.x ≠ b.x := by
  obtain ⟨no, yes⟩ := binder_run qS qH qU A star O r
  refine ⟨fun ⟨_, _, _, _, _, _, _, e, _⟩ => by_contra fun h => ?_, fun h => ?_⟩
  · simp [no fun k a b g => h ⟨k, a, b, g⟩] at e
  · obtain ⟨k, a, b, ⟨ha, hb, e, ne⟩, out⟩ := yes h
    obtain ⟨γ, g, opens⟩ := zero_served qS qH qU A star O r ha
    obtain ⟨γ', g', opens'⟩ := zero_served qS qH qU A star O r hb
    obtain rfl : γ = γ' := Option.some.inj (g.symm.trans (e ▸ g'))
    exact ⟨γ, _, _, _, _, _, _, out.trans (by rw [g]; rfl), ne, opens, e ▸ opens'⟩

end Sharing

end OneRound.Pins
