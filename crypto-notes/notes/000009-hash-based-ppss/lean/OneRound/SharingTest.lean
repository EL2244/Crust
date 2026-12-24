import OneRound.SharingHit
import OneRound.Moves

/-! The simulation with uniform answers agrees with the game until the adversary hits the point of the set-up or tests
the password. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] [Fintype F] {π : Params Y Server F}
  [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key]
  {PRF : Key → Label π → Alg Y F} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ F}
  {typed : I → D → F} {star : Sets Server π.f₀}

local notation "𝔾" => game π V PRF M C word typed
local notation "𝕎" => World V Key M C D star

variable (PRF word typed) in
/-- The state of the simulation: with each client, the map from the password to what its user typed. -/
abbrev State := (𝔾).Run × (C → D → F)

variable (O : Oracle Y) (ω : World V Key M C D star)

noncomputable def note (s : State (V := V) (M := M) (C := C) PRF word typed) : (𝔾).Move → C → D → F
  | .advance c m => if ∃ S, s.1.client c = some (.fresh S) then Function.update s.2 c (typed m) else s.2
  | _ => s.2

variable (PRF word typed) in
noncomputable def World.sim (g : C → D → F) : (𝔾).Plain :=
  ω.plain PRF word typed O ω.CK (fun k req => ω.a req.ℓ k) (fun _ => 0) fun c _ => (g c ω.pw, g c = word)

noncomputable def World.step (s : State (V := V) (M := M) (C := C) PRF word typed) (x : (𝔾).Move) :
    x.Seen × State (V := V) (M := M) (C := C) PRF word typed :=
  (((ω.sim PRF word typed O s.2).step s.1 x).1, ((ω.sim PRF word typed O s.2).step s.1 x).2, note s x)

def fill (y : F) : Client π → Client π
  | .asked ℓ _ => .asked ℓ y
  | now => now

/-- The state of the game that belongs to a state of the simulation. -/
def lift (pw : D) (s : State (V := V) (M := M) (C := C) PRF word typed) : (𝔾).Run :=
  { s.1 with client c := (s.1.client c).map (fill (s.2 c pw)) }

variable (qS qH qU : ℕ) in
def Ok (s : (𝔾).Run) : Prop := s.Within qS qH qU ∧ Bound s.requests

/-- The log of requests after a move. -/
noncomputable def logged (s : (𝔾).Run) : (𝔾).Move → List (Server × Req π × Bool)
  | .request k n req =>
    if k ∈ M then s.requests
    else (k, req, decide (Passes O k (s.state k) (s.session k (.inl n)) req)) :: s.requests
  | _ => s.requests

theorem plain_requests (CK answer keep back) (s : (𝔾).Run) (x : (𝔾).Move) :
    ((ω.plain PRF word typed O CK answer keep back).step s x).2.requests = logged O s x := by
  cases x <;> simp only [Plain.step, logged, World.plain] <;> (try split) <;> (try split_ifs) <;> simp_all [Run.keep, Run.served, Run.moved]

theorem subset_logged (s : (𝔾).Run) (x : (𝔾).Move) : s.requests ⊆ logged O s x := by
  cases x <;> simp only [logged] <;> (try split_ifs) <;> simp

theorem lift_none {pw} {s : State (V := V) (M := M) (C := C) PRF word typed} {c} :
    (lift pw s).client c = none ↔ s.1.client c = none := Option.map_eq_none_iff

theorem plain_tests (H H' : (𝔾).Plain) (pw s) (x : (𝔾).Move) : (H'.step (lift pw s) x).2.tests = (H.step s.1 x).2.tests := by
  cases x with
  | advance c m =>
    rcases Plain.advance_cases s.1 c with h | ⟨now, h, w⟩
    · rw [H.advance_skip h, H'.advance_skip (s := lift pw s) (h.imp lift_none.2 id)]; rfl
    · rw [H.advance_go h w, H'.advance_go (s := lift pw s) (congrArg (Option.map _) h) w]; rfl
  | deliver c k =>
    rcases Plain.deliver_cases s.1 c k with h | ⟨req, h, h'⟩
    · rw [H.deliver_skip h, H'.deliver_skip (s := lift pw s) h]; rfl
    · rw [H.deliver_go h h', H'.deliver_go (s := lift pw s) h h']; rfl
  | request | start | reply => simp only [Plain.step]; split_ifs <;> rfl
  | _ => rfl

theorem lift_update (pw) (s : State (V := V) (M := M) (C := C) PRF word typed) (c) (now : Client π) (g : C → D → F)
    (h : ∀ c', c' ≠ c → g c' = s.2 c') : Function.update (lift pw s).client c (some (fill (g c pw) now)) =
      fun c' => (Function.update s.1.client c (some now) c').map (fill (g c' pw)) := by
  funext c'
  by_cases e : c' = c
  · subst e; simp
  · simp [e, lift, h c' e]

theorem step_lift (H f CK a)
    (s : State (V := V) (M := M) (C := C) PRF word typed) (hg : ∀ c, s.2 c = word ∨ ∀ pw, s.2 c pw ≠ word pw)
    (x : (𝔾).Move) (set : H (ω.s, word ω.pw) = ω.CK) (ask : ∀ p h, x = .query (.h₂ p) h → H p = ω.H p)
    (answer : ∀ k n req, x = .request k n req → k ∉ M → Passes O k (s.1.state k) (s.1.session k (.inl n)) req →
      ω.value PRF word O req.ℓ (f · req.ℓ) k req.x = ω.a req.ℓ k) :
    (World.real PRF word typed O { ω with H, f, CK, a }).step (lift ω.pw s) x =
      ((ω.step O s x).1, lift ω.pw (ω.step O s x).2) := by
  simp only [World.real, World.step, World.sim, set]
  cases x with
  | query y h =>
    cases y with
    | pub y => rfl
    | h₂ p => exact Prod.ext (ask p h rfl) rfl
    | prf => exact h.elim
  | request k n req =>
    by_cases hk : k ∈ M
    · rw [Plain.request_skip _ hk, Plain.request_skip _ hk]; rfl
    · rw [Plain.request_go _ hk, Plain.request_go _ hk]
      by_cases hp : Passes O k (s.1.state k) (s.1.session k (.inl n)) req
      · simp only [World.plain, lift, hp, ite_true, ← answer k n req rfl hk hp]; rfl
      · simp only [World.plain, lift, hp, ite_false]; rfl
  | start c S =>
    by_cases h : s.1.client c = none
    · rw [Plain.start_go _ h, Plain.start_go _ (lift_none.2 h)]
      exact congrArg (fun z => ((), { lift ω.pw s with client := z })) (lift_update ω.pw s c (.fresh S) s.2 fun _ _ => rfl)
    · rw [Plain.start_skip _ h, Plain.start_skip _ (mt lift_none.1 h)]; rfl
  | deliver c k =>
    rcases Plain.deliver_cases s.1 c k with h | ⟨req, h, h'⟩
    · rw [Plain.deliver_skip _ h, Plain.deliver_skip (s := lift ω.pw s) _ h]; rfl
    · rw [Plain.deliver_go _ h h', Plain.deliver_go (s := lift ω.pw s) _ h h']; rfl
  | reply c k rep =>
    by_cases h : k ∈ M ∧ s.1.inbox c k = none
    · rw [Plain.reply_go (s := s.1) _ h, Plain.reply_go (s := lift ω.pw s) _ h]; rfl
    · rw [Plain.reply_skip (s := s.1) _ h, Plain.reply_skip (s := lift ω.pw s) _ h]; rfl
  | refuse c k => rfl
  | advance c m =>
    have other (c') (e : c' ≠ c) : note s (.advance c m) c' = s.2 c' := by
      simp only [note]; split_ifs <;> simp [e]
    rcases Plain.advance_cases s.1 c with h | ⟨now, h, w⟩
    · rw [Plain.advance_skip _ h, Plain.advance_skip (s := lift ω.pw s) _ (h.imp lift_none.2 id)]
      refine congrArg (fun z => (_, { s.1 with client := z })) (funext fun c' => ?_)
      by_cases e : c' = c
      · subst e
        simp only [note]
        split_ifs with h
        · obtain ⟨S, h⟩ := h
          simp [h, fill]
        · rfl
      · simp only [other c' e]
    · rw [Plain.advance_go _ h w, Plain.advance_go (s := lift ω.pw s) _ (congrArg (Option.map _) h) w]
      cases now with
      | fresh S =>
        have := lift_update ω.pw s c (.asked (ω.requests O c S (typed m ω.pw)).1 0) _ other
        rw [show note s (.advance c m) c = typed m by simp [note, h]] at this
        exact Prod.ext rfl (Run.ext_client this)
      | asked ℓ y =>
        have : (s.2 c ω.pw = word ω.pw) = (s.2 c = word) :=
          propext ⟨fun e => (hg c).resolve_right fun h => h _ e, fun e => by rw [e]⟩
        have e (p : Prop) (i j) (a b : Option V) : @ite _ (s.2 c ω.pw = word ω.pw ∧ p) i a b = @ite _ (s.2 c = word ∧ p) j a b := by
          congr!
        simp only [fill, World.plain]
        rw [e]
        exact Prod.ext rfl (Run.ext_client (lift_update ω.pw s c .done _ other))
      | done =>
        exact Prod.ext rfl (Run.ext_client (lift_update ω.pw s c .done _ other))

/-- The query at the point of the set-up, or an answer that completes a label which tests the password. -/
def World.Bad (s : State (V := V) (M := M) (C := C) PRF word typed) (x : (𝔾).Move) : Prop :=
  (∃ h, x = .query (.h₂ (ω.s, word ω.pw)) h) ∨
    ∃ ℓ, ¬ Complete M s.1.requests ℓ ∧ Complete M (logged O s.1 x) ℓ ∧ tested M star (logged O s.1 x) ℓ = word ω.pw

structure World.Good (s : State (V := V) (M := M) (C := C) PRF word typed) : Prop where
  miss : Call.h₂ (ω.s, word ω.pw) ∉ s.1.asked
  untested : ∀ ℓ, Complete M s.1.requests ℓ → tested M star s.1.requests ℓ ≠ word ω.pw
  inside : ∀ ℓ, answered s.1.requests ℓ ⊆ ℓ.1.1 \ M
  bound : Bound s.1.requests

theorem step_requests (s : State (V := V) (M := M) (C := C) PRF word typed) (x : (𝔾).Move) :
    (ω.step O s x).2.1.requests = logged O s.1 x := plain_requests ..

theorem mem_logged {s : (𝔾).Run} {x : (𝔾).Move} {k req} (h : (k, req, true) ∈ logged O s x) : (k, req, true) ∈ s.requests ∨
    ∃ n, x = .request k n req ∧ k ∉ M ∧ Passes O k (s.state k) (s.session k (.inl n)) req := by
  cases x with
  | request k' n req' =>
    simp only [logged] at h
    split_ifs at h with hk
    · exact .inl h
    · rcases List.mem_cons.1 h with e | h
      · simp only [Prod.mk.injEq, true_eq_decide_iff] at e
        obtain ⟨rfl, rfl, e⟩ := e
        exact .inr ⟨n, rfl, hk, e⟩
      · exact .inl h
  | _ => exact .inl h

variable {qS qH qU : ℕ}

theorem World.Good.step {s : State (V := V) (M := M) (C := C) PRF word typed} (h : ω.Good s) {x : (𝔾).Move}
    (ok : Ok qS qH qU (ω.step O s x).2.1) (fine : ¬ ω.Bad O s x) : ω.Good (ω.step O s x).2 := by
  have b := ok.2
  rw [step_requests] at b
  refine ⟨fun hit => ?_, fun ℓ full => ?_, fun ℓ k hk => ?_, ok.2⟩
  · simp only [World.step, Plain.asked_step] at hit
    split at hit
    · rcases List.mem_cons.1 hit with rfl | hit
      exacts [fine (.inl ⟨_, rfl⟩), h.miss hit]
    · exact h.miss hit
  · rw [step_requests] at full ⊢
    by_cases old : Complete M s.1.requests ℓ
    · rw [old.tested (subset_logged O _ _) b]; exact h.untested ℓ old
    · exact fun e => fine (.inr ⟨ℓ, old, full, e⟩)
  · rw [step_requests] at hk
    obtain ⟨req, h1, rfl⟩ := (mem_filter.1 hk).2
    rcases mem_logged O h1 with h1 | ⟨n, -, hk, γ, e, h2, -⟩
    · exact h.inside _ (mem_filter.2 ⟨mem_univ _, req, h1, rfl⟩)
    · exact mem_sdiff.2 ⟨(h2.2.1 k).1 (by simp [e]), hk⟩

variable (PRF word) in
/-- The injection for one label. -/
noncomputable def World.shift (l : List (Server × Req π × Bool)) (ℓ : Label π) :=
  (exists_program (answered l ℓ) fun g k => ω.value PRF word O ℓ g k (opened l ℓ k)).choose

omit [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype C] [Fintype D] [Fintype F] in
theorem World.shift_spec (l : List (Server × Req π × Bool)) (ℓ : Label π) : Function.Injective (ω.shift PRF word O l ℓ) ∧
    ((∀ d : Server → F, ∃ ρ, ∀ g, ∀ k ∈ answered l ℓ, ω.value PRF word O ℓ (g + ρ) k (opened l ℓ k) =
      ω.value PRF word O ℓ g k (opened l ℓ k) + d k) →
    ∀ g a, ∀ k ∈ answered l ℓ, ω.value PRF word O ℓ (ω.shift PRF word O l ℓ (g, a)).1 k (opened l ℓ k) = a k) :=
  (exists_program (answered l ℓ) fun g k => ω.value PRF word O ℓ g k (opened l ℓ k)).choose_spec

variable (PRF word) in
/-- Puts the values of the simulation into the oracle and the functions of the game. -/
noncomputable def World.program (l : List (Server × Req π × Bool)) : 𝕎 :=
  { ω with H := Function.update ω.H (ω.s, word ω.pw) ω.CK
           f n ℓ := (ω.shift PRF word O l ℓ ((ω.f · ℓ), ω.a ℓ)).1 n
           CK := ω.H (ω.s, word ω.pw)
           a ℓ := (ω.shift PRF word O l ℓ ((ω.f · ℓ), ω.a ℓ)).2 }

omit [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype C] [Fintype D] [Fintype F] in
theorem program_injective (l) : Function.Injective fun ω : 𝕎 => ω.program PRF word O l := by
  intro ⟨H, f, pw, random, s, cs, cp, key, coins, CK, a⟩ ⟨H', f', pw', random', s', cs', cp', key', coins', CK', a'⟩ e
  simp only [World.program, World.mk.injEq] at e
  obtain ⟨e₁, e₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e₃, e₄⟩ := e
  have each (ℓ) : ((f · ℓ), a ℓ) = ((f' · ℓ), a' ℓ) :=
    (World.shift_spec O ⟨H, f, pw, random, s, cs, cp, key, coins, CK, a⟩ l ℓ).1
      (Prod.ext (funext fun n => congrFun (congrFun e₂ n) ℓ) (congrFun e₄ ℓ))
  obtain rfl : f = f' := funext fun n => funext fun ℓ => congrFun (Prod.mk.inj (each ℓ)).1 n
  obtain rfl : a = a' := funext fun ℓ => (Prod.mk.inj (each ℓ)).2
  obtain rfl : CK = CK' := by simpa using congrFun e₁ (s, word pw)
  obtain rfl : H = H' := funext fun p => by
    by_cases hp : p = (s, word pw)
    · rw [hp, e₃]
    · simpa [hp] using congrFun e₁ p
  rfl

omit [Fintype X] [∀ x, Fintype (Y x)] [Fintype Server] [Field F] [Fintype F] in
theorem honest_nonempty (high : 2 * π.f₀ < π.T) (hM : M ⊆ star.1) (S : Sets Server π.T) : (S.1 \ M).Nonempty := by
  have := le_card_sdiff M S.1
  have := card_le_card hM
  have := S.2
  have := star.2
  exact card_pos.1 (by omega)

theorem program_value (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (hM : M ⊆ star.1)
    {τ : State (V := V) (M := M) (C := C) PRF word typed} (h : ω.Good τ) {k req} (hk : (k, req, true) ∈ τ.1.requests) :
    ω.value PRF word O req.ℓ ((ω.program PRF word O τ.1.requests).f · req.ℓ) k req.x = ω.a req.ℓ k := by
  rw [← h.bound.opened hk]
  refine (ω.shift_spec O τ.1.requests req.ℓ).2 (fun d => ?_) _ _ k
    (mem_filter.2 ⟨mem_univ _, req, hk, rfl⟩)
  refine (exists_shift nonzero (h.inside req.ℓ) (honest_nonempty high hM _) (share π ω.cp (word ω.pw)) (opened τ.1.requests req.ℓ)
    (fun full => ?_) d).imp fun ρ hρ g k hk => hρ _ g _ k hk
  simp only [mul_sub, sum_sub_distrib, sum_weights high nonzero hM]
  exact sub_ne_zero.2 (h.untested _ full).symm

variable (A : (game π V PRF M C word typed).Adversary)

/-- The adversary with its inputs. -/
noncomputable def World.view (C₀ : V) := A ω.random fun k => ω.stored word C₀ k

variable (PRF typed) in
noncomputable def first : State (V := V) (M := M) (C := C) PRF word typed := (.init _, fun _ => word)

theorem couple (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (hM : M ⊆ star.1)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw)
    (never : ¬ (ω.view A ω.CK.1).Ever (ω.step O) (Ok qS qH qU ·.1) (ω.Bad O) (first PRF typed)) :
    let τ := ((ω.view A ω.CK.1).drive (ω.step O) (Ok qS qH qU ·.1) (first PRF typed)).2
    ω.Good τ ∧ ((ω.view A ω.CK.1).drive ((ω.program PRF word O τ.1.requests).real PRF word typed O).step (Ok qS qH qU)
      (.init _)).2 = lift ω.pw τ := by
  intro τ
  have good : ω.Good τ := Alg.drive_inv (fun s x h ok fine => h.step O ω ok fine) _ _
    ⟨by simp [first, Run.init], fun ℓ full => ?_, fun ℓ k => by simp [first, Run.init, answered],
      fun _ _ _ h => by simp [first, Run.init] at h⟩ never
  swap
  · obtain ⟨k, hk⟩ := honest_nonempty high hM ℓ.1
    simpa [first, Run.init, answered] using full hk
  refine ⟨good, (Alg.drive_rel (τ := τ) (Le := fun s t => s.1.requests ⊆ t.1.requests)
    (R := fun s s' => s' = lift ω.pw s ∧ ∀ c, s.2 c = word ∨ ∀ pw, s.2 c pw ≠ word pw) (fun _ => List.Subset.refl _)
    (fun _ _ _ => List.Subset.trans) (fun s x => by rw [step_requests]; exact subset_logged ..) ?_ ?_ _ _ _
    ⟨rfl, fun _ => .inl rfl⟩ never rfl).2.1⟩
  · rintro s _ x ⟨rfl, -⟩ no yes
    refine no ?_
    simp only [Ok, Run.Within, Run.answers, Run.hashes, World.real, World.step, World.sim, plain_requests,
      Plain.asked_step] at yes ⊢
    rw [plain_tests (ω.sim PRF word typed O s.2)] at yes
    exact yes
  · rintro s _ x ⟨rfl, hg⟩ ok fine le
    erw [step_lift O ω (ω.program PRF word O τ.1.requests).H (ω.program PRF word O τ.1.requests).f
      (ω.program PRF word O τ.1.requests).CK (ω.program PRF word O τ.1.requests).a s hg x (by simp [World.program])
      (fun p h e => Function.update_of_ne ?_ ..) fun k n req e hk hp => program_value O ω high nonzero hM good (le ?_)]
    · refine ⟨rfl, ok, rfl, fun c => ?_⟩
      cases x with
      | advance c' m =>
        simp only [World.step, note]
        split_ifs
        · by_cases e : c = c'
          · subst e; simpa using typo m
          · simpa [e] using hg c
        · exact hg c
      | _ => exact hg c
    · rintro rfl
      exact fine (.inl ⟨h, e⟩)
    · simp [step_requests, e, logged, hk, hp]

end OneRound.Sharing
