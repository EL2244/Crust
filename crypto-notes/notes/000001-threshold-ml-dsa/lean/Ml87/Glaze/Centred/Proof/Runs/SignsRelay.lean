import Ml87.Glaze.Centred.Proof.Runs.SignsInside
-- A copy of `Glaze.Centred.Proof.Runs.SignsRelay` at the constants of ML-DSA-87.
/-! # What an honest key generation leaves: no session has run, and each stored key is the key of the record -/
noncomputable section
namespace Glaze.Game.Generated.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked only_sample
open Finset hiding image pi
open Gyre.Links (Primitives closed)
namespace Given
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {good : (x : Q) → R x → Prop} {ok' : Q' → Prop}
  {good' : (x : Q') → R' x → Prop} {P P' : α → Prop} {T : β → Prop} {p : Prog Q R α}
theorem mono (h : Given ok good P p) (h' : ∀ a, P a → P' a) : Given ok good P' p := id_map p ▸ h.bind h'
theorem next {f : α → Prog Q R β} (h : Given ok good (fun _ => True) p) (h' : ∀ a, Given ok good T (f a)) : Given ok good T (p >>= f) := h.bind fun a _ => h' a
theorem every {f : α → β} (h : Given ok good (fun _ => True) p) (h' : ∀ a, T (f a)) : Given ok good T (f <$> p) := h.bind fun a _ => h' a
theorem call {x : Q} (h : ok x) : Given ok good (fun _ => True) (call (R := R) x) := ⟨h, fun _ _ => trivial⟩
theorem told {x : Q} (h : ok x) : Given ok good (good x) (Common.call (R := R) x) := ⟨h, fun _ => id⟩
theorem sample (l : PMF α) : Given (R := R) ok good (fun _ => True) (sample l) := fun _ _ => trivial
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ k, Given ok good (P k) (f k)) :
    Given ok good (fun v => ∀ k, P k (v k)) (each n f) := by
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih => exact (h 0).bind fun a ha => (ih fun k => h k.succ).bind fun v hv => Fin.cases ha hv
theorem loop {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ k, Given ok good (fun _ => True) (f k)) : Given ok good (fun _ => True) (Common.each n f) :=
  (each h).mono fun _ _ => trivial
theorem across {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {P : ι → α → Prop} (h : ∀ k, Given ok good (P k) (f k)) :
    Given ok good (fun v => ∀ k, P k (v k)) (across f) := (each fun _ => h _).bind fun v hv k => by simpa using hv (Fintype.equivFin ι k)
theorem via {k : (x : Q) → Prog Q' R' (R x)} (h : Given ok good P p) (hk : ∀ x, ok x → Given ok' good' (good x) (k x)) : Given ok' good' P (p.via k) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact (hk x h.1).bind fun r hr => ih r (h.2 r hr)
/-- Tables that agree on the calls give one distribution. -/
theorem table {g g' : (x : Q) → R x} (h : Given ok (fun x v => v = g x) P p) (e : ∀ x, ok x → g' x = g x) : fixed g' p = fixed g p := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact Witness.bind_congr_support _ _ _ fun b hb => ih b (h b hb)
  | ask x f ih => exact (congrArg (fun v => fixed g' (f v)) (e x h.1)).trans (ih _ (h.2 _ rfl))
theorem results {g : (x : Q) → R x} (h : Given ok (fun x v => v = g x) P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw l f ih => exact fun a m => let ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b hb) a m
  | ask x f ih => exact ih _ (h.2 _ rfl)
end Given

variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} (g : Answers₅ Γ π) (P : Public → Residue → Prop)
/-! ## One step -/
/-- The operations of key generation, where each stored key meets `P`. -/
def Early₅ : Op₅ π Γ → Prop | .session .. => False | .store _ _ k u => P k u | _ => True
def opTold : (x : Op₅ π Γ) → x.Ans → Prop | .ora z, v => v = g (.inr z) | _, _ => True
/-- No call of the oracles of sessions, or of the coins. -/
def Apart : Hash₅ Γ π ⊕ Ask₅ Γ π → Prop | .inl (.inl _) | .inr (.coins ..) => False | _ => True
def askTold : (y : Hash₅ Γ π ⊕ Ask₅ Γ π) → Two (Hashes₅ Γ π) Ask₅.Ans y → Prop | .inl z, v => v = g z | _, _ => True
def lowApart : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π → Prop | .inl y => Apart y | _ => True
def lowTold : (y : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π) → Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans y → Prop | .inl y, v => askTold g y v | _, _ => True
/-- The own part of `u₀` is zero, and each stored key meets `P` with its `u₀`. -/
def Keeps (s : Secrets Γ.ρ × Stored D) : Prop := s.1.key.estimate ∅ = 0 ∧
  ∀ kid z, s.2 kid = some z → ∃ u, P z.1.1.1.1.1 u ∧ z.1.1.1.1.2.2.key.estimate ∅ = centredPair u
variable {g P}
theorem given_operate (i run x s) (hx : Early₅ P x) (h : Keeps P s) :
    Given lowApart (lowTold g) (fun r => opTold g x r.1 ∧ Keeps P r.2) (operate₅ (D := D) i test run x s) := by
  have ora (z : Ora₅ π Γ.ρ) : Given lowApart (lowTold g) (fun _ => True) (ora₅ (.inr z)) := .call trivial
  cases x with
  | session => exact hx.elim
  | coin | «open» | load => exact ⟨trivial, h⟩
  | ora => exact ⟨trivial, fun _ e => ⟨e, h⟩⟩
  | crypt | describe => exact ⟨trivial, fun _ _ => ⟨trivial, h⟩⟩
  | agree => exact (ora _).every fun _ => ⟨trivial, h⟩
  | toss => exact (Given.sample _).next fun _ => (ora _).every fun _ => ⟨trivial, rfl, h.2⟩
  | draw =>
    refine ((Given.across (P := fun _ _ => True) fun _ => ?_).mono fun _ _ => trivial).next fun _ =>
      (Given.across (P := fun G v => G = ∅ → v = 0) fun G => ?_).bind fun e he => ⟨trivial, he _ rfl, h.2⟩
    · split_ifs; exacts [trivial, (ora _).next fun _ => ora _]
    · split_ifs with c
      exacts [fun _ => rfl, (ora _).next fun _ => (ora _).every fun _ e => (c (.inl (e ▸ notMem_empty _))).elim]
  | commit =>
    refine (Given.sample _).next fun _ => (Given.loop fun _ => ?_).next fun _ => (Given.sample _).next fun _ => (ora _).every fun _ => ⟨trivial, h⟩
    split_ifs; exacts [trivial, ora _, trivial]
  | store r kid k u =>
    refine Given.next (.loop fun _ => ora _) fun _ => And.intro trivial ⟨rfl, fun x z e => ?_⟩
    by_cases c : x = kid
    · subst c; cases (update_self ..).symm.trans e
      exact ⟨u, hx, by simp [shift, h.1]⟩
    · exact h.2 x z ((update_of_ne c ..).symm.trans e)
variable (P) in
/-- The run meets `Q`, and the keys are kept. -/
def Fair₅ (Q : Run π Γ.ρ → Prop) (s : (scheme₅ π D test).State) : Prop := (∀ r, (s.2.1 0).1 = some r → Q r) ∧ Keeps P ((s.2.1 0).2, s.2.2.2)
theorem given_step {i x} {s : (scheme₅ π D test).State} {Q Q' : Run π Γ.ρ → Prop} {B : Said₅ π Γ → Prop} (h : Fair₅ P Q s)
    (ctl : Given (Early₅ P) (opTold g) (fun y => B y.1 ∧ ∀ r, y.2.1 = some r → Q' r) (control₅ i True True x (s.2.1 0).1 s.2.2.1)) :
    Given Apart (askTold g) (fun y => B y.1.1 ∧ Fair₅ P Q' y.2) ((scheme₅ π D test).step i 0 x () s) := by
  have shut {α : Type} (p : Prog Empty Gyre.Links.Nil α) : Given Apart (askTold g) (fun _ => True) (onOracles (closed p)) := by
    induction p with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x => exact x.elim
  refine Given.map (Given.mono (Given.via (ctl.serve (given_operate i 0) h.2) ?_) fun r e => ⟨e.1.1, ?_, ?_⟩)
  · rintro ((z | y) | y) ok
    exacts [⟨ok, fun _ => id⟩, ⟨ok, fun _ _ => trivial⟩, by cases y <;> first | exact shut _ | trivial]
  all_goals simp only [update_self]
  exacts [e.1.2, e.2]
section Rounds
variable {i : Party Γ.ρ} {r : Option (Run π Γ.ρ)} {f : Folder}
attribute [local irreducible] each
theorem elim {α β : Type} {o : Option α} {b : β} {k : α → Code₅ π Γ β} (h : ∀ a, Given (Early₅ P) (opTold g) (fun _ => True) (k a)) :
    Given (Early₅ P) (opTold g) (fun _ => True) (o.elim (pure b) k) := by cases o; exacts [trivial, h _]
theorem given_first : Given (Early₅ P) (opTold g) (fun y => (∀ d s, y.1 ≠ .two d s ∧ y.1 ≠ .three d s) ∧ ∀ r, y.2.1 = some r → r.round ≤ 2)
    (control₅ i True True (.inl (.keygen ⟨Γ.ρ.T, univ, 0⟩ 0)) r f) := by
  refine ⟨trivial, fun keys _ => ?_⟩
  change Given _ _ _ (ite ..)
  split_ifs
  swap; · exact ⟨by simp, nofun⟩
  refine Given.map (.next (.call trivial) fun _ => .next (.sample _) fun _ => .next (.loop fun _ => ?_) fun _ => ⟨by simp, fun _ e => by cases e; rfl⟩)
  split_ifs
  exacts [.next (.call trivial) fun _ => .next (.call trivial) fun _ => .next (.call trivial) fun _ => trivial, trivial]
theorem given_advance {x} {Q : Run π Γ.ρ → Prop} {T : Said₅ π Γ × Option (Run π Γ.ρ) × Folder → Prop} (hx : x matches .two .. | .three .. | .four .. | .five _) (h : ∀ a, r = some a → Q a)
    (stop : T (.quiet, none, f)) (go : ∀ a, Q a → Given (Early₅ P) (opTold g) T (advance i True True a f x)) :
    Given (Early₅ P) (opTold g) T (control₅ i True True (.inr x) r f) := by
  refine ⟨trivial, fun keys _ => ?_⟩
  cases x <;> cases hx <;> (cases r; exacts [stop, go _ (h _ rfl)])
theorem given_two {cms parcels} {a : Run π Γ.ρ} : Given (Early₅ P) (opTold g) (fun y => (∀ d s s', y.1 ≠ .one d s ∧ y.1 ≠ .three d s') ∧
    ∀ r, y.2.1 = some r → r.round ≤ 3 ∧ (r.round = 3 → r.sid = g (.inr (.view cms)))) (advance i True True a f (.two cms parcels)) := by
  simp only [advance]
  split_ifs
  swap; · exact ⟨by simp, nofun⟩
  refine .next (.loop fun _ => ?_) fun _ => ?_
  · split_ifs
    swap; · trivial
    refine .next (.call trivial) fun _ => .next (.call trivial) fun _ => ?_
    split_ifs; exacts [.every (.call trivial) fun _ => trivial, trivial]
  split_ifs
  swap; · exact ⟨by simp, nofun⟩
  refine .bind (.told trivial) fun _ e => .next (.loop fun _ => .call trivial) fun _ => .next (.loop fun j => ?_) fun _ => .next (.call trivial) fun _ =>
    ⟨by simp, fun _ m => by cases m; exact ⟨le_rfl, fun _ => e⟩⟩
  split_ifs
  swap; · trivial
  exact elim fun _ => .call trivial
theorem given_three {coins same sid} {a : Run π Γ.ρ} (h : a.round = 3 → a.sid = sid) : Given (Early₅ P) (opTold g) (fun y => True ∧
    ∀ r, y.2.1 = some r → r.round ≤ 4 ∧ (r.round = 4 → r.a = ((g (.inr (.toss sid coins))).1, g (.inr (.matrix (g (.inr (.toss sid coins))).1)))))
    (advance i True True a f (.three coins same)) := by
  simp only [advance]
  split_ifs with c
  swap; · exact ⟨trivial, nofun⟩
  refine .next (.loop fun _ => .call trivial) fun _ => .next (.loop fun j => ?_) fun _ => ?_
  · split_ifs
    swap; · trivial
    exact elim fun _ => .every (.call trivial) fun _ => trivial
  split_ifs
  swap; · exact ⟨trivial, nofun⟩
  refine .bind (.told trivial) fun t e => .bind (.told trivial) fun A e' => .next (.call trivial) fun _ => ?_
  split_ifs
  swap; · exact ⟨trivial, nofun⟩
  refine .next (.call trivial) fun _ => .next (.loop fun j => ?_) fun _ => ⟨trivial, fun _ m => ?_⟩
  · split_ifs; exacts [.call trivial, trivial]
  · cases m; cases e; cases e'; exact ⟨le_rfl, fun _ => by rw [← h c]⟩
theorem given_four {coms agree A} {a : Run π Γ.ρ} (h : a.round = 4 → a.a = A) : Given (Early₅ P) (opTold g)
    (fun y => True ∧ ∀ r, y.2.1 = some r → r.round = 5 → r.a = A) (advance i True True a f (.four coms agree)) := by
  simp only [advance]
  split_ifs with c
  swap; · exact ⟨trivial, nofun⟩
  refine .next (.loop fun j => ?_) fun _ => ?_
  · split_ifs; exacts [.call trivial, trivial]
  split_ifs
  exacts [.next (.call trivial) fun _ => ⟨trivial, fun _ m _ => by cases m; exact h c⟩, ⟨trivial, nofun⟩]
theorem given_five {ops A} {a : Run π Γ.ρ} (h : a.round = 5 → a.a = A) : Given (Early₅ fun k u => k.1 = A ∧ outcome A.2 ops = some (u, k.2)) (opTold g)
    (fun y => True ∧ ∀ r, y.2.1 = some r → True) (advance i True True a f (.five ops)) := by
  simp only [advance]
  split_ifs with c
  swap; · exact ⟨trivial, fun _ _ => trivial⟩
  refine .next (.loop fun j => .call trivial) fun _ => ?_
  split
  swap; · exact ⟨trivial, fun _ _ => trivial⟩
  rename_i e
  split_ifs at e
  exact .next (.call trivial) fun _ => .next (.call trivial) fun _ => .next (.call ⟨h c, h c ▸ e⟩) fun _ => .next (.call trivial) fun _ => ⟨trivial, fun _ _ => trivial⟩
theorem given_load {kid sigs} : Given (Early₅ P) (opTold g) (fun y => True ∧ ∀ r, y.2.1 = some r → True) (control₅ i True True (.inr (.load kid sigs)) r f) := by
  refine ⟨trivial, fun keys _ => ?_⟩
  change Given _ _ _ (Option.elim ..)
  cases f.stored kid
  · exact ⟨trivial, fun _ _ => trivial⟩
  refine .next (.loop fun _ => .call trivial) fun _ => ?_
  split_ifs
  exacts [.next (.call trivial) fun _ => ⟨trivial, fun _ _ => trivial⟩, ⟨trivial, fun _ _ => trivial⟩]
end Rounds

/-! ## The run -/
/-- The state of a party, with the network or in the game. -/
def held (st : Held₅ π D test True True) (c : Config (scheme₅ π D test)) (i : Party Γ.ρ) : (scheme₅ π D test).State := (st i).getD (c.state i)
/-- The network holds the states of `C`, and no session has run. -/
structure Fresh (C : Finset (Party Γ.ρ)) (st : Held₅ π D test True True) (c : Config (scheme₅ π D test)) : Prop where
  kept : ∀ i, st i = none ↔ i ∉ C
  coins : c.shared.coins = fun _ => {}
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ C
  log : ∀ i run x o n, .step i run x o n ∈ c.log.events → run = 0 ∧ ∀ y z, x ≠ .inr (.session y z)
variable (M : Model (scheme₅ π D test)) {C : Finset (Party Γ.ρ)}
theorem given_register (bad c) {x} (hx : Apart (.inr x)) (z : Register Γ π) :
    Given (·.isRight) (fun x v => v = g x) (fun r => r.2.coins = z.coins) (register bad c x z) := by
  cases x with
  | coins => exact hx.elim
  | describe => rfl
  | enrol => change Register.coins (ite ..) = _; split_ifs; exacts [rfl, by cases c <;> rfl]
theorem given_obey {α : Type} {T : α → Prop} (i) {p} (h : Given Apart (askTold g) T p) (c : Config (scheme₅ π D test)) :
    Given (·.isRight) (fun x v => v = g x) (fun r => (∀ a ∈ r.1, T a) ∧ r.2.log = c.log ∧ r.2.state = c.state ∧ r.2.shared.coins = c.shared.coins)
      ((Rounds.obey (S := scheme₅ π D test) i p).serve M.answer c) := by
  induction p generalizing c with
  | ret a => exact ⟨by rintro _ ⟨⟩; exact h, rfl, rfl, rfl⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) c
  | ask x k ih =>
    rcases x with (x | x) | x
    · exact h.1.elim
    · exact ⟨rfl, fun v e => ih v (h.2 v e) c⟩
    rw [Rounds.obey, Prog.ask_eq, serve_seq, serve_call, Model.answer]
    split_ifs
    · rw [bind_map_left]
      exact (given_register _ _ h.1 c.shared).bind fun r e => (ih r.1 (h.2 r.1 trivial) _).mono fun _ e' => ⟨e'.1, e'.2.1, e'.2.2.1, e'.2.2.2.trans e⟩
    · exact ⟨nofun, rfl, rfl, rfl⟩
variable {x : Party Γ.ρ → Command (types₅ Γ) ⊕ In₅ π Γ} (hx : ∀ i y z, x i ≠ .inr (.session y z)) {Z Z' : (scheme₅ π D test).State → Prop}
  {B : Said₅ π Γ → Prop} (quiet : B .quiet) (same : ∀ s, Z s → Z' s)
  (step : ∀ i s, Z s → Given Apart (askTold g) (fun r => B r.1.1 ∧ Z' r.2) ((scheme₅ π D test).step i 0 (x i) () s))
/-- The step of party `i` in a round. -/
def turn₅ (x : Party Γ.ρ → Command (types₅ Γ) ⊕ In₅ π Γ) (u : (Party Γ.ρ → Said₅ π Γ) × Held₅ π D test True True) (i : Party Γ.ρ) :
    Net π D test True True ((Party Γ.ρ → Said₅ π Γ) × Held₅ π D test True True) := (u.2 i).elim
  ((fun r => (update u.1 i (r.elim .quiet (·.1)), u.2)) <$> call (Q := Move (scheme₅ π D test)) (.step i 0 (x i))) fun s =>
  (·.elim u fun r => (update u.1 i r.1.1, update u.2 i (some r.2))) <$> Rounds.obey i ((scheme₅ π D test).step i 0 (x i) () s)
include hx quiet same step
theorem given_turn (i) {u c} (h : Fresh C u.2 c) (said : ∀ j, B (u.1 j)) (own : Z (held u.2 c i)) :
    Given (·.isRight) (fun x v => v = g x) (fun r => Fresh C r.1.2 r.2 ∧ (∀ j, B (r.1.1 j)) ∧ (∀ j ≠ i, held r.1.2 r.2 j = held u.2 c j) ∧ Z' (held r.1.2 r.2 i))
      ((turn₅ x u i).serve M.answer c) := by
  have put {o} (b : B o) (j) : B (update u.1 i o j) := by rw [update_apply]; split_ifs; exacts [b, said j]
  unfold turn₅
  rcases e : u.2 i with _ | s <;> simp only [held, e, Option.getD_none, Option.getD_some] at own
  · rw [Option.elim_none, serve_map, serve_call, Model.answer]
    split_ifs
    · rw [_root_.map_bind]
      refine (Given.sample _).next fun _ => ?_
      rw [_root_.map_bind]
      refine ((step i _ own).serve (I := fun z => z.coins = fun _ => {}) (fun y z hy hz => ?_) h.coins).bind ?_
      · rcases y with (y | y) | y
        exacts [hy.elim, ⟨rfl, fun _ e => ⟨e, hz⟩⟩, (given_register _ _ hy z).mono fun _ e => ⟨trivial, e.trans hz⟩]
      rintro ⟨⟨y, s⟩, z⟩ ⟨⟨b, new⟩, hz⟩
      refine ⟨⟨h.kept, hz, fun j => by simpa [Log.Corrupt, Log.add] using h.corrupt j, fun _ _ _ _ _ m => ?_⟩, put b, fun j ne => by simp [held, ne],
        by simpa only [held, e, Option.getD_none, update_self] using new⟩
      rcases List.mem_cons.1 m with m | m
      · cases m; exact ⟨rfl, hx i⟩
      · exact h.log _ _ _ _ _ m
    · exact ⟨h, put quiet, fun _ _ => rfl, by simpa only [held, e, Option.getD_none] using same _ own⟩
  · rw [Option.elim_some, serve_map]
    refine (given_obey M i (step i s own) c).bind ?_
    rintro ⟨_ | r, c'⟩ ⟨b, log, state, coins⟩ <;> dsimp only at log state coins
    · exact ⟨⟨h.kept, coins.trans h.coins, log ▸ h.corrupt, log ▸ h.log⟩, said, fun j _ => by simp only [held, state, Option.elim_none],
        by simpa only [Option.elim_none, held, e, Option.getD_some] using same _ own⟩
    · refine ⟨⟨fun j => ?_, coins.trans h.coins, log ▸ h.corrupt, log ▸ h.log⟩, put (b r rfl).1,
        fun j ne => by simp only [held, state, Option.elim_some, update_of_ne ne], by simpa only [Option.elim_some, held, update_self, Option.getD_some] using (b r rfl).2⟩
      by_cases c : j = i
      · subst c; simpa [e] using h.kept j
      · simpa [c] using h.kept j
theorem given_everyone {st c} (h : Fresh C st c ∧ ∀ i, Z (held st c i)) : Given (·.isRight) (fun x v => v = g x)
    (fun r => (∀ i, B (r.1.1 i)) ∧ Fresh C r.1.2 r.2 ∧ ∀ i, Z' (held r.1.2 r.2 i)) ((everyone x st).serve M.answer c) := by
  have loop (l : List (Party Γ.ρ)) (once : l.Nodup) (u c) (h : Fresh C u.2 c) (said : ∀ j, B (u.1 j)) (new : ∀ i ∈ l, Z (held u.2 c i))
      (old : ∀ i ∉ l, Z' (held u.2 c i)) : Given (·.isRight) (fun x v => v = g x)
        (fun r => (∀ i, B (r.1.1 i)) ∧ Fresh C r.1.2 r.2 ∧ ∀ i, Z' (held r.1.2 r.2 i)) ((l.foldlM (turn₅ x) u).serve M.answer c) := by
    induction l generalizing u c with
    | nil => exact ⟨said, h, fun i => old i List.not_mem_nil⟩
    | cons i l ih =>
      obtain ⟨hi, once⟩ := List.nodup_cons.1 once
      rw [List.foldlM_cons, serve_seq]
      refine (given_turn M hx quiet same step i h said (new i List.mem_cons_self)).bind fun r e => ih once _ _ e.1 e.2.1 (fun j hj => ?_) fun j hj => ?_
      · rw [e.2.2.1 j fun c => hi (c ▸ hj)]
        exact new j (List.mem_cons_of_mem _ hj)
      · by_cases c : j = i
        · exact c ▸ e.2.2.2
        · rw [e.2.2.1 j c]; exact old j (by simp [c, hj])
  exact loop _ (List.nodup_finRange _) (fun _ => .quiet, st) c h.1 (fun _ => quiet) (fun i _ => h.2 i) fun i hi => (hi (List.mem_finRange i)).elim
omit hx quiet same step
/-- **The relay.** Each stored key is the key of the record that the network forms. -/
theorem given_relay [Inhabited π.kem.CT] [Inhabited π.sig.Sig] {st c} (h : Fresh C st c) (new : ∀ i, Fair₅ (fun _ _ => False) (fun _ => False) (held st c i)) :
    Given (·.isRight) (fun x v => v = g x) (fun r => Fresh C r.1.2.2 r.2 ∧ ∀ i, Fair₅ (fun k u => k = ((r.1.1.1.rho, r.1.1.2.2), r.1.1.1.t) ∧ u = r.1.1.1.u)
      (fun _ => True) (held r.1.2.2 r.2 i)) ((relay ((), st)).serve M.answer c) := by
  have weak {P P' : Public → Residue → Prop} {Q Q' : Run π Γ.ρ → Prop} (a : ∀ k u, P k u → P' k u) (b : ∀ r, Q r → Q' r) (s : (scheme₅ π D test).State)
      (h : Fair₅ P Q s) : Fair₅ P' Q' s := ⟨fun r e => b r (h.1 r e), h.2.1, fun x z e => (h.2.2 x z e).imp fun _ m => ⟨a _ _ m.1, m.2⟩⟩
  have round {x : Party Γ.ρ → Command (types₅ Γ) ⊕ In₅ π Γ} (B : Said₅ π Γ → Prop) {P : Public → Residue → Prop} (P' : Public → Residue → Prop)
      {Q : Run π Γ.ρ → Prop} (Q' : Run π Γ.ρ → Prop)
      (hx : ∀ i y z, x i ≠ .inr (.session y z)) (quiet : B .quiet) (a : ∀ k u, P k u → P' k u)
      (b : ∀ r, Q r → Q' r) (ctl : ∀ i r f, (∀ a, r = some a → Q a) → Given (Early₅ P') (opTold g) (fun y => B y.1 ∧ ∀ r, y.2.1 = some r → Q' r)
        (control₅ i True True (x i) r f)) {st c} (h : Fresh C st c ∧ ∀ i, Fair₅ P Q (held st c i)) :=
    given_everyone (g := g) (Z := Fair₅ P Q) (Z' := Fair₅ P' Q') M hx quiet (weak a b) (fun i s m => given_step (weak a (fun _ => id) s m) (ctl i _ _ m.1)) h
  simp only [relay, relayed, recorded, LawfulMonad.bind_assoc, bind_map_left, serve_seq, serve_map, pure_bind, update_apply, Nat.reduceAdd,
    Nat.reduceEqDiff, if_true, if_false]
  refine Given.bind (round (fun o => ∀ d s, o ≠ .two d s ∧ o ≠ .three d s) _ (·.round ≤ 2) (fun _ _ _ e => by cases e) (by simp) (fun _ _ => id)
    (fun _ => False.elim) (fun _ _ _ _ => given_first) ⟨h, new⟩) fun y₀ ⟨b₀, e⟩ => ?_
  generalize hs : g (.inr (.view (firsts y₀.1.1))) = sid
  have cms : firsts y₀.1.1 = fun l => match y₀.1.1 l with | .one cm _ => cm | _ => 0 := funext fun l => by
    have := b₀ l; unfold firsts; generalize y₀.1.1 l = o at this ⊢; cases o <;> first | rfl | simp at this
  refine Given.bind (round (fun o => ∀ d s s', o ≠ .one d s ∧ o ≠ .three d s') _ (fun r => r.round ≤ 3 ∧ (r.round = 3 → r.sid = sid))
    (fun _ _ _ e => by cases e) (by simp) (fun _ _ => id) (fun _ m => ⟨m.trans (by omega), fun _ => by omega⟩)
    (fun _ _ _ m => given_advance rfl m ⟨by simp, nofun⟩ fun _ _ => hs ▸ cms ▸ given_two) e) fun y₁ ⟨b₁, e⟩ => ?_
  have coins : firsts y₁.1.1 = fun l => match y₁.1.1 l with | .two c _ => c | _ => 0 := funext fun l => by
    have := b₁ l; unfold firsts; generalize y₁.1.1 l = o at this ⊢; cases o <;> first | rfl | simp at this
  generalize ha : ((g (.inr (.toss sid (firsts y₁.1.1)))).1, g (.inr (.matrix (g (.inr (.toss sid (firsts y₁.1.1)))).1))) = a
  refine Given.bind (round (fun _ => True) _ (fun r => r.round ≤ 4 ∧ (r.round = 4 → r.a = a)) (fun _ _ _ e => by cases e) trivial (fun _ _ => id)
    (fun _ m => ⟨m.1.trans (by omega), fun _ => by omega⟩) (fun _ _ _ m => given_advance rfl m ⟨trivial, nofun⟩ fun _ m => ha ▸ coins ▸ given_three m.2) e)
    fun y₂ ⟨_, e⟩ => ?_
  refine Given.bind (round (fun _ => True) _ (fun r => r.round = 5 → r.a = a) (fun _ _ _ e => by cases e) trivial (fun _ _ => id) (fun _ m _ => by omega)
    (fun _ _ _ m => given_advance rfl m ⟨trivial, nofun⟩ fun _ m => given_four m.2) e) fun y₃ ⟨_, e⟩ => ?_
  refine Given.bind (round (fun _ => True) (fun k u => k.1 = a ∧ outcome a.2 (fun l => match y₃.1.1 l with | .four op => op | _ => 0) = some (u, k.2))
    (fun _ => True) (fun _ _ _ e => by cases e) trivial (fun _ _ => False.elim) (fun _ _ => trivial)
    (fun _ _ _ m => given_advance rfl m ⟨trivial, fun _ _ => trivial⟩ fun _ => given_five) e) fun y₄ ⟨_, e⟩ => ?_
  have ora (z : Ora₅ π Γ.ρ) (c) : Given (·.isRight) (fun x v => v = g x) (· = (g (.inr z), c))
      ((call (Q := Move (scheme₅ π D test)) (.oracle (.inr z))).serve M.answer c) := ⟨rfl, fun _ e => e ▸ rfl⟩
  iterate 5
    refine Given.bind (ora _ _) ?_
    rintro _ rfl
  subst hs ha
  refine Given.bind (round (fun _ => True) _ (fun _ => True) (fun _ _ _ e => by cases e) trivial (fun _ _ => id) (fun _ => id) (fun _ _ _ _ => given_load) e)
    fun y ⟨_, e⟩ => ⟨e.1, fun i => weak ?_ (fun _ => id) _ (e.2 i)⟩
  rintro ⟨a, t⟩ u ⟨rfl, m⟩
  have := congrArg (·.getD 0) m
  exact ⟨congrArg _ (congrArg (·.2) this).symm, (congrArg (·.1) this).symm⟩

end Glaze.Game.Generated.Signing
