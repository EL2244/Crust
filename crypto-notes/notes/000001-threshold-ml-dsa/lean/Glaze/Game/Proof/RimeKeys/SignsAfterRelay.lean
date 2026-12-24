import Glaze.Game.Statement.RimeKeysRuns
import Glaze.Game.Proof.Generated.SignsAfterRelay
/-! # What the honest network leaves: no session has run, and each party has loaded only the data that it was given -/
noncomputable section
namespace Glaze.Game.RimeKeys.After
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Generated.After (Goes)
variable {Γ : Setting} {tests : ℕ → Pair → Prop} {hides : Prop} {m : ℕ}

/-! ## One step -/
/-- The operations of key generation, and its inputs. -/
def Early₇ : Op₇ Γ → Prop | .load _ | .session .. => False | _ => True
def Before : Command (types₇ Γ) ⊕ In₇ Γ → Prop | .inl (.keygen ..) | .inr (.next _) => True | _ => False
/-- No call of the oracles of sessions, or of the coins. -/
def Apart : ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₇ Γ.ρ) ⊕ Ask₇ Γ → Prop | .inl (.inl _) | .inr (.coins ..) => False | _ => True
theorem goes_control (i) {x} (hx : Before x) (r) : Goes Early₇ (fun _ => True) (control₇ (Γ := Γ) hides i x r) := by
  have op {x : Op₇ Γ} (h : Early₇ x) : Goes Early₇ (fun _ => True) (op₇ x) := .call h
  have expand (t) : Goes Early₇ (fun _ => True) (expand (Γ := Γ) t) := (op (by exact True.intro)).seq fun _ => (op (by exact True.intro)).seq fun _ => trivial
  rcases x with x | x <;> cases x <;> try exact hx.elim
  · exact (op (by exact True.intro)).seq fun _ => trivial
  · cases r
    · trivial
    simp only [control₇, Option.elim_some, advance]
    repeat' first
      | exact True.intro | exact expand _ | exact op (by exact True.intro) | refine Goes.every fun _ => ?_
      | refine Goes.seq ?_ fun _ => ?_ | split
    rename_i o
    cases o <;> trivial
theorem goes_operate (test i run) {x} (hx : Early₇ x) (s) : Goes Apart (fun r => r.2.2.2 = s.2.2) (operate₇ (Γ := Γ) test hides i run x s) := by
  have ora (z : Ora₇ Γ.ρ) : Goes Apart (fun _ => True) (ora₇ z) := .call trivial
  have ask {x : Ask₇ Γ} (h : Apart (.inr x)) : Goes Apart (fun _ => True) (ask₇ x) := .call h
  cases x with
  | load | session => exact hx.elim
  | coin | «open» => rfl
  | keep => change Prod.snd (Prod.snd (Prod.snd (ite ..))) = _; split_ifs <;> rfl
  | ora => exact (ora _).all fun _ => rfl
  | sign | check => exact (ask (by exact True.intro)).all fun _ => rfl
  | toss => exact (Goes.sample _).seq fun _ => (ora _).all fun _ => rfl
  | hide =>
    refine (Goes.sample _).seq fun d => ?_
    cases piece test d
    exacts [rfl, (Goes.sample _).seq fun _ => (ora _).all fun _ => rfl]
theorem goes_link (bad i) {x} (hx : Apart x) (z) :
    Goes (·.isRight) (fun r => r.2.coins = z.coins) ((scheme₇ Γ tests hides).link bad i x z) := by
  rcases x with (x | x) | x
  · exact hx.elim
  · exact ⟨rfl, fun _ => rfl⟩
  cases x with
  | coins => exact hx.elim
  | sign | check => rfl
  | key salt l =>
    refine Goes.all (p := cell ..) ?_ fun _ => rfl
    unfold cell
    cases z.keys (salt, min i l, max i l)
    exacts [(Goes.sample _).all fun _ => trivial, trivial]
abbrev Loaded (Γ : Setting) := Data Γ.ρ × ℕ → Option (scheme₃ Γ).State
/-- Each loaded state is one for the data `y`. -/
def Just (y : Data Γ.ρ) (L : Loaded Γ) : Prop := ∀ z s, L z = some s → z.1 = y ∧ s.1.1.1 = y.k
theorem goes_early (i run) {x} (hx : Before x) (s : (scheme₇ Γ tests hides).State) (new : s.2.2 = fun _ => none) :
    Goes Apart (fun r => r.2.2.2 = fun _ => none) ((scheme₇ Γ tests hides).step i run x () s) :=
  ((goes_control i hx _).serve (I := fun u => u.2.2 = s.2.2)
    (fun _ u hx hu => (goes_operate _ i run hx u).mono fun _ e => e.trans hu) rfl).map fun _ e => e.2.trans new
theorem goes_last (i run y) (s : (scheme₇ Γ tests hides).State) (h : Just y s.2.2) :
    Goes Apart (fun r => Just y r.2.2.2) ((scheme₇ Γ tests hides).step i run (.inl (.other y)) () s) := by
  refine Goes.map (Goes.serve (ok := fun x => x = .load y ∨ ∃ l z, x = Op₇.check l z) (P := fun _ => True)
    (I := fun u : Secrets × Stored Γ => Just y u.2.2) ?_ ?_ (s := ((s.1 run).2, s.2)) h) fun _ e => e.2
  · refine Goes.seq (Goes.every fun l => ?_) fun _ => ?_
    · exact ⟨.inr ⟨_, _, rfl⟩, fun _ => trivial⟩
    split_ifs
    exacts [⟨.inl rfl, fun _ => trivial⟩, trivial]
  rintro _ u (rfl | ⟨_, _, rfl⟩) hu
  swap; · exact ⟨trivial, fun _ => hu⟩
  rw [operate₇]
  rcases (u.2.1 y).bind _ with _ | p
  · exact hu
  refine Goes.seq (Goes.every fun l => ?_) fun pair z s' (e : update u.2.2 _ _ z = _) => ?_
  · exact ⟨trivial, fun _ => trivial⟩
  rw [update_apply] at e
  split_ifs at e with c
  swap; · exact hu z s' e
  rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
  · exact c ▸ hu _ s' e
  · cases e; exact ⟨by rw [c], rfl⟩

/-! ## The run -/
/-- The state of a party, with the network or in the game. -/
def held (st : Held₇ Γ tests hides) (c : Config (scheme₇ Γ tests hides)) (i : Party Γ.ρ) : (scheme₇ Γ tests hides).State := (st i).getD (c.state i)
/-- The network holds the states of `C`, no session has run, and the run `m` has not begun. -/
structure Fresh (m : ℕ) (B : Loaded Γ → Prop) (C : Finset (Party Γ.ρ)) (st : Held₇ Γ tests hides) (c : Config (scheme₇ Γ tests hides)) : Prop where
  loaded : ∀ i, B (held st c i).2.2
  kept : ∀ i, st i = none ↔ i ∉ C
  coins : c.shared.coins = fun _ => {}
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ C
  log : ∀ i run x o n, .step i run x o n ∈ c.log.events → run ≠ m ∧ ∀ y z, x ≠ .inr (.session y z)
variable (M : Model (scheme₇ Γ tests hides)) {C : Finset (Party Γ.ρ)}
theorem goes_obey {α : Type} {P : α → Prop} (i) {p : Calls₇ Γ α} (h : Goes Apart P p) (c : Config (scheme₇ Γ tests hides)) :
    Goes (·.isRight) (fun r => (∀ a ∈ r.1, P a) ∧ r.2.log = c.log ∧ r.2.state = c.state ∧ r.2.shared.coins = c.shared.coins)
      ((Rounds.obey (S := scheme₇ Γ tests hides) i p).serve M.answer c) := by
  induction p generalizing c with
  | ret a => exact ⟨by rintro _ ⟨⟩; exact h, rfl, rfl, rfl⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) c
  | ask x k ih =>
    rcases x with (x | x) | x
    · exact h.1.elim
    · exact ⟨rfl, fun v => ih v (h.2 v) c⟩
    rw [Rounds.obey, Prog.ask_eq, serve_seq, serve_call, Model.answer]
    split_ifs
    · rw [bind_map_left]
      exact (goes_link _ i (x := .inr x) h.1 c.shared).bind fun r e => (ih r.1 (h.2 r.1) _).mono fun _ e' => ⟨e'.1, e'.2.1, e'.2.2.1, e'.2.2.2.trans e⟩
    · exact ⟨nofun, rfl, rfl, rfl⟩
variable {run : ℕ} (ne : run ≠ m) {x : Command (types₇ Γ) ⊕ In₇ Γ} (hx : ∀ y z, x ≠ .inr (.session y z)) {B : Loaded Γ → Prop}
  (step : ∀ i s, B s.2.2 → Goes Apart (fun r => B r.2.2.2) ((scheme₇ Γ tests hides).step i run x () s))
/-- The step of party `i` in a round. -/
def turn₇ (run : ℕ) (x : Command (types₇ Γ) ⊕ In₇ Γ) (u : (Party Γ.ρ → Said₇ Γ) × Held₇ Γ tests hides) (i : Party Γ.ρ) :
    Net Γ tests hides ((Party Γ.ρ → Said₇ Γ) × Held₇ Γ tests hides) := (u.2 i).elim
  ((fun r => (update u.1 i (r.elim .quiet (·.1)), u.2)) <$> call (Q := Move (scheme₇ Γ tests hides)) (.step i run x)) fun s =>
  (·.elim u fun r => (update u.1 i r.1.1, update u.2 i (some r.2))) <$> Rounds.obey i ((scheme₇ Γ tests hides).step i run x () s)
include ne hx step
theorem goes_turn (i) {u c} (h : Fresh m B C u.2 c) : Goes (·.isRight) (fun r => Fresh m B C r.1.2 r.2) ((turn₇ run x u i).serve M.answer c) := by
  have old := h.loaded i
  unfold turn₇
  rcases e : u.2 i with _ | s <;> simp only [held, e, Option.getD_none, Option.getD_some] at old
  · rw [Option.elim_none, serve_map, serve_call, Model.answer]
    split_ifs
    swap; · exact h
    rw [map_bind]
    refine (Goes.sample _).seq fun _ => ?_
    rw [map_bind]
    refine ((step i _ old).serve (I := fun z => z.coins = fun _ => {})
      (fun y z hy hz => (goes_link _ i hy z).mono fun _ e => e.trans hz) h.coins).bind ?_
    rintro ⟨⟨y, s⟩, z⟩ ⟨b, hz⟩
    refine ⟨fun j => ?_, h.kept, hz, fun j => by simpa [Log.Corrupt, Log.add] using h.corrupt j, fun _ _ _ _ _ m => ?_⟩
    · by_cases c : j = i
      · subst c; simpa [held, e] using b
      · simpa [held, c] using h.loaded j
    · rcases List.mem_cons.1 m with m | m
      · cases m; exact ⟨ne, hx⟩
      · exact h.log _ _ _ _ _ m
  · rw [Option.elim_some, serve_map]
    refine (goes_obey M i (step i s old) c).map ?_
    rintro ⟨_ | r, c'⟩ ⟨b, log, state, coins⟩ <;> dsimp only at log state coins
    · exact ⟨fun j => by simpa only [Option.elim_none, held, state] using h.loaded j, h.kept, coins.trans h.coins, log ▸ h.corrupt, log ▸ h.log⟩
    · refine ⟨fun j => ?_, fun j => ?_, coins.trans h.coins, log ▸ h.corrupt, log ▸ h.log⟩
      · by_cases c : j = i
        · subst c; simpa only [Option.elim_some, held, update_self, Option.getD_some] using b r rfl
        · simpa only [Option.elim_some, held, update_of_ne c, state] using h.loaded j
      · by_cases c : j = i
        · subst c; simpa [e] using h.kept j
        · simpa [c] using h.kept j
theorem goes_everyone {st c} (h : Fresh m B C st c) : Goes (·.isRight) (fun r => Fresh m B C r.1.2 r.2) ((everyone run x st).serve M.answer c) := by
  have loop (l : List (Party Γ.ρ)) (u c) (h : Fresh m B C u.2 c) :
      Goes (·.isRight) (fun r => Fresh m B C r.1.2 r.2) ((l.foldlM (turn₇ run x) u).serve M.answer c) := by
    induction l generalizing u c with
    | nil => exact h
    | cons i l ih =>
      rw [List.foldlM_cons, serve_seq]
      exact (goes_turn M ne hx step i h).bind fun r e => ih _ _ e
  exact loop _ (fun _ => .quiet, st) c h
omit ne hx step
theorem goes_relay {p st c} (h : Fresh (Nat.pair p (0 + 2)) (· = fun _ => none) C st c) :
    Goes (·.isRight) (fun r => Fresh (Nat.pair p (0 + 2)) (Just r.1.1) C r.1.2 r.2) ((relay p ((), st)).serve M.answer c) := by
  have early {x} (hx : Before x) {st c} (h : Fresh (Nat.pair p (0 + 2)) (· = fun _ => none) C st c) :=
    goes_everyone M (run := 0) (m := Nat.pair p (0 + 2)) (x := x) (fun e => nomatch (Nat.pair_eq_pair.1 (show Nat.pair 0 0 = Nat.pair p (0 + 2) from e)).2) (by rintro _ _ rfl; exact hx)
      (goes_early · 0 hx) h
  have steps (s) : Goes (·.isRight) (fun r => Fresh (Nat.pair p (0 + 2)) (· = fun _ => none) C r.1.2 r.2) ((relayed st s).serve M.answer c) := by
    induction s with
    | zero => exact early (by exact True.intro) h
    | succ s ih => rw [relayed, serve_seq]; exact ih.bind fun r e => early (by exact True.intro) e
  rw [relay, serve_seq]
  refine (steps 4).bind fun r e => ?_
  rw [serve_map]
  exact (goes_everyone M (m := Nat.pair p (0 + 2)) (run := Nat.pair p 1) (B := Just (signedData r.1.1)) (x := .inl (.other (signedData r.1.1))) (fun e => nomatch (Nat.pair_eq_pair.1 e).2) (fun _ _ => nofun)
    (goes_last · _ _) { e with loaded := fun i z s c => by rw [e.loaded i] at c; cases c }).map fun _ e => e

end Glaze.Game.RimeKeys.After
