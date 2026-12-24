import Ml87.Glaze.Game.Statement.GeneratedRuns
import Ml87.Glaze.Common.Tools.Law
-- A copy of `Glaze.Game.Proof.Generated.SignsAfterRelay` at the constants of ML-DSA-87.
/-! # What an honest key generation leaves: no session has run, and each party holds just the key that it announced -/
noncomputable section
namespace Glaze.Game.Generated.After
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-! ## Calls and results along all paths -/
section Goes
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each call meets `ok`, and each result meets `P`. -/
def Goes (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Goes ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Goes ok P (k r)
namespace Goes
variable {ok : Q → Prop} {ok' : Q' → Prop} {P P' : α → Prop} {T : β → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : Goes ok P p) (h' : ∀ a, P a → Goes ok T (f a)) : Goes ok T (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem seq {f : α → Prog Q R β} (h : Goes ok (fun _ => True) p) (h' : ∀ a, Goes ok T (f a)) : Goes ok T (p >>= f) := h.bind fun a _ => h' a
theorem map {f : α → β} (h : Goes ok P p) (h' : ∀ a, P a → T (f a)) : Goes ok T (f <$> p) := h.bind h'
theorem all {f : α → β} (h : Goes ok (fun _ => True) p) (h' : ∀ a, T (f a)) : Goes ok T (f <$> p) := h.map fun a _ => h' a
theorem mono (h : Goes ok P p) (h' : ∀ a, P a → P' a) : Goes ok P' p := id_map p ▸ h.map h'
theorem call {x : Q} (h : ok x) : Goes ok (fun _ => True) (call (R := R) x) := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF α) : Goes (R := R) ok (fun _ => True) (sample l) := fun _ _ => trivial
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ k, Goes ok (P k) (f k)) :
    Goes ok (fun v => ∀ k, P k (v k)) (each n f) := by
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih => exact (h 0).bind fun a ha => (ih fun k => h k.succ).bind fun v hv => Fin.cases ha hv
theorem every {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ k, Goes ok (fun _ => True) (f k)) : Goes ok (fun _ => True) (Common.each n f) :=
  (each h).mono fun _ _ => trivial
theorem across {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {P : ι → α → Prop} (h : ∀ k, Goes ok (P k) (f k)) :
    Goes ok (fun v => ∀ k, P k (v k)) (across f) :=
  (each fun _ => h _).map fun v hv k => by simpa using hv (Fintype.equivFin ι k)
theorem whole {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (h : ∀ k, Goes ok (fun _ => True) (f k)) : Goes ok (fun _ => True) (Generated.across f) :=
  (across h).mono fun _ _ => trivial
theorem serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (h : Goes ok P p)
    (hk : ∀ x s, ok x → I s → Goes ok' (fun r => I r.2) (k x s)) {s} (hs : I s) : Goes ok' (fun r => P r.1 ∧ I r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw l f ih => exact fun b hb => ih b (h b hb) hs
  | ask x f ih => exact (hk x s h.1 hs).bind fun r hr => ih r.1 (h.2 r.1) hr
theorem support (h : Goes ok P p) (g : (x : Q) → σ → PMF (R x × σ)) (s) : ∀ r ∈ (lawWith g p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => exact fun r hr => mem_lawWith_pure.1 hr ▸ h
  | draw l f ih => exact fun r hr => let ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; ih b (h b hb) s r hr
  | ask x f ih => exact fun r hr => let ⟨b, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; ih b.1 (h.2 b.1) b.2 r hr
/-- A program with no calls has one distribution under random oracles and under each table. -/
theorem closed (h : Goes (fun _ => False) P p) (ν : (x : Q) → PMF (R x)) (T) (g : (x : Q) → R x) : lazy ν p T = fixed g p := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact bind_congr_support l fun b hb => ih b (h b hb)
  | ask x f ih => exact h.1.elim
end Goes
end Goes

variable {Γ : Setting} {test : ℕ → Pair → Prop} {binds : Prop} {R₀ Qa Qs Qr : ℕ}
/-! ## One step -/
/-- The operations of steps 1 to 8. -/
def Early₅ : Op₅ Γ → Prop | .load _ | .session .. => False | _ => True
/-- The inputs of steps 1 to 8. -/
def Before : Command (types₅ Γ) ⊕ In₅ Γ → Prop | .inl (.keygen ..) | .inr (.next _) | .inr (.seal _) => True | _ => False
/-- No call of the oracles of sessions, or of the coins. -/
def Apart : ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Prop | .inl (.inl _) | .inr (.coins ..) => False | _ => True
theorem goes_control (i) {x} (hx : Before x) (r) : Goes Early₅ (fun _ => True) (control₅ (Γ := Γ) binds i x r) := by
  have op {x : Op₅ Γ} (h : Early₅ x) : Goes Early₅ (fun _ => True) (op₅ x) := .call h
  have post (t b) : Goes Early₅ (fun _ => True) (post (Γ := Γ) t b) := (op (by exact True.intro)).seq fun _ => trivial
  have expand (t) : Goes Early₅ (fun _ => True) (expand (Γ := Γ) t) := (op (by exact True.intro)).seq fun _ => (op (by exact True.intro)).seq fun _ => trivial
  rcases x with x | x <;> cases x <;> try exact hx.elim
  · exact (op (by exact True.intro)).seq fun _ => post ..
  · cases r
    · trivial
    simp only [control₅, Option.elim_some, advance]
    repeat' first
      | exact True.intro | exact post .. | exact expand _ | exact op (by exact True.intro) | refine Goes.every fun _ => ?_
      | refine Goes.seq ?_ fun _ => ?_ | split
    rename_i o
    cases o
    exacts [trivial, post ..]
  · simp only [control₅]
    cases r.filter (·.dealt)
    exacts [trivial, post ..]
theorem goes_operate (i run) {x} (hx : Early₅ x) (s) : Goes Apart (fun r => r.2.2 = s.2 ∧ (s.1.key.estimate ∅ = 0 → r.2.1.key.estimate ∅ = 0))
    (operate₅ (Γ := Γ) test i run x s) := by
  have ora (z : Ora₅ Γ.ρ) : Goes Apart (fun _ => True) (ora₅ z) := .call trivial
  have ask {x : Ask₅ Γ} (h : Apart (.inr x)) : Goes Apart (fun _ => True) (ask₅ x) := .call h
  have elim {α} {o : Option B32} {a : α} {f : B32 → Calls₅ Γ α} (h : ∀ x, Goes Apart (fun _ => True) (f x)) :
      Goes Apart (fun _ => True) (o.elim (pure a) f) := by cases o; exacts [trivial, h _]
  cases x with
  | load | session => exact hx.elim
  | coin | «open» | test => exact ⟨rfl, id⟩
  | ora => exact (ora _).all fun _ => ⟨rfl, id⟩
  | sign | check => exact (ask (by exact True.intro)).all fun _ => ⟨rfl, id⟩
  | toss => exact (Goes.sample _).seq fun _ => (ora _).all fun _ => ⟨rfl, fun _ => rfl⟩
  | deal =>
    refine (Goes.sample _).seq fun _ => (Goes.whole fun _ => ?_).seq fun _ => ⟨rfl, id⟩
    dsimp only; split_ifs; exacts [ask (by exact True.intro), trivial]
  | digests =>
    refine (Goes.whole fun _ => ?_).seq fun _ => ?_
    · split_ifs; exacts [trivial, ask (by exact True.intro)]
    · split_ifs
      · refine Goes.all (Goes.whole fun _ => elim fun _ => ?_) fun _ => ⟨rfl, id⟩
        exact ora _
      · exact ⟨rfl, id⟩
  | commit =>
    refine Goes.seq (Goes.whole fun _ => elim fun _ => ?_) fun _ => Goes.bind (Goes.across (P := fun G v => G = ∅ → v = 0) fun G => ?_) fun e he =>
      Goes.seq (Goes.every fun _ => ?_) fun _ => Goes.seq (Goes.sample _) fun _ => Goes.seq (Goes.every fun _ => ?_) fun _ =>
        Goes.seq (Goes.sample _) fun _ => Goes.all ?_ fun _ => ⟨rfl, fun _ => he _ rfl⟩
    · exact ora _
    · split_ifs with c
      · exact fun _ => rfl
      · exact (ora _).seq fun _ => (ora _).all fun _ e => (c (.inl (e ▸ notMem_empty _))).elim
    · exact ora _
    · split_ifs; exacts [ask (by exact True.intro), trivial]
    · exact ora _
theorem goes_link (bad i) {x} (hx : Apart x) (z) :
    Goes (·.isRight) (fun r => r.2.coins = z.coins) ((scheme₅ Γ test binds).link bad i x z) := by
  rcases x with (x | x) | x
  · exact hx.elim
  · exact ⟨rfl, fun _ => rfl⟩
  cases x with
  | coins => exact hx.elim
  | sign | check | read => rfl
  | send => change Board.coins (ite ..) = _; split_ifs <;> rfl
  | mask v l =>
    refine Goes.all (p := cell ..) ?_ fun _ => rfl
    unfold cell
    cases z.masks (v, min i l, max i l)
    exacts [(Goes.sample _).all fun _ => trivial, trivial]
/-- The own part of `u₀` is zero in all runs. -/
def Zero₀ (s : (scheme₅ Γ test binds).State) : Prop := ∀ r, (s.1 r).2.key.estimate ∅ = 0
/-- Each key that the party holds is the one that it announced, with its `t` and `u₀`. -/
def Announced (o : Said₅ Γ) (L : Loaded Γ) : Prop :=
  ∀ x s, L x = some s → o = .loaded x ∧ s.1.1.1 = x.k ∧ s.1.1.2.2.key.estimate ∅ = centredPair x.u
theorem Zero₀.put {s : (scheme₅ Γ test binds).State} (h : Zero₀ s) (run r) {v : Secrets Γ.ρ} (hv : v.key.estimate ∅ = 0) (L) :
    Zero₀ (test := test) (binds := binds) (update s.1 run (r, v), L) := fun n => by
  dsimp only
  rw [update_apply]
  split_ifs
  exacts [hv, h n]
theorem goes_early (i run) {x} (hx : Before x) (s : (scheme₅ Γ test binds).State) (h : Zero₀ s) (new : s.2 = fun _ => none) :
    Goes Apart (fun r => Zero₀ r.2 ∧ r.2.2 = fun _ => none) ((scheme₅ Γ test binds).step i run x () s) :=
  ((goes_control i hx _).serve (I := fun u => u.2 = s.2 ∧ u.1.key.estimate ∅ = 0)
    (fun _ u hx hu => (goes_operate i run hx u).mono fun _ e => ⟨e.1.trans hu.1, e.2 hu.2⟩) ⟨rfl, h run⟩).map
    fun _ e => ⟨h.put _ _ e.2.2 _, e.2.1.trans new⟩
theorem goes_last (i run) (s : (scheme₅ Γ test binds).State) (h : Zero₀ s) (new : s.2 = fun _ => none) :
    Goes Apart (fun r => Zero₀ r.2 ∧ Announced r.1.1 r.2.2) ((scheme₅ Γ test binds).step i run (.inr .last) () s) := by
  refine Goes.map (P := fun r => r.2.1.key.estimate ∅ = 0 ∧ Announced r.1.1 r.2.2) ?_ fun _ e => ⟨h.put _ _ e.1 _, e.2⟩
  have none' (o) : Announced o s.2 := fun x _ e => by rw [new] at e; cases e
  simp only [control₅]
  rcases (s.1 run).1.bind (·.ident) with _ | x
  · exact ⟨h run, none' _⟩
  rw [Option.elim_some, serve_seq]
  refine Goes.bind (Goes.serve (ok := fun x => ∃ l y, x = Op₅.check l y) (P := fun _ => True) (I := (· = ((s.1 run).2, s.2)))
    (Goes.every fun l => ?_) ?_ rfl) ?_
  · exact ⟨⟨_, _, rfl⟩, fun _ => trivial⟩
  · rintro _ _ ⟨_, _, rfl⟩ rfl
    exact ⟨trivial, fun _ => rfl⟩
  rintro ⟨ok, _⟩ ⟨-, rfl⟩
  dsimp only
  split_ifs
  · refine ⟨h run, fun x' s' (e : update s.2 x _ x' = _) => ?_⟩
    rw [update_apply, new] at e
    split_ifs at e with c
    cases c; cases e
    exact ⟨rfl, rfl, by simp [shift, h run]⟩
  · exact ⟨h run, none' _⟩

/-! ## The run -/
/-- The state of a party, with the network or in the game. -/
def held (st : Held₅ Γ test binds) (c : Config (scheme₅ Γ test binds)) (i : Party Γ.ρ) : (scheme₅ Γ test binds).State := (st i).getD (c.state i)
/-- The network holds the states of `C`, and no session has run. -/
structure Fresh (C : Finset (Party Γ.ρ)) (st : Held₅ Γ test binds) (c : Config (scheme₅ Γ test binds)) : Prop where
  zero : ∀ i, Zero₀ (held st c i)
  kept : ∀ i, st i = none ↔ i ∉ C
  coins : c.shared.coins = fun _ => {}
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ C
  log : ∀ i run x o n, .step i run x o n ∈ c.log.events → run = 0 ∧ ∀ y z, x ≠ .inr (.session y z)
variable (M : Model (scheme₅ Γ test binds)) {C : Finset (Party Γ.ρ)}
theorem goes_obey {α : Type} {P : α → Prop} (i) {p : Calls₅ Γ α} (h : Goes Apart P p) (c : Config (scheme₅ Γ test binds)) :
    Goes (·.isRight) (fun r => (∀ a ∈ r.1, P a) ∧ r.2.log = c.log ∧ r.2.state = c.state ∧ r.2.shared.coins = c.shared.coins)
      ((Rounds.obey (S := scheme₅ Γ test binds) i p).serve M.answer c) := by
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
variable {x : Command (types₅ Γ) ⊕ In₅ Γ} (hx : ∀ y z, x ≠ .inr (.session y z)) {B : Said₅ Γ → Loaded Γ → Prop} (quiet : ∀ o, B o fun _ => none)
  (step : ∀ i s, Zero₀ s → (s.2 = fun _ => none) → Goes Apart (fun r => Zero₀ r.2 ∧ B r.1.1 r.2.2) ((scheme₅ Γ test binds).step i 0 x () s))
/-- The step of party `i` in a round. -/
def turn₅ (x : Command (types₅ Γ) ⊕ In₅ Γ) (u : (Party Γ.ρ → Said₅ Γ) × Held₅ Γ test binds) (i : Party Γ.ρ) :
    Net Γ test binds ((Party Γ.ρ → Said₅ Γ) × Held₅ Γ test binds) := (u.2 i).elim
  ((fun r => (update u.1 i (r.elim .quiet (·.1)), u.2)) <$> call (Q := Move (scheme₅ Γ test binds)) (.step i 0 x)) fun s =>
  (·.elim u fun r => (update u.1 i r.1.1, update u.2 i (some r.2))) <$> Rounds.obey i ((scheme₅ Γ test binds).step i 0 x () s)
include hx quiet step
theorem goes_turn (i) {u c} (h : Fresh C u.2 c) (new : (held u.2 c i).2 = fun _ => none) :
    Goes (·.isRight) (fun r => Fresh C r.1.2 r.2 ∧ (∀ j ≠ i, r.1.1 j = u.1 j ∧ held r.1.2 r.2 j = held u.2 c j) ∧ B (r.1.1 i) (held r.1.2 r.2 i).2)
      ((turn₅ x u i).serve M.answer c) := by
  have zero := h.zero i
  unfold turn₅
  rcases e : u.2 i with _ | s <;> simp only [held, e, Option.getD_none, Option.getD_some] at new zero
  · rw [Option.elim_none, serve_map, serve_call, Model.answer]
    split_ifs
    · rw [map_bind]
      refine (Goes.sample _).seq fun _ => ?_
      rw [map_bind]
      refine ((step i _ zero new).serve (I := fun z => z.coins = fun _ => {})
        (fun y z hy hz => (goes_link _ i hy z).mono fun _ e => e.trans hz) h.coins).bind ?_
      rintro ⟨⟨y, s⟩, z⟩ ⟨⟨zero', b⟩, hz⟩
      have other (j) (ne : j ≠ i) : held u.2 ⟨c.log.add (.step i 0 x y.1 y.2), update c.state i s, z⟩ j = held u.2 c j := by simp [held, ne]
      have own : held u.2 ⟨c.log.add (.step i 0 x y.1 y.2), update c.state i s, z⟩ i = s := by simp [held, e]
      refine ⟨⟨fun j => ?_, h.kept, hz, fun j => by simpa [Log.Corrupt, Log.add] using h.corrupt j, fun _ _ _ _ _ m => ?_⟩,
        fun j ne => ⟨update_of_ne ne .., by convert other j ne⟩, ?_⟩
      · by_cases c : j = i
        · subst c; convert own ▸ zero'
        · convert other j c ▸ h.zero j
      · rcases List.mem_cons.1 m with m | m
        · cases m; exact ⟨rfl, hx⟩
        · exact h.log _ _ _ _ _ m
      · convert own ▸ b
        simp
    · exact ⟨h, fun j ne => ⟨update_of_ne ne .., rfl⟩, by simpa only [held, e, Option.getD_none, new] using quiet _⟩
  · rw [Option.elim_some, serve_map]
    refine (goes_obey M i (step i s zero new) c).map ?_
    rintro ⟨_ | r, c'⟩ ⟨b, log, state, coins⟩ <;> dsimp only at log state coins
    · have same (j) : held u.2 c' j = held u.2 c j := by rw [held, state, held]
      exact ⟨⟨fun j => same j ▸ h.zero j, h.kept, coins.trans h.coins, log ▸ h.corrupt, log ▸ h.log⟩, fun j _ => ⟨rfl, same j⟩,
        by simpa only [Option.elim_none, held, e, Option.getD_some, new] using quiet _⟩
    · have other (j) (ne : j ≠ i) : held (update u.2 i (some r.2)) c' j = held u.2 c j := by rw [held, update_of_ne ne, state, held]
      have own : held (update u.2 i (some r.2)) c' i = r.2 := by rw [held, update_self, Option.getD_some]
      refine ⟨⟨fun j => ?_, fun j => ?_, coins.trans h.coins, log ▸ h.corrupt, log ▸ h.log⟩, fun j ne => ⟨update_of_ne ne .., other j ne⟩, ?_⟩
      · by_cases c : j = i
        · subst c; exact own.symm ▸ (b r rfl).1
        · exact (other j c).symm ▸ h.zero j
      · by_cases c : j = i
        · subst c; simpa [e] using h.kept j
        · simpa [c] using h.kept j
      · simpa only [Option.elim_some, own, update_self] using (b r rfl).2
theorem goes_everyone {st c} (h : Fresh C st c) (new : ∀ i, (held st c i).2 = fun _ => none) :
    Goes (·.isRight) (fun r => Fresh C r.1.2 r.2 ∧ ∀ i, B (r.1.1 i) (held r.1.2 r.2 i).2) ((everyone x st).serve M.answer c) := by
  have loop (l : List (Party Γ.ρ)) (once : l.Nodup) (u c) (h : Fresh C u.2 c) (new : ∀ i ∈ l, (held u.2 c i).2 = fun _ => none)
      (old : ∀ i ∉ l, B (u.1 i) (held u.2 c i).2) : Goes (·.isRight) (fun r => Fresh C r.1.2 r.2 ∧ ∀ i, B (r.1.1 i) (held r.1.2 r.2 i).2)
        ((l.foldlM (turn₅ x) u).serve M.answer c) := by
    induction l generalizing u c with
    | nil => exact ⟨h, fun i => old i List.not_mem_nil⟩
    | cons i l ih =>
      obtain ⟨hi, once⟩ := List.nodup_cons.1 once
      rw [List.foldlM_cons, serve_seq]
      refine (goes_turn M hx quiet step i h (new i List.mem_cons_self)).bind fun r e => ih once _ _ e.1 (fun j hj => ?_) fun j hj => ?_
      · rw [(e.2.1 j fun c => hi (c ▸ hj)).2]
        exact new j (List.mem_cons_of_mem _ hj)
      · by_cases c : j = i
        · exact c ▸ e.2.2
        · rw [(e.2.1 j c).1, (e.2.1 j c).2]
          exact old j (by simp [c, hj])
  exact loop _ (List.nodup_finRange _) (fun _ => .quiet, st) c h (fun i _ => new i) fun i hi => (hi (List.mem_finRange i)).elim
omit hx quiet step
/-- Eight steps and the last delivery, with what the parties said at the end. -/
def relaying (st : Held₅ Γ test binds) : Net Γ test binds ((Party Γ.ρ → Said₅ Γ) × Held₅ Γ test binds) := do everyone (.inr .last) (← relayed st 7).2
theorem goes_relaying {st c} (h : Fresh C st c) (new : ∀ i, (held st c i).2 = fun _ => none) :
    Goes (·.isRight) (fun r => Fresh C r.1.2 r.2 ∧ ∀ i, Announced (r.1.1 i) (held r.1.2 r.2 i).2) ((relaying st).serve M.answer c) := by
  have early {x} (hx : Before x) {st c} (h : Fresh C st c ∧ ∀ i, (held st c i).2 = fun _ => none) :=
    goes_everyone M (x := x) (B := fun _ L => L = fun _ => none) (by rintro _ _ rfl; exact hx) (fun _ => rfl) (goes_early · 0 hx) h.1 h.2
  have steps (s) : Goes (·.isRight) (fun r => Fresh C r.1.2 r.2 ∧ ∀ i, (held r.1.2 r.2 i).2 = fun _ => none)
      ((relayed st s).serve M.answer c) := by
    induction s with
    | zero => exact early (by exact True.intro) ⟨h, new⟩
    | succ s ih =>
      rw [relayed, serve_seq]
      refine ih.bind fun r e => ?_
      rw [serve_seq]
      refine (early (by exact True.intro) e).bind fun r e => ?_
      split_ifs
      exacts [early (by exact True.intro) e, e]
  rw [relaying, serve_seq]
  exact (steps 7).bind fun r e => goes_everyone M (x := .inr .last) (fun _ _ => nofun) (fun _ _ _ => nofun) (goes_last · 0) e.1 e.2

end Glaze.Game.Generated.After
