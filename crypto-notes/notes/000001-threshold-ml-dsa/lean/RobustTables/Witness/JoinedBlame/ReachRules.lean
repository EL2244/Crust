import RobustTables.Witness.JoinedBlame.PlayLie

/-! # Blame with joined accounts: the order makes its own offer, and cheaters give a root at the lock -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (Net Dossier ending noted fails Adds Gathers)
open RobustTables.Knitting (Fns Hid)
open RobustTables.Sworn (Keys)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
namespace Clerk
open RobustTables.Witness.Run (blankKnown blankOffer)

/-! ## From the state before the offer -/
/-- The state before the offer, as on the network. -/
def Unoffered (key : Key) (n : Name) (v : Run.World J.R C) : Prop :=
  (v.1.2.1.known ≠ none ∧ v.1.2.1.offers n = none ∧ ∀ a ∈ X.attempts n, v.1.1.1.names (some (.attempt a)) ≠ none) ∧
    ∀ μ, Run.Prepared key n μ ((v.1.1, { v.1.2.1 with offers := update v.1.2.1.offers n (some (blankOffer J.R, μ)) }, v.1.2.2), v.2)
theorem apart {μ} {v : Run.World J.R C} (a : Run.Prepared key n μ v) : ¬ Unoffered key n v := fun b => by
  have := b.1.2.1; rw [a.track] at this; simp at this
theorem offer_goes : Goes U w Q key g t (Unoffered key n) (turn (.offer n (blankOffer J.R))) fun _ v => ∃ μ, Run.Prepared key n μ v :=
  Goes.step fun ⟨⟨_, _, _⟩, _⟩ e => Run.on_offer e.1 fun μ => ⟨μ, e.2 μ⟩
/-- A first part that changes nothing may be dropped. -/
theorem ends_skip {A : J.Player C α} {c : J.Player C β} {P} {u : State J C} {b : Keys J.Y} (stay : Ends U w Q key g t (fun _ u' b' => u' = u ∧ b' = b) A u b)
    (h : Ends U w Q key g t P (A >>= fun _ => c) u b) : Ends U w Q key g t P c u b := fun y hy => by
  obtain ⟨⟨⟨a, u'⟩, b', ⟨⟩⟩, hz⟩ := (Bench.run U w Q key g t A u b).support_nonempty
  obtain ⟨rfl, rfl⟩ : u' = u ∧ b' = b := stay _ hz
  refine h y ?_
  rw [run_eq, serve_seq]
  exact mem_lawWith_seq.2 ⟨_, run_eq A u' ▸ hz, run_eq c u' ▸ hy⟩
theorem offer_stays {o} {u : State J C} {b : Keys J.Y} (h : u.1.1.2.1.offers n ≠ none) :
    Ends U w Q key g t (fun _ u' b' => u' = u ∧ b' = b) (turn (.offer n o)) u b := by
  obtain ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ := u
  refine on_turn (Run.turn_gives (x := .offer n _) (a := ()) (T' := T) (o := none) (τ' := τ) ?_ ⟨rfl, rfl⟩)
  have : ¬ (T.known ≠ none ∧ T.offers n = none ∧ ∀ a ∈ X.attempts n, s.1.names (some (.attempt a)) ≠ none) := fun c => h c.2.1
  simp only [Run.runningBy, Course.running, if_neg this]; rfl
/-- What the order ends in after an earlier offer, it also ends in when it makes the offer itself. -/
theorem from_unoffered {Z : J.Cheats C} {N : J.Net Z.σ} {P} (offer : tell Z (.offer n) N = pure ((blankOffer J.R, []), N))
    (h : ∀ μ, Goes U w Q key g t (Run.Prepared key n μ) (Knit.run Z n K N) P) : Goes U w Q key g t (Unoffered key n) (Knit.run Z n K N) P := by
  simp only [Knit.run, offer, pure_bind] at h ⊢
  refine Goes.bind offer_goes fun _ u b ⟨μ, e⟩ => ends_skip (offer_stays ?_) (h μ u b e)
  rw [show u.1.1.2.1 = _ from e.track]; simp

/-! ## A root at the lock -/
/-- The cheaters `Z`, but that they give a root at the lock. -/
@[reducible] def rooted (Z : J.Cheats C) : J.Cheats C := ⟨Z.σ, Z.start, fun
  | .word (.round _ (.lock _) _), s => pure (fun _ => some 0, s)
  | x, s => Z.act x s⟩
theorem talks_rooted (Z : J.Cheats C) (k u said m N) : talks (rooted Z) n K k u said m N = talks Z n K k u said m N := by
  induction k generalizing u said m N with
  | zero => rw [talks, talks]; rfl
  | succ k ih =>
    have e (u said) : talks (rooted Z) n K k u said = talks Z n K k u said := funext₂ (ih u said)
    rw [talks, talks]
    simp only [e]; rfl
theorem run_rooted (Z : J.Cheats C) (N) : Knit.run (rooted Z) n K N = Knit.run Z n K N := by
  simp only [Knit.run, Knit.opening, talks_rooted]; rfl

/-! ## Rules -/
variable {pre : Run.World J.R C → Prop} {post : β → Run.World J.R C → Prop}
theorem passed_play (x : X.Move) : passed (J := J) (C := C) (Firm.play x) = does (.move (.inl x)) := congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
theorem passed_bind (A : X.Player α) (f : α → X.Player β) :
    passed (J := J) (C := C) (A >>= f) = passed A >>= fun r => r.elim (pure none) fun a => passed (f a) := by
  induction A with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask z k ih =>
    rcases z with z | x
    · exact congrArg (Prog.ask _) (funext ih)
    · refine congrArg (Prog.ask _) (funext fun r => ?_)
      cases r
      exacts [rfl, ih _]
namespace Goes
/-- A move of the holders, by the rules for scripts on the run, which do not see the value that the making of a nonce shows. -/
theorem shown {x : X.Move} {post : Option x.Reply → Run.World J.R C → Prop} (hx : ¬ Ledger.Gone x ∧ Ledger.trimmed x = x)
    (h : ∀ v, pre v → Run.Ends {} U Q key (fixedOf w g) (fun a v => ∀ r₀, seen (J := J) (C := C) (.inl x) r₀ = a → post (some r₀) v) (Run.mv x) v) :
    Goes U w Q key g t pre (does (.move (.inl x))) post := fun ⟨s, _, _⟩ _ e => on_move hx (h (outOf s) e)
/-- The same for a move whose reply such scripts see whole. -/
theorem move {x : X.Move} {post : Option x.Reply → Run.World J.R C → Prop} (hx : ¬ Ledger.Gone x ∧ Ledger.trimmed x = x)
    (h : ∀ v, pre v → Run.Ends {} U Q key (fixedOf w g) (fun a => post (some a)) (Run.mv x) v) (hs : ∀ r, seen (J := J) (C := C) (.inl x) r = r := by intro _; rfl) :
    Goes U w Q key g t pre (does (.move (.inl x))) post := shown hx fun v e => (h v e).mono fun _ _ k r c => by rwa [← c, hs] at k
/-- The other deeds leave the game below. -/
theorem deed {x : J.Deed C} (hx : ∀ y, x ≠ .move y) : Goes U w Q key g t pre (does x) fun _ => pre := fun ⟨s, K, O⟩ b e => ends_call x fun y hy => by
  cases x <;> first | exact (hx _ rfl).elim | (obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact e)
end Goes
variable {u : State J C} {b : Keys J.Y}
theorem ends_sample {μ : PMF α} : Ends U w Q key g t (fun a u' b' => a ∈ μ.support ∧ u' = u ∧ b' = b) (Common.sample μ) u b := fun y hy => by
  rw [run_eq, serve_sample] at hy
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  exact ⟨(mem_lawWith_sample.1 hz).1, rfl, congrArg (·.1) (mem_lawWith_sample.1 hz).2⟩
variable {Z : J.Cheats C} {N : J.Net Z.σ} {P : Except (Event p) β × J.Net Z.σ → State J C → Keys J.Y → Prop}
/-- A part of the code of the coordinator, and the rest. -/
theorem ends_work {x : X.Work α} {f : α → X.Work β} {mid} (h : Ends U w Q key g t mid (x.run.serve (network Z) N) u b)
    (ok : ∀ a M u b, mid (.ok a, M) u b → Ends U w Q key g t P ((f a).run.serve (network Z) M) u b) (no : ∀ e M u b, mid (.error e, M) u b → P (.error e, M) u b) :
    Ends U w Q key g t P ((x >>= f).run.serve (network Z) N) u b := by
  rw [ExceptT.run_bind, serve_seq]
  refine ends_then h ?_
  rintro ⟨e | a, M⟩ u b c
  exacts [ends_pure (no e M u b c), ok a M u b c]
/-- An order, and the rest. -/
theorem ends_order {x : X.Order} {f : x.Reply → X.Work β} {mid} (h : Ends U w Q key g t mid (network Z (.inr x) N) u b)
    (ok : ∀ r u b, mid r u b → Ends U w Q key g t P ((f r.1).run.serve (network Z) r.2) u b) : Ends U w Q key g t P ((orders x >>= f).run.serve (network Z) N) u b := by
  refine ends_work (mid := fun r u b => ∃ a, r.1 = .ok a ∧ mid (a, r.2) u b) ?_ ?_ fun _ _ _ _ e => e.elim fun _ c => nomatch c.1
  · rw [show (orders x).run = Except.ok <$> Firm.order x from rfl, serve_map, Firm.order, serve_call]
    exact ends_map (h.mono fun r _ _ e => ⟨r.1, rfl, e⟩)
  · rintro a M u b ⟨_, c, e⟩
    cases c
    exact ok (a, M) u b e
end Clerk

end RobustTables.Witness.Knitted
