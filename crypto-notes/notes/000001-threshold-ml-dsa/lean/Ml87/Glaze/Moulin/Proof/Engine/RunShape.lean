import Ml87.Glaze.Moulin.Proof.Engine.RunInvStep
-- A copy of `Moulin.Proof.Engine.RunShape`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ : Type}

theorem Quiet.lawU {p : PartyProg G α} (h : Quiet p) (H : Bytes → Out) (U : Upper F) (exact : Bool) (u : U.σ) :
    Engine.lawU H U (advance exact p) u = (lawD exact p).map fun a => (.inl a, u) := lawU_advance_quiet h H U exact u

theorem next_bind {p : PartyProg G α} {f : α → PartyProg G β} {y : Halt G β} : Next (p >>= f) y ↔
    (∃ a, Next p (.inl a) ∧ Next (f a) y) ∨ ∃ m k, Next p (.inr (m, k)) ∧ y = .inr (m, fun g => k g >>= f) := by
  induction p with
  | ret a =>
    constructor
    · intro h; exact .inl ⟨a, .ret a, h⟩
    · rintro (⟨b, hb, h⟩ | ⟨m, k, hm, -⟩)
      · cases hb; exact h
      · cases hm
  | coin n k ih =>
    constructor
    · intro h; cases h with
      | coin i h =>
        rcases (ih i).1 h with ⟨a, ha, h⟩ | ⟨m, k', hm, rfl⟩
        · exact .inl ⟨a, .coin i ha, h⟩
        · exact .inr ⟨m, k', .coin i hm, rfl⟩
    · rintro (⟨a, ha, h⟩ | ⟨m, k', hm, rfl⟩)
      · cases ha with | coin i ha => exact .coin i ((ih i).2 (.inl ⟨a, ha, h⟩))
      · cases hm with | coin i hm => exact .coin i ((ih i).2 (.inr ⟨m, k', hm, rfl⟩))
  | ask x k ih =>
    cases x with
    | draw l =>
      constructor
      · intro h; cases h with
        | draw z h =>
          rcases (ih z).1 h with ⟨a, ha, h⟩ | ⟨m, k', hm, rfl⟩
          · exact .inl ⟨a, .draw z ha, h⟩
          · exact .inr ⟨m, k', .draw z hm, rfl⟩
      · rintro (⟨a, ha, h⟩ | ⟨m, k', hm, rfl⟩)
        · cases ha with | draw z ha => exact .draw z ((ih z).2 (.inl ⟨a, ha, h⟩))
        · cases hm with | draw z hm => exact .draw z ((ih z).2 (.inr ⟨m, k', hm, rfl⟩))
    | send m =>
      constructor
      · intro h; cases h; exact .inr ⟨m, k, .fly m k, rfl⟩
      · rintro (⟨a, ha, h⟩ | ⟨m', k', hm, rfl⟩)
        · cases ha
        · cases hm; exact .fly _ _
theorem next_quiet {p : PartyProg G α} (hp : Quiet p) {y : Halt G α} (h : Next p y) : ∃ a, y = .inl a := by
  induction p with
  | ret a => cases h; exact ⟨a, rfl⟩
  | coin n k ih => cases h with | coin i h => exact ih i (hp i) h
  | ask x k ih =>
    cases x with
    | draw l => cases h with | draw z h => exact ih z (hp.2 z) h
    | send m => exact absurd hp.1 (by simp)
theorem next_guard_bind {c : Prop} [Decidable c] {g : Unit → Steps G β} {y} (h : Next (guard c >>= g).run y) :
    ¬ c ∧ y = .inl none ∨ c ∧ Next (g ()).run y := by
  by_cases hc : c
  · simp only [guard, hc, if_true] at h; exact .inr ⟨hc, h⟩
  · simp only [guard, hc, if_false] at h; cases h; exact .inl ⟨hc, rfl⟩
abbrev Replied (j : Party G) (n : ℕ) (m : Sent G) (r : Got G) : Prop :=
  ∀ f : Field G, f.step = n → In f.stride (r.body.ring f) ∧ (f.Of j → r.body.ring f = m.body.ring f)
def Scene.took (D : Scene G) (n : ℕ) (r : Got G) : Scene G := { D with V := fun f => if f.step = n then r.body.ring f else D.V f }
theorem fly_eq (D : Scene G) (j : Party G) (n : ℕ) (m : Sent G) :
    D.exchange j n m = OptionT.lift (Coin.call (Port.send m)) >>= fun r => guard (Replied j n m r) >>= fun _ => pure (r, D.took n r) := rfl
theorem fly_bind_run (D : Scene G) (j : Party G) (n : ℕ) (m : Sent G) (f : Got G × Scene G → Steps G β) :
    (D.exchange j n m >>= f).run = .ask (.send m) fun r => ((guard (Replied j n m r) >>= fun _ => pure (r, D.took n r)) >>= f).run := by
  rw [fly_eq, bind_assoc, run_lift_bind]; rfl

def Second (j : Party G) (own : Prop) (m : Field G → O) (k : Got G → PartyProg G (Option α)) : Prop := ∀ got y, Next (k got) y →
  y = .inl none ∨ ∃ m' k', y = .inr (m', k') ∧ m'.echo = some .one ∧
    (own → ∀ e, got.body.ring (.line (.ua j e)) = m (.line (.ua j e)))
def Opens (j : Party G) (own : Prop) (p : Steps G α) : Prop := ∀ y, Next p.run y →
  y = .inl none ∨ ∃ m k, y = .inr (m, k) ∧ m.echo = none ∧ Second j own m.body.ring k
def FliesOne (p : Steps G α) : Prop := ∀ y, Next p.run y → y = .inl none ∨ ∃ m k, y = .inr (m, k) ∧ m.echo = some .one
theorem FliesOne.lift_bind {q : PartyProg G α} (hq : Quiet q) {f : α → Steps G β} (hf : ∀ a, FliesOne (f a)) :
    FliesOne (OptionT.lift q >>= f) := by
  intro y h
  rw [run_lift_bind] at h
  rcases next_bind.1 h with ⟨a, -, h⟩ | ⟨m, k, hm, -⟩
  · exact hf a y h
  · obtain ⟨a, ha⟩ := next_quiet hq hm; cases ha
theorem FliesOne.fly (D : Scene G) (j : Party G) (n : ℕ) {m : Sent G} (hm : m.echo = some .one) (f : Got G × Scene G → Steps G β) :
    FliesOne (D.exchange j n m >>= f) := by
  intro y h
  rw [fly_bind_run] at h
  cases h; exact .inr ⟨_, _, rfl, hm⟩
theorem opens_fly (D : Scene G) (j : Party G) {m : Sent G} (hm : m.echo = none) {f : Got G × Scene G → Steps G β}
    (hf : ∀ r D', FliesOne (f (r, D'))) : Opens j True (D.exchange j 1 m >>= f) := by
  intro y h
  rw [fly_bind_run] at h
  cases h
  refine .inr ⟨_, _, rfl, hm, fun got y h => ?_⟩
  dsimp only at h
  rw [bind_assoc] at h
  rcases next_guard_bind h with ⟨-, rfl⟩ | ⟨hc, h⟩
  · exact .inl rfl
  · rcases hf _ _ y h with h | ⟨m', k', rfl, he⟩
    · exact .inl h
    · exact .inr ⟨m', k', rfl, he, fun _ e => (hc (.line (.ua j e)) rfl).2 rfl⟩
variable (D : Scene G) (j : Party G) (x : FirstDraws G)
theorem first_member {y} (h : Next (D.party j x).run y) : ∃ k, y = .inr ({ body.ring := D.first x }, k) := by
  have : ∃ K, (D.party j x).run = .ask (.send { body.ring := D.first x }) K := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := this
  rw [hK] at h; cases h; exact ⟨_, rfl⟩
theorem opens_member : Opens j True (D.party j x) := by
  unfold Scene.party Scene.front
  simp only [bind_assoc]
  refine opens_fly D j rfl fun r D' => ?_
  refine FliesOne.lift_bind (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun ga => ?_
  refine FliesOne.lift_bind (Quiet.unif _) fun c => ?_
  exact FliesOne.fly _ _ _ rfl _
theorem opens_newcomer (r : ℕ) : Opens j False (newcomer j r) := by
  have : ∃ K, (newcomer j r).run = .ask (.send {}) fun _ => .ask (.send { echo := some .one }) K := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := this
  intro y h
  rw [hK] at h; cases h
  refine .inr ⟨_, _, rfl, rfl, fun got y h => ?_⟩
  cases h; exact .inr ⟨_, _, rfl, rfl, False.elim⟩

inductive Deaf : PartyProg G α → Prop
  | ret (a : α) : Deaf (.ret a)
  | coin {n k} : (∀ i, Deaf (k i)) → Deaf (.coin n k)
  | draw {l k} : (∀ z, Deaf (k z)) → Deaf (.ask (.draw l) k)
  | fly {m k} : (∀ got r, k { got with rest := r } = k got) → (∀ got, Deaf (k got)) → Deaf (.ask (.send m) k)
theorem Deaf.next {p : PartyProg G α} (h : Deaf p) {m k} (hn : Next p (.inr (m, k))) :
    (∀ got r, k { got with rest := r } = k got) ∧ ∀ got, Deaf (k got) := by
  induction h with
  | ret a => cases hn
  | coin _ ih => cases hn with | coin i hn => exact ih i hn
  | draw _ ih => cases hn with | draw z hn => exact ih z hn
  | fly hk hd => cases hn; exact ⟨hk, hd⟩
theorem Deaf.bind {p : PartyProg G α} {f : α → PartyProg G β} (hp : Deaf p) (hf : ∀ a, Deaf (f a)) : Deaf (p >>= f) := by
  induction hp with
  | ret a => exact hf a
  | coin _ ih => exact .coin fun i => ih i
  | draw _ ih => exact .draw fun z => ih z
  | fly hk _ ih => exact .fly (fun got r => by show _ >>= f = _ >>= f; rw [hk]) fun got => ih got
theorem Quiet.deaf {p : PartyProg G α} (hp : Quiet p) : Deaf p := by
  induction p with
  | ret a => exact .ret a
  | coin n k ih => exact .coin fun i => ih i (hp i)
  | ask x k ih =>
    cases x with
    | draw l => exact .draw fun z => ih z (hp.2 z)
    | send m => exact absurd hp.1 (by simp)
theorem deaf_run_bind {p : Steps G α} {f : α → Steps G β} (hp : Deaf p.run) (hf : ∀ a, Deaf (f a).run) :
    Deaf (p >>= f).run :=
  Deaf.bind hp fun o => by cases o with | none => exact .ret _ | some a => exact hf a
theorem deaf_lift {q : PartyProg G α} (hq : Deaf q) : Deaf (OptionT.lift q).run := Deaf.bind hq fun _ => .ret _
theorem deaf_guard (c : Prop) [Decidable c] : Deaf (guard c : Steps G Unit).run := by
  unfold guard; split <;> exact .ret _
theorem deaf_fly_bind (D : Scene G) (j : Party G) (n : ℕ) (m : Sent G) {f : Got G × Scene G → Steps G β}
    (hf : ∀ r r' D', f ({ r with rest := r' }, D') = f (r, D')) (hd : ∀ y, Deaf (f y).run) : Deaf (D.exchange j n m >>= f).run := by
  rw [fly_bind_run]
  refine .fly (fun got r => ?_) fun got => ?_
  · simp only [bind_assoc, pure_bind]
    rw [hf]; rfl
  · exact deaf_run_bind (deaf_run_bind (deaf_guard _) fun _ => .ret _) hd
theorem deaf_call_bind (m : Sent G) {f : Got G → Steps G β} (hf : ∀ r r', f { r with rest := r' } = f r)
    (hd : ∀ r, Deaf (f r).run) : Deaf (OptionT.lift (Coin.call (Port.send m)) >>= f).run := by
  rw [run_lift_bind]
  exact .fly (fun got r => by show (f _).run = (f _).run; rw [hf]) fun got => hd got
theorem deaf_opening (e : Echo) (c : Coins G) : Deaf (opening e c).run :=
  deaf_lift (.fly (fun _ _ => rfl) fun _ => .ret _)
theorem deaf_products_bind (D : Scene G) (j : Party G) (y : Fin 192 → O) (pr : Fin 3 → Fin 256 → ℤ)
    {f : Got G × Scene G → Steps G β} (hf : ∀ r r' D', f ({ r with rest := r' }, D') = f (r, D')) (hd : ∀ y, Deaf (f y).run) :
    Deaf (D.products j y pr >>= f).run := by
  unfold Scene.products
  simp only [bind_assoc]
  refine deaf_run_bind (deaf_guard _) fun _ => deaf_fly_bind _ _ _ _ (fun r r' D' => ?_) fun y => ?_
  · simp only [pure_bind]
    show (guard _ >>= fun _ => f _) = (guard _ >>= fun _ => f _)
    rw [hf]
  · exact deaf_run_bind (deaf_guard _) fun _ => by simp only [pure_bind]; exact hd _
theorem deaf_shows (D : Scene G) (j : Party G) (σ : Var → Fq) (given : Dealt) (fl : Rounds G β) (h : Heard G)
    (seen : List (Form × Fq)) : Deaf (D.shows j σ given fl h seen).run := by
  induction fl generalizing h seen with
  | done b => exact .ret _
  | step toss say v k ih =>
    unfold Scene.shows
    exact deaf_call_bind _ (fun r r' => rfl) fun r => deaf_run_bind (deaf_guard _) fun _ => ih _ _ _

theorem deaf_quiet {q : PartyProg G α} (hq : Quiet q) : Deaf (OptionT.lift q).run := deaf_lift hq.deaf
theorem deaf_middle (D : Scene G) (j : Party G) (σ : Var → Fq) (given : Dealt) (lo : Inputs) (r : Got G) :
    Deaf (D.middle j σ given lo r).run := by
  unfold Scene.middle
  refine deaf_run_bind (deaf_shows _ _ _ _ _ _ _) fun o => ?_
  obtain ⟨_ | out, h, seen⟩ := o
  · exact .ret _
  · exact deaf_run_bind (deaf_quiet (Quiet.unif _)) fun c => deaf_run_bind (deaf_opening _ _) fun _ => .ret _
theorem deaf_finish (D : Scene G) (j : Party G) (γ : O) (B : Field G → O) (z : Part G → O) (pr : Fin 3 → Fin 256 → ℤ) :
    Deaf (D.finish j γ B z pr).run := by
  unfold Scene.finish
  exact deaf_run_bind (deaf_guard _) fun _ => deaf_fly_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => deaf_guard _
attribute [local irreducible] family elt in
theorem deaf_member : Deaf (D.party j x).run := by
  unfold Scene.party Scene.front Front.back
  simp only [bind_assoc, pure_bind]
  refine deaf_fly_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.unif _)) fun _ => ?_
  refine deaf_fly_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_guard _) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.unif _)) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine deaf_products_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_middle _ _ _ _ _ _) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.secrets _ _)) fun _ => ?_
  refine deaf_run_bind (deaf_guard _) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.cube _))) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine deaf_fly_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.unif _)) fun _ => ?_
  refine deaf_run_bind (deaf_opening _ _) fun _ => ?_
  refine deaf_run_bind (deaf_guard _) fun _ => ?_
  refine deaf_run_bind (deaf_finish _ _ _ _ _ _) fun _ => ?_
  exact .ret _
theorem deaf_newcomer (r : ℕ) : Deaf (newcomer j r).run := by
  unfold newcomer
  repeat (first
    | refine deaf_call_bind _ (fun _ _ => rfl) fun _ => ?_
    | refine deaf_run_bind (deaf_guard _) fun _ => ?_
    | refine deaf_run_bind (deaf_quiet (Quiet.unif _)) fun _ => ?_)
  exact .ret _
end Moulin.Engine
