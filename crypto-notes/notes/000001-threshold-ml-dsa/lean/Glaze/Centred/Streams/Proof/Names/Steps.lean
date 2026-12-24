import Glaze.Centred.Streams.Proof.Names.Logs
/-! # What a step on streams asks and keeps -/
noncomputable section
namespace Glaze.Game.Streams.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host Named Named.Early
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}

section Tools
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop}
/-- Each call meets G, whatever values the draws take. -/
def Asks (G : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks G (k b)
  | .ask x k => G x ∧ ∀ r, Asks G (k r)
theorem Asks.only {p : Prog Q R α} (h : Asks G p) : KeyOnly.Only G p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_feed {p : Prog Q R α} (h : Asks G p) (v : ℕ → β) (n : ℕ) : Asks G (feed v p n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => rw [feed]; split; exacts [ih _ (h _) _, fun b => ih b (h b) n]
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) n⟩
theorem leaves_feed {L : α → Prop} {p : Prog Q R α} (h : Leaves L p) (v : ℕ → β) (n : ℕ) : Leaves L (feed v p n) := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => rw [feed]; split; exacts [ih _ (h _) _, fun b => ih b (h b) n]
  | ask x k ih => exact fun r => ih r (h r) n
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Asks G p) (hf : ∀ a, Asks G (f a)) : Asks G (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {p : Prog Q R α} {f : α → β} (h : Asks G p) : Asks G (f <$> p) := only_bind (f := fun a => pure (f a)) h fun _ => trivial
theorem only_call {x : Q} (h : G x) : Asks G (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem only_sample (l : PMF α) : Asks G (sample l : Prog Q R α) := fun _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Asks G (f i)) : Asks G (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_elim {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (h : Asks G p) (hf : ∀ a, Asks G (f a)) : Asks G (o.elim p f) := by
  cases o; exacts [h, hf _]
theorem only_true (p : Prog Q R α) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, G x → Asks G' (h x s)) {p : Prog Q R α} (hp : Asks G p) (s : σ) :
    Asks G' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact only_bind (hh x s hp.1) fun r => ih r.1 (hp.2 _) r.2
theorem only_via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, G x → Asks G' (h x)) {p : Prog Q R α} (hp : Asks G p) : Asks G' (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact only_bind (hh x hp.1) fun r => ih r (hp.2 _)
end Tools

/-! ## Where coins are taken -/
section Takes
variable {J : B32 → Finset (Party Γ.ρ) → Order Γ → Prop} {i : Party Γ.ρ} {run : ℕ}
theorem only_members {Q : Type} {R : Q → Type} {G : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, Asks G (f l)) : Asks G (forMembers S d f) := only_each fun l => by split; exacts [h l, trivial]
attribute [local irreducible] each forMembers
theorem only_control (k x l) (h : inJoins J x) : Asks (opJoins J) (control k i run x l) := by
  have d (pk m) : Asks (opJoins J) (digest (fun x => op (Γ := Γ) (.hash x)) pk m) :=
    only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial
  have s (R k mu x) : Asks (opJoins J) (steer (Γ := Γ) R k mu x) :=
    only_bind (only_each fun _ => only_call trivial) fun _ => only_bind (only_each fun _ => only_map (only_call trivial)) fun _ => trivial
  rcases x with t | x
  · cases t <;> trivial
  cases x <;> rw [control] <;> repeat' first
    | exact True.intro | exact d .. | exact s .. | exact only_call trivial | exact only_call (h _ _ _ rfl) | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_elim ?_ fun _ => ?_
theorem only_operate (k x s) (h : opJoins J x) : Asks (askJoins J) (P.draws.operate k i x s) := by
  obtain ⟨s, t⟩ := s
  cases x <;> simp only [Draws.operate, Game.operate, masks] <;> repeat' first
    | exact True.intro | exact only_sample _ | exact only_call trivial | exact only_call h | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_
theorem only_adapt (pair sent x s) (h : askJoins J x) : Asks (askTakes J) (adapt i pair sent x s) := by
  rcases x with (x | x) | x
  · exact only_map (only_call trivial)
  · exact only_map (only_call trivial)
  obtain e | ⟨p, e⟩ := Option.eq_none_or_eq_some (s x.pool) <;> rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _, _, _⟩ <;>
    simp only [adapt, e] <;> repeat' first
    | exact True.intro | exact only_sample _ | exact only_call trivial | exact only_call h | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_elim ?_ fun _ => ?_
theorem only_next (tr pair) (p : Round Γ) (x) : Asks (askTakes J) (p.next tr pair i x) := by
  cases x <;> simp only [Round.next] <;> repeat' first
    | exact True.intro | exact only_sample _ | exact only_call trivial | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_
theorem only_outer (x s) (h : ∀ id S B, x = .inr (.pool1 id S B) → J id S B) :
    Asks (Sum.elim (askTakes J) fun y => inJoins J y.2.1) (outer i x s) := by
  have pool (id x) : Asks (Sum.elim (askTakes J) fun y : Inner Γ => inJoins J y.2.1) (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    refine only_via (G := askTakes J) (fun y e => ?_) (only_elim ?_ fun _ => only_bind ?_ fun _ => only_map (only_next ..))
    exacts [only_call e, trivial, only_map (only_call trivial)]
  rcases x with t | x
  · exact only_map (only_call nofun)
  cases x <;> first
    | exact pool .. | exact only_map (only_call fun _ _ _ e => by cases e <;> exact h _ _ _ rfl)
    | exact only_bind (pool ..) fun _ => only_map (only_call fun _ _ _ e => by cases e)
theorem only_argue (os y s) (h : askTakes J y) :
    Asks (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → J id S B) (Game.argue i os y s) := by
  have p {α : Type} (p : Code₃ Γ α) : Asks (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → J id S B) (proving p) :=
    only_via (fun _ _ => only_call nofun) (only_true p)
  rcases y with (y | y) | y
  · exact only_map (only_call nofun)
  · exact only_map (only_call nofun)
  cases y <;> first
    | trivial | exact only_map (p _) | exact only_map (only_elim trivial fun _ => p _) | exact only_elim trivial fun _ => only_map (p _)
    | exact only_map (only_call fun _ _ _ _ e => by cases e; exact h)
theorem only_fed (u : Supply N) (k x s) (h : opJoins J x) : Asks (askJoins J) (Streams.operate u k i x s) := by
  obtain ⟨⟨s, t⟩, m⟩ := s
  cases x <;> simp only [Streams.operate] <;> repeat' first
    | exact True.intro | exact only_sample _ | exact only_call trivial | exact only_map (only_feed (only_operate _ _ _ h) ..)
    | exact only_map (only_operate _ _ _ h) | split
    | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_elim ?_ fun _ => ?_
theorem only_argued (u : Supply N) (os y s) (h : askTakes J y) :
    Asks (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → J id S B) (Streams.argue u i os y s) := by
  have up {α : Type} {p : Calls₃ Γ α} (hp : Asks (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → J id S B) p) :
      Asks (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → J id S B) (raised N p) := by
    refine only_via ?_ hp
    rintro (y | y) e
    exacts [only_call nofun, only_call fun _ _ _ h m => e _ _ _ h (congrArg Sum.inr (Sum.inr.inj m))]
  unfold Streams.argue
  split
  · exact only_bind (only_each fun _ => only_call nofun) fun _ => up (only_feed (only_feed (only_argue _ _ _ h) ..) ..)
  · exact up (only_feed (only_argue _ _ _ h) ..)
end Takes
/-- Coins are taken at the first step of a pool alone, for its set and order. -/
theorem step_takes (i run x c s) : KeyOnly.Only (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → ∃ os, x = .inr (.pool1 id S B, os))
    ((scheme N).step i run x c s) := by
  refine Asks.only ?_
  dsimp only
  split
  · trivial
  refine only_bind ?_ fun u => only_map (only_serve (fun y s => only_argued u _ y s) (only_serve (fun y t h => ?_)
    (only_feed (only_outer (J := fun id S B => ∃ os, x = .inr (.pool1 id S B, os)) _ _ fun id S B e => ?_) ..) _) _)
  · unfold supply; split <;> first | trivial | exact only_map (only_call nofun)
  · rcases y with y | y
    · exact only_map (only_call h)
    · exact only_map (only_serve (fun x s e => only_feed (only_adapt _ _ x s e) ..) (only_serve (fun x s => only_fed u _ x s) (only_control _ _ _ h) _) _)
  · rcases x with _ | ⟨x, os⟩ <;> cases e
    exact ⟨os, rfl⟩
/-- A program whose last steps keep the key, if the calls of the inner step do. -/
def Keeping (k : Public) : Prog (((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) (Steps.Ans Γ) (Said₂ Γ × State₂ Γ) → Prop
  | .ret a => a.2.1.1 = k
  | .draw _ f => ∀ b, Keeping k (f b)
  | .ask (.inl _) f => ∀ r, Keeping k (f r)
  | .ask (.inr y) f => y.2.2.1.1 = k ∧ ∀ r : Said Γ × State₂ Γ, r.2.1.1 = k → Keeping k (f r)
theorem keeping_feed {k} {p} (h : Keeping (Γ := Γ) k p) (v : ℕ → β) (n : ℕ) : Keeping k (feed v p n) := by
  induction p generalizing n with
  | ret a => exact h
  | draw l f ih => rw [feed]; split; exacts [ih _ (h _) _, fun b => ih b (h b) n]
  | ask x f ih => rcases x with x | x; exacts [fun r => ih r (h r) n, ⟨h.1, fun r e => ih r (h.2 r e) n⟩]
theorem keeping_via {k} {p : Calls₂ Γ α} {L : α → Prop} (h : Leaves L p) {f} (hf : ∀ a, L a → Keeping (Γ := Γ) k (f a)) :
    Keeping k (p.via (fun y => call (R := Steps.Ans Γ) (.inl y)) >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem keeping_outer (i x) (s : State₂ Γ) : Keeping s.1.1 (outer i x s) := by
  have pool (id x) : Leaves (fun r => r.2.1.1 = s.1.1) ((s.2 id).elim (pure (.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    cases s.2 id
    · exact rfl
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun o => by cases o <;> rfl
  rcases x with t | x
  · exact ⟨rfl, fun _ e => e⟩
  cases x <;> first
    | exact ⟨rfl, fun _ e => e⟩
    | exact (bind_pure _).subst (motive := Keeping _) (keeping_via (pool ..) fun _ e => e)
    | exact keeping_via (pool ..) fun _ e => ⟨e, fun _ e => e⟩
/-- A step notes nothing and keeps the public key. -/
theorem step_keeps (i run x c s) : Leaves (fun r => r.1.2 = [] ∧ r.2.1.1.1.1 = s.1.1.1.1) ((scheme N).step i run x c s) := by
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  refine Hop.leaves_bind (Hop.leaves_true _) fun u _ => Leaves.map _
    ((leaves_served (P := fun r : (Said₂ Γ × State₂ Γ) × P.draws.Store => r.1.2.1.1 = s.1.1.1.1) ?_ _ _).mono fun _ e => ⟨rfl, e⟩)
  unfold Streams.step₂
  have := keeping_feed (keeping_outer i (x.map id (·.1)) s.1.1) u.secrets 0
  generalize feed _ _ _ = p at this
  generalize s.2 = t
  induction p generalizing t with
  | ret a => exact this
  | draw l f ih => exact fun b => ih b (this b) t
  | ask y f ih =>
    rcases y with y | y
    · exact fun r => ih r (this r) t
    · exact Hop.leaves_bind (P := fun r => r.1.2.1.1 = y.2.2.1.1) (Hop.leaves_map _ fun _ => rfl) fun r e => ih r.1 (this.2 _ (e.trans this.1)) r.2

end Glaze.Game.Streams.Naming
