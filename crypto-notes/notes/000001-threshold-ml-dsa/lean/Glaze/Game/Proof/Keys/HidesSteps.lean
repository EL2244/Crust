import Glaze.Game.Proof.Keys.HidesTwin
/-! # The steps of a party read pair keys only to name calls -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical Function JointTest
variable {Γ : Setting} (f : B32 → B32)

def mvA : Ora Γ → Ora Γ | .mask k c n => .mask (f k) c n | z => z
def mvB : Ora₂ Γ → Ora₂ Γ | .pads k id i l n => .pads (f k) id i l n | .checkPad k id v i l => .checkPad (f k) id v i l | z => z
def mv₀ : Op Γ → Op Γ | .ora z => .ora (mvA f z) | x => x
def mv₁ : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → (Bytes ⊕ Ora Γ) ⊕ Ask Γ := Sum.map (Sum.map id (mvA f)) id
def mv₂ : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ := Sum.map (Sum.map id (Sum.map (mvA f) (mvB f))) id
def mvO : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ → Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ := Sum.map id (Sum.map (Sum.map (mvA f) (mvB f)) id)
abbrev ρ₀ := Rn.of (Op.Ans (Γ := Γ)) (mv₀ f)
abbrev ρ₁ := Rn.of (Two (Hashes Γ) Ask.Ans) (mv₁ f)
abbrev ρ₂ := Rn.of (Two (Hashes₂ Γ) Ask₂.Ans) (mv₂ f)
abbrev ρ₃ := Rn.of (Two (Hashes₃ Γ) fun x : Ask₃ Γ => x.1.Ans) (Sum.map (mvO f) id)
def rkV (s : Vault Γ) : Vault Γ := { s with pair := f ∘ s.pair }
def rk₂ (s : State₂ Γ) : State₂ Γ := ((s.1.1, s.1.2.1, rkV f s.1.2.2), s.2)
/-- The calls of the steps of a pool, where a call of an inner step carries the state. -/
@[reducible] def ρS : Rn (Steps.Ans Γ) :=
  ⟨fun | .inl y => .inl (mv₂ f y) | .inr y => .inr (y.1, y.2.1, rk₂ f y.2.2),
    fun | .inl _ => fun r r' => HEq r r' | .inr _ => fun r r' => r' = (r.1, rk₂ f r.2)⟩
variable {f} {i : Party Γ.ρ} {k : Public}
attribute [local irreducible] each forMembers

theorem tw_digest (pk m) : Tw (ρ₀ f) Eq (digest (fun x => op (Γ := Γ) (.hash x)) pk m) (digest (fun x => op (.hash x)) pk m) :=
  Tw.then_ .kept fun _ => Tw.maps .kept fun _ => rfl
theorem tw_steer (mu x) : Tw (ρ₀ f) Eq (steer (Γ := Γ) k mu x) (steer k mu x) :=
  Tw.then_ (Tw.each fun _ => .kept) fun _ => Tw.then_ (Tw.each fun _ => Tw.maps .kept fun _ => rfl) fun _ => .pure rfl
theorem tw_control (run x) (l : Ledger Γ) : Tw (ρ₀ f) Eq (control k i run x l) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> exact .pure rfl
  cases x with
  | join id S B => exact .ite (Tw.then_ .kept fun _ => .ite (.pure rfl) (.pure rfl)) (.pure rfl)
  | ready id =>
    rw [control]; split
    exacts [Tw.then_ .kept fun _ => .pure rfl, .pure rfl]
  | commit id b =>
    rw [control]; split
    exacts [.ite (Tw.then_ .kept fun _ => .pure rfl) (.pure rfl), .pure rfl]
  | reveal id b cms sums =>
    rw [control]; split
    exacts [.ite (Tw.then_ (tw_digest ..) fun _ => Tw.then_ .kept fun _ => Tw.then_ .kept fun _ => .pure rfl) (.pure rfl), .pure rfl]
  | score id b seeds =>
    rw [control]; split
    · split
      · refine Tw.then_ (Tw.members fun _ => .kept) fun _ => .ite (Tw.then_ (tw_digest ..) fun _ => Tw.then_ (Tw.each fun _ =>
          Tw.then_ (Tw.members fun _ => .kept) fun _ => Tw.then_ (tw_steer ..) fun c => Tw.maps ?_ fun _ => rfl) fun _ => .pure rfl) (.pure rfl)
        cases c
        exacts [.pure rfl, .kept]
      · exact .pure rfl
    · exact .pure rfl
  | prove id b n os =>
    rw [control]; split
    · split
      · split
        exacts [.ite (Tw.then_ .kept fun _ => .ite (.pure rfl) (.pure rfl)) (.pure rfl), .pure rfl]
      · exact .pure rfl
    · exact .pure rfl
  | answer id b =>
    rw [control]; split
    · split
      exacts [Tw.then_ (Tw.members fun _ => .kept) fun _ => .ite (Tw.then_ .kept fun _ => .pure rfl) (.pure rfl), .pure rfl]
    · exact .pure rfl
theorem tw_mask (κ ct n) : Tw (ρ₁ f) Eq (ora (Γ := Γ) (.mask κ ct n)) (ora (.mask (f κ) ct n)) :=
  (Tw.call (ρ := ρ₁ f) (.inl (.inr (.mask κ ct n)))).mono fun _ _ => eq_of_heq
theorem tw_operate (D : Draws Γ.ρ Γ.R) (x) (s : Vault Γ × D.Store) : Tw (ρ₁ f) (fun r r' => HEq r.1 r'.1 ∧ r'.2 = (rkV f r.2.1, r.2.2))
    (D.operate k i x s) (D.operate k i (mv₀ f x) (rkV f s.1, s.2)) := by
  obtain ⟨s, t⟩ := s
  cases x with
  | ora z => exact Tw.ask (ρ := ρ₁ f) (.inl (.inr z)) fun _ _ h => .ret ⟨h, rfl⟩
  | hash x => exact Tw.ask (ρ := ρ₁ f) (.inl (.inl x)) fun _ _ h => .ret ⟨h, rfl⟩
  | tag id => exact Tw.ask (ρ := ρ₁ f) (.inr (.tag id)) fun _ _ h => .ret ⟨h, rfl⟩
  | check id x => exact Tw.ask (ρ := ρ₁ f) (.inr (.check id x)) fun _ _ h => .ret ⟨h, rfl⟩
  | «open» => exact .pure ⟨.rfl, rfl⟩
  | join id S B => exact Tw.then_ .kept fun _ => .ite (Tw.then_ (Tw.sample _) fun _ =>
      .ite (Tw.then_ .kept fun _ => .pure ⟨.rfl, rfl⟩) (.pure ⟨.rfl, rfl⟩)) (.pure ⟨.rfl, rfl⟩)
  | commit id S b =>
    refine Tw.then_ (Tw.sample _) fun _ => Tw.then_ .kept fun _ => Tw.then_ (Tw.each fun n => Tw.then_ .kept fun w => ?_) fun _ => .pure ⟨.rfl, rfl⟩
    cases w <;> cases t.listed (id, number b n)
    exacts [.pure rfl, .pure rfl, .pure rfl, Tw.then_ (Tw.sample _) fun _ => Tw.then_ .kept fun _ => .pure rfl]
  | score id S n c =>
    refine Tw.then_ .kept fun E => ?_
    cases E <;> cases t.listed (id, n) <;> cases t.drawn (id, n) <;>
      first | exact .pure ⟨.rfl, rfl⟩ | exact Tw.maps (Tw.sample _) fun _ => ⟨.rfl, rfl⟩
  | prove => exact Tw.maps .kept fun _ => ⟨.rfl, rfl⟩
  | respond id S n ct c os =>
    exact Tw.then_ (Tw.then_ (Tw.members fun _ => tw_mask ..) fun _ => .pure rfl) fun _ => .pure ⟨.rfl, rfl⟩
theorem tw_adapt (pair sent x) (s : Rounds Γ) : Tw (ρ₂ f) (fun r r' => HEq r.1 r'.1 ∧ r.2 = r'.2)
    (adapt i pair sent x s) (adapt i (f ∘ pair) sent (mv₁ f x) s) := by
  rcases x with (x | z) | x
  · exact Tw.maps .kept fun _ => ⟨.rfl, rfl⟩
  · exact .map (Tw.call (ρ := ρ₂ f) (.inl (.inr (.inl z)))) fun _ _ h => ⟨h, rfl⟩
  cases x with
  | join id S B =>
    refine Tw.then_ .kept fun u => ?_
    cases u
    · exact .pure ⟨.rfl, rfl⟩
    · exact Tw.then_ (Tw.each fun n => Tw.members fun l => (Tw.call (ρ := ρ₂ f) (.inl (.inr (.inr (.pads (pair l) id (min i l) (max i l) n))))).mono
        fun _ _ => eq_of_heq) fun _ => .pure ⟨.rfl, rfl⟩
  | enter id e =>
    simp only [mv₁, Sum.map_inr, id_eq, adapt, Ask.pool]
    cases s id
    · exact .pure ⟨.rfl, rfl⟩
    · exact Tw.then_ .kept fun _ => Tw.then_ (Tw.sample _) fun _ => Tw.then_ (Tw.sample _) fun _ => Tw.then_ .kept fun _ => Tw.then_ .kept fun _ =>
        .pure ⟨.rfl, rfl⟩
  | twist id n =>
    simp only [mv₁, Sum.map_inr, id_eq, adapt, Ask.pool]
    cases s id
    exacts [.pure ⟨.rfl, rfl⟩, Tw.maps .kept fun _ => ⟨.rfl, rfl⟩]
  | prove id n ct c o r =>
    simp only [mv₁, Sum.map_inr, id_eq, adapt, Ask.pool]
    cases s id
    exacts [.pure ⟨.rfl, rfl⟩, Tw.then_ .kept fun _ => Tw.maps .kept fun _ => ⟨.rfl, rfl⟩]
  | check id y =>
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [mv₁, Sum.map_inr, id_eq, adapt, Ask.pool]
    cases s id
    · exact .pure ⟨.rfl, rfl⟩
    · simp only [Option.elim_some]
      cases sent l
      exacts [.pure ⟨.rfl, rfl⟩, Tw.then_ .kept fun _ => Tw.maps .kept fun _ => ⟨.rfl, rfl⟩]
  | toss id | tag id | share id n =>
    simp only [mv₁, Sum.map_inr, id_eq, adapt, Ask.pool]
    cases s id <;> exact .pure ⟨.rfl, rfl⟩
theorem tw_next (tr pair) (p : Round Γ) (x) : Tw (ρ₂ f) Eq (p.next tr pair i x) (p.next tr (f ∘ pair) i x) := by
  cases x with
  | pool2 => exact .ite (Tw.then_ (Tw.members fun _ => .kept) fun _ => .pure rfl) (.pure rfl)
  | pool3 => exact Tw.then_ (Tw.members fun _ => .kept) fun _ => .ite (Tw.then_ .kept fun _ => Tw.then_ .kept fun _ => .pure rfl) (.pure rfl)
  | pool5 id secrets =>
    exact Tw.then_ (Tw.members fun _ => .kept) fun _ => .ite (Tw.then_ .kept fun _ => Tw.then_ (Tw.each fun _ => .kept) fun _ => Tw.then_ .kept fun v =>
      Tw.then_ (Tw.members fun l => (Tw.call (ρ := ρ₂ f) (.inl (.inr (.inr (.checkPad (pair l) id v (min i l) (max i l)))))).mono fun _ _ => eq_of_heq)
        fun _ => Tw.then_ (Tw.sample _) fun _ => Tw.then_ .kept fun _ => .pure rfl) (.pure rfl)
  | pool7 => exact Tw.then_ (Tw.members fun _ => .kept) fun _ => .pure rfl
  | _ => exact .pure rfl
theorem tw_outer (x) (s : State₂ Γ) : Tw (ρS f) (fun r r' => r' = (r.1, rk₂ f r.2)) (outer i x s) (outer i x (rk₂ f s)) := by
  let pool (s : State₂ Γ) (id : B32) (x : In₂ Γ) : Prog _ (Steps.Ans Γ) (Said₂ Γ × State₂ Γ) :=
    Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <| (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x
  have tp (id x) : Tw (ρS f) (fun r r' => r' = (r.1, rk₂ f r.2)) (pool s id x) (pool (rk₂ f s) id x) := by
    refine Tw.via (ρ := ρ₂ f) (fun y => Tw.call (ρ := ρS f) (.inl y)) ?_
    show Tw _ _ ((s.2 id).elim _ _) ((s.2 id).elim _ _)
    cases s.2 id
    · exact .pure rfl
    · exact Tw.then_ (Tw.maps .kept fun _ => rfl) fun _ => Tw.maps (tw_next ..) fun r => by cases r <;> rfl
  have inner (sent y) (s : State₂ Γ) := Tw.call (ρ := ρS f) (.inr (sent, y, s))
  rcases x with x | x
  · exact (inner _ _ s).map fun _ _ h => h ▸ rfl
  cases x with
  | pool2 | pool3 | pool4 | pool5 | pool6 => exact tp ..
  | pool7 => exact (tp ..).bind fun r _ h => h ▸ (inner _ _ r.2).map fun _ _ h => h ▸ rfl
  | _ => exact (inner _ _ s).map fun _ _ h => h ▸ rfl
theorem tw_proving {α : Type} (p : Code₃ Γ α) : Tw (ρ₃ f) Eq (proving p) (proving p) := .via_same (fun _ => .kept) p
theorem tw_argue (os y s) : Tw (ρ₃ f) (fun r r' => HEq r.1 r'.1 ∧ r.2 = r'.2) (argue i os y s) (argue i os (mv₂ f y) s) := by
  rcases y with (x | z) | y
  · exact Tw.maps .kept fun _ => ⟨.rfl, rfl⟩
  · exact .map (Tw.call (ρ := ρ₃ f) (.inl (.inr (.inl z)))) fun _ _ h => ⟨h, rfl⟩
  cases y with
  | take => exact Tw.maps .kept fun _ => ⟨.rfl, rfl⟩
  | commit => exact Tw.maps (tw_proving _) fun _ => ⟨.rfl, rfl⟩
  | prove r c radius =>
    refine Tw.maps ?_ fun _ => ⟨.rfl, rfl⟩
    cases s.1.2 r.1
    exacts [.pure rfl, tw_proving _]
  | verify r c =>
    show Tw _ _ ((os r.2.1).elim _ _) ((os r.2.1).elim _ _)
    cases os r.2.1
    exacts [.pure ⟨.rfl, rfl⟩, Tw.maps (tw_proving _) fun _ => ⟨.rfl, rfl⟩]
  | _ => exact .pure ⟨.rfl, rfl⟩

/-! ## With other draws -/
variable (D : Draws Γ.ρ Γ.R)
theorem tw_step₂ (run x) (s : State₂ Γ) (t) : Tw (ρ₂ f) (fun r r' => r'.1 = (r.1.1, rk₂ f r.1.2) ∧ r.2 = r'.2)
    (D.step₂ i run x s t) (D.step₂ i run x (rk₂ f s) t) := by
  refine Tw.serve (S := Eq) ?_ (tw_outer x s) rfl
  rintro (y | ⟨sent, y, s⟩) t _ rfl
  · exact (Tw.call (ρ := ρ₂ f) y).map fun _ _ h => ⟨h, rfl⟩
  · refine (Tw.serve (ρ := ρ₁ f) (S := Eq) (fun x s _ e => by subst e; exact tw_adapt _ _ x s) (Tw.serve (S := fun s s' => s' = (rkV f s.1, s.2))
      (fun x s _ e => by subst e; exact tw_operate D x s) (tw_control run y _) rfl) rfl).map ?_
    rintro ⟨⟨a, v⟩, b⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
/-- The state of a party with other keys. -/
def rk₃ (f : B32 → B32) (s : D.scheme.State) : D.scheme.State := ((rk₂ f s.1.1, s.1.2), s.2)
theorem tw_step (run x c) (s : D.scheme.State) : Tw (ρ₃ f) (fun r r' => r' = (r.1, rk₃ D f r.2))
    (D.scheme.step i run x c s) (D.scheme.step i run x c (rk₃ D f s)) := by
  refine .ite (.pure rfl) ((Tw.serve (S := Eq) (fun y s _ e => by subst e; exact tw_argue _ y s) (tw_step₂ D run _ _ _) rfl).map ?_)
  rintro ⟨⟨a, v⟩, b⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

/-! ## On streams -/
variable {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} (u : Streams.Supply N)
abbrev ρ₅ (f : B32 → B32) (N : Tapes P.draws) :=
  Rn.of (Two (Streams.Hashes₅ N) fun x : Ask₃ Γ => x.1.Ans) (Sum.map (Sum.map (mvO f) id) id)
theorem tw_operate₅ (x) (s : (Vault Γ × P.draws.Store) × ℕ) : Tw (ρ₁ f) (fun r r' => HEq r.1 r'.1 ∧ r'.2 = ((rkV f r.2.1.1, r.2.1.2), r.2.2))
    (Streams.operate u k i x s) (Streams.operate u k i (mv₀ f x) ((rkV f s.1.1, s.1.2), s.2)) := by
  obtain ⟨⟨s, t⟩, m⟩ := s
  have rest (x) := (tw_operate (f := f) (k := k) (i := i) P.draws x (s, t)).map (f := fun r => (r.1, r.2, m)) (f' := fun r => (r.1, r.2, m))
    (Rel' := fun r r' => HEq r.1 r'.1 ∧ r'.2 = ((rkV f r.2.1.1, r.2.1.2), r.2.2)) fun _ _ h => ⟨h.1, by rw [h.2]⟩
  cases x with
  | join id S B => exact ((tw_operate P.draws (.join id S B) (s, t)).feed _ 0).map fun _ _ h => ⟨h.1, by rw [h.2]⟩
  | commit id S b =>
    refine Tw.then_ (Tw.each fun _ => Tw.maps .kept fun _ => rfl) fun _ => Tw.then_ (Tw.sample _) fun y => Tw.then_ .kept fun _ =>
      Tw.then_ (Tw.each fun n => ?_) fun _ => .pure ⟨.rfl, rfl⟩
    cases y.2 n
    exacts [.pure rfl, Tw.maps .kept fun _ => rfl]
  | score id S n c =>
    refine Tw.then_ .kept fun E => ?_
    cases E <;> cases t.listed (id, n) <;> cases t.drawn (id, n) <;> exact .pure ⟨.rfl, rfl⟩
  | hash x => exact rest (.hash x)
  | ora z => exact rest (.ora z)
  | tag id => exact rest (.tag id)
  | «open» id b v => exact rest (.open id b v)
  | prove id n ct c o => exact rest (.prove id n ct c o)
  | check id y => exact rest (.check id y)
  | respond id S n ct c os => exact rest (.respond id S n ct c os)
theorem tw_streams₂ (run x) (s : State₂ Γ) (t) : Tw (ρ₂ f) (fun r r' => r'.1 = (r.1.1, rk₂ f r.1.2) ∧ r.2 = r'.2)
    (Streams.step₂ u i run x s t) (Streams.step₂ u i run x (rk₂ f s) t) := by
  refine Tw.serve (S := Eq) ?_ ((tw_outer x s).feed _ 0) rfl
  rintro (y | ⟨sent, y, s⟩) t _ rfl
  · exact (Tw.call (ρ := ρ₂ f) y).map fun _ _ h => ⟨h, rfl⟩
  · refine (Tw.serve (ρ := ρ₁ f) (S := Eq) (fun x s _ e => by subst e; exact (tw_adapt _ _ x s).feed _ 0) (Tw.serve (S := fun s s' => s' = ((rkV f s.1.1, s.1.2), s.2))
      (fun x s _ e => by subst e; exact tw_operate₅ u x s) (tw_control run y _) rfl) rfl).map ?_
    rintro ⟨⟨a, v⟩, b⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
theorem tw_raised {α β : Type} {Rel : α → β → Prop} {p : Calls₃ Γ α} {p' : Calls₃ Γ β} (h : Tw (ρ₃ f) Rel p p') :
    Tw (ρ₅ f N) Rel (Streams.raised N p) (Streams.raised N p') :=
  h.via fun | .inl y => Tw.call (ρ := ρ₅ f N) (.inl (.inl y)) | .inr y => Tw.call (ρ := ρ₅ f N) (.inr y)
theorem tw_argue₅ (os y s) : Tw (ρ₅ f N) (fun r r' => HEq r.1 r'.1 ∧ r.2 = r'.2) (Streams.argue u i os y s) (Streams.argue u i os (mv₂ f y) s) := by
  have rest (y) := tw_raised (N := N) ((tw_argue (f := f) (i := i) os y s).feed (fun _ => u.start) 0)
  rcases y with y | y
  · exact rest (.inl y)
  cases y with
  | commit id e => exact Tw.then_ (Tw.each fun _ => .kept) fun _ => tw_raised (((tw_argue os (.inr (.commit id e)) s).feed _ 0).feed _ 0)
  | make id S B l n => exact rest (.inr (.make id S B l n))
  | take id S B => exact rest (.inr (.take id S B))
  | bind r e => exact rest (.inr (.bind r e))
  | accept r => exact rest (.inr (.accept r))
  | prove r c radius => exact rest (.inr (.prove r c radius))
  | verify r c => exact rest (.inr (.verify r c))
omit u in
theorem tw_step₅ (run x c) (s : (Streams.scheme N).State) : Tw (ρ₅ f N) (fun r r' => r' = (r.1, rk₃ P.draws f r.2))
    ((Streams.scheme N).step i run x c s) ((Streams.scheme N).step i run x c (rk₃ P.draws f s)) := by
  refine .ite (.pure rfl) (Tw.then_ ?_ fun u =>
    (Tw.serve (S := Eq) (fun y s _ e => by subst e; exact tw_argue₅ u _ y s) (tw_streams₂ u run _ _ _) rfl).map ?_)
  · generalize x.map id (·.1) = y
    rcases y with y | y
    · exact .pure rfl
    · cases y <;> first | exact .pure rfl | exact Tw.maps .kept fun _ => rfl
  · rintro ⟨⟨a, v⟩, b⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨rfl, rfl⟩, rfl⟩
    rfl

end Glaze.Game.OnKeys
