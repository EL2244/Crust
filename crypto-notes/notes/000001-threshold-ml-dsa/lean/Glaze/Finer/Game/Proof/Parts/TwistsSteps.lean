import Glaze.Finer.Game.Proof.Parts.TwistsStand
-- A copy of `Glaze.Game.Proof.Parts.TwistsSteps` for cells of 11 bits and more signers.
/-! # A move reads only the twists that it may read -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
variable {Γ : Setting} {W : Point Γ → Option (Twist Γ.R)} {F : Point Γ → Prop} (C : Finset (Party Γ.ρ))

/-- A step over the check whose reads lie in `F`. -/
def Calm (F : Point Γ → Prop) : Inner Γ → Prop
  | (_, .inr (.answer id b), s) => Ripe s id b → Covers F s.2 id b
  | (sent, .inr (.prove id b ..), s) => sent = (fun _ => none) ∧ (Ripe s id b → Covers F s.2 id b)
  | (sent, _, _) => sent = fun _ => none
theorem fits_next (tr pair i) (p : Round Γ) (x) : Within (Fits F) (p.next tr pair i x) := by
  cases x
  case pool2 =>
    refine .ite (Within.bind (within_members fun _ => ?_) fun _ => .done) .done
    exact .ask trivial fun _ => .ret
  case pool3 =>
    refine Within.bind (within_members fun _ => ?_) fun _ => .ite ?_ .done
    exacts [.ask trivial fun _ => .ret, .ask trivial fun _ => .ask trivial fun _ => .ret]
  case pool5 =>
    refine Within.bind (within_members fun _ => ?_) fun _ => .ite (.ask trivial fun _ => Within.bind (.each fun _ => ?_) fun _ =>
      .ask trivial fun _ => Within.bind (within_members fun _ => ?_) fun _ => .draw fun _ => .ask trivial fun _ => .ret) .done
    all_goals exact .ask trivial fun _ => .ret
  case pool7 =>
    refine Within.bind (within_members fun _ => ?_) fun _ => .done
    exact .ask trivial fun _ => .ret
  all_goals exact .done
theorem calm_outer (i) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (hp : ∀ id b k os, x = .inr (.prove id b k os) → Ripe s id b → Covers F s.2 id b)
    (ha : ∀ id b r, x = .inr (.answer id b r) → Ripe s id b → Covers F s.2 id b) : Within (Sum.elim (Fits F) (Calm F)) (outer i x s) := by
  have pool (id : B32) (y : In₂ Γ) : Within (Sum.elim (Fits F) (Calm F)) (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i y) := by
    refine Within.via (G := Fits F) (fun y h => ?_) ?_
    · exact .ask (x := Sum.inl y) h fun _ => .ret
    cases s.2 id
    exacts [.done, .ask trivial fun _ => (fits_next ..).map _]
  rcases x with t | x
  · exact .ask rfl fun _ => .ret
  cases x
  case pool2 | pool3 | pool4 | pool5 | pool6 => exact pool ..
  case pool7 => exact (pool ..).bind fun _ => .ask rfl fun _ => .ret
  case prove => exact .ask ⟨rfl, hp _ _ _ _ rfl⟩ fun _ => .ret
  case answer => exact .ask (ha _ _ _ rfl) fun _ => .ret
  all_goals exact .ask rfl fun _ => .ret
theorem relay_rounds (i run pair sent x) (y : Op Γ) (s : Rounds Γ × Stand Γ) {id b} (h : Near id b y) :
    Twin (fun a a' => a = a' ∧ a.2.1 = s.1) (relay C i run pair sent x y s) (relay C i run pair sent x y s) := by
  cases y
  case check id y =>
    obtain ⟨n, l, ct, c, o⟩ := y
    have : Twin (fun a a' => a = a' ∧ a.2 = s.1) (adapt i pair sent (.inr (.check id (n, l, ct, c, o))) s.1)
        (adapt i pair sent (.inr (.check id (n, l, ct, c, o))) s.1) := by
      simp only [adapt, Ask.pool]
      cases s.1 id
      · exact .pure ⟨rfl, rfl⟩
      · dsimp only
        cases sent l
        exacts [.pure ⟨rfl, rfl⟩, .after _ fun _ => .both _ fun _ => ⟨rfl, rfl⟩]
    exact (this.served _ _).map fun _ _ e => ⟨by rw [e.1], e.2⟩
  case prove =>
    simp only [relay]
    split
    · refine .after _ fun _ => .after _ fun _ => ?_
      split
      exacts [.pure ⟨rfl, rfl⟩, .after _ fun _ => .pure ⟨rfl, rfl⟩]
    · exact .pure ⟨rfl, rfl⟩
  case respond =>
    simp only [relay]
    split
    · exact .after _ fun _ => .after _ fun _ => .both _ fun _ => by split <;> exact ⟨rfl, rfl⟩
    · exact .pure ⟨rfl, rfl⟩
  all_goals exact h.elim
theorem twin_control (k i run pair) (y : Inner Γ) (hy : Calm F y) {g g₀ : Stand Γ} (h : Tied W F g g₀) :
    Twin (fun a b => a.1 = b.1 ∧ Tied₂ W F a.2 b.2) ((control k i run y.2.1 y.2.2.1.2.1).serve (relay C i run pair y.1 y.2.1) (y.2.2.2, g))
      ((control k i run y.2.1 y.2.2.1.2.1).serve (relay C i run pair y.1 y.2.1) (y.2.2.2, g₀)) := by
  obtain ⟨sent, x, s⟩ := y
  have near {id b} (c : Covers F s.2 id b) (w : Within (Near id b) (control k i run x s.1.2.1)) :
      Twin (fun a b => a.1 = b.1 ∧ Tied₂ W F a.2 b.2) ((control k i run x s.1.2.1).serve (relay C i run pair sent x) (s.2, g))
        ((control k i run x s.1.2.1).serve (relay C i run pair sent x) (s.2, g₀)) := by
    refine (Twin.serve (t := fun u v => Tied₂ W F u v ∧ u.1 = s.2) (fun y u v hy e => ?_) w (u := (s.2, g)) (v := (s.2, g₀)) ⟨⟨rfl, h⟩, rfl⟩).mono fun _ _ e => ⟨e.1, e.2.1⟩
    refine ((twin_relay C i run pair sent x y u v e.1 ?_ ?_ ?_).left (relay_rounds C i run pair sent x y u hy)).mono
      fun _ _ j => ⟨j.1.1, j.1.2, j.2.trans e.2⟩
    · rintro _ _ l _ _ _ rfl - p hp; obtain ⟨rfl, k, rfl⟩ := hy; exact c p (e.2 ▸ hp) l k
    · rintro _ _ _ _ _ rfl - p hp; obtain ⟨rfl, k, rfl⟩ := hy; exact c p (e.2 ▸ hp) i k
    · rintro _ _ _ _ _ _ rfl - p hp l; obtain ⟨rfl, k, rfl⟩ := hy; exact c p (e.2 ▸ hp) l k
  have far (e : sent = fun _ => none) (a : ¬ ∃ id b k os, x = .inr (.prove id b k os)) (a' : ¬ ∃ id b, x = .inr (.answer id b)) :
      Twin (fun a b => a.1 = b.1 ∧ Tied₂ W F a.2 b.2) ((control k i run x s.1.2.1).serve (relay C i run pair sent x) (s.2, g))
        ((control k i run x s.1.2.1).serve (relay C i run pair sent x) (s.2, g₀)) :=
    Twin.serve (fun y u v _ j => twin_relay C i run pair sent x y u v j (fun _ _ _ _ _ _ _ n => absurd (e ▸ rfl) n)
      (fun _ _ _ _ _ _ m => absurd m a) fun _ _ _ _ _ _ _ m => absurd m a') (.all _) ⟨rfl, h⟩
  rcases x with t | x
  · exact far hy nofun nofun
  cases x
  case prove id b n os =>
    by_cases r : Ripe s id b
    · exact near (hy.2 r) (near_prove ..)
    · rw [show control k i run (.inr (.prove id b n os)) s.1.2.1 = pure (.refused, s.1.2.1) by
        simp only [control]
        split
        · next p e => split <;> first | rfl | (next e' => exact absurd ⟨p, e, by rw [e']⟩ r)
        · rfl]
      exact .pure ⟨rfl, rfl, h⟩
  case answer id b =>
    by_cases r : Ripe s id b
    · exact near (hy r) (near_answer ..)
    · rw [show control k i run (.inr (.answer id b)) s.1.2.1 = pure (.refused, s.1.2.1) by
        simp only [control]
        split
        · next p e => split <;> first | rfl | (next e' => exact absurd ⟨p, e, by rw [e']⟩ r)
        · rfl]
      exact .pure ⟨rfl, rfl, h⟩
  all_goals exact far hy nofun nofun
theorem twin_standing (Qa Qs Qr k) (x : Move (scheme₂ Γ)) (w st) {g g₀ : Stand Γ} (h : Tied W (· ∈ mayRead st x) g g₀) :
    Twin (fun a b => a.1 = b.1 ∧ b.2 = (a.2.1, a.2.2.1, patch W a.2.2.2)) (standing C Qa Qs Qr k x (w, st, g)) (standing C Qa Qs Qr k x (w, st, g₀)) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · refine (twin_below C none (.inl y) g g₀ ?_ h).map fun _ _ e => ⟨e.1, congrArg (w, st, ·) e.2.1⟩
    rcases y with _ | _ | z
    exacts [trivial, trivial, by cases z <;> first | trivial | exact List.mem_singleton_self _]
  · simp only [standing]
    split
    swap; · exact .pure ⟨rfl, congrArg (w, st, ·) h.1⟩
    have cover {id b} (e : mayRead st (.step i run x) = if Ripe (st i) id b then ((st i).2 id).elim [] fun p =>
        (List.finRange Γ.ρ.N).flatMap fun l => (List.finRange Γ.ρ.K).map fun k => (p.seed, l, number b k) else []) (r : Ripe (st i) id b) :
        Covers (· ∈ mayRead st (.step i run x)) (st i).2 id b := fun p hp l k => by
      rw [e, if_pos r, show (st i).2 id = some p from hp]
      exact List.mem_flatMap.2 ⟨l, List.mem_finRange l, List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩⟩
    refine (Twin.serve (t := Tied W _) (fun y u v hy e => ?_) (calm_outer (F := (· ∈ mayRead st (.step i run x))) i x (st i) (by rintro _ _ _ _ rfl; exact cover rfl)
      (by rintro _ _ _ rfl; exact cover rfl)) h).bind fun ⟨⟨y, s⟩, z⟩ ⟨_, z₀⟩ ⟨e, j⟩ => ?_
    · rcases y with y | ⟨sent, x, s⟩
      · exact twin_below C _ y u v hy e
      · exact (twin_ahead i run x e).bind fun _ _ e => (twin_control C k i run _ (sent, x, s) hy e).map fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨a, b, c⟩ => by
          cases a; cases b; exact ⟨rfl, c⟩
    cases e
    dsimp only at j ⊢
    split
    · refine Twin.bind (r := fun a b => b = patch W a) ?_ fun _ _ e => .pure ⟨rfl, congrArg (_, _, ·) e⟩
      generalize s.2 _ = o
      cases o
      exacts [.pure j.1, (twin_complete C _ _ _ _ j).mono fun _ _ e => e.1]
    · exact .pure ⟨rfl, congrArg (_, _, ·) j.1⟩
  · exact .pure ⟨rfl, congrArg (w, st, ·) h.1⟩
  · simp only [standing]
    split
    exacts [(twin_below C c (.inr x) g g₀ trivial h).map fun _ _ e => ⟨congrArg some e.1, congrArg (w, st, ·) e.2.1⟩, .pure ⟨rfl, congrArg (w, st, ·) h.1⟩]

end Glaze.Game.OnParts
