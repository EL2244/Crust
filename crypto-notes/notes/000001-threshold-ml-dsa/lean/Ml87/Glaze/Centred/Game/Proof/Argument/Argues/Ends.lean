import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Hosts
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Ends` at the constants of ML-DSA-87.
/-! # The end of a step in the reduction -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {C : Finset (Party Γ.ρ)} {k : Public} {i : Party Γ.ρ} {run Qa Qs Qr : ℕ}

attribute [local irreducible] each in
theorem only_control (x l) : Only (fun _ => True) (control (Γ := Γ) k i run x l) := by
  have d (pk m) : Only (fun _ => True) (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
  rcases x with t | x
  · cases t <;> trivial
  cases x <;> rw [control] <;> repeat' first
    | exact True.intro | exact d .. | exact only_steer (fun _ => trivial) .. | exact Only.call trivial | split
    | refine only_members fun _ => ?_ | refine Only.each fun _ => ?_ | refine Only.bind ?_ fun _ => ?_
  rename_i c; cases c
  · trivial
  · exact Only.call trivial
theorem only_echo (r : Rounds Γ) (y x) : Only IsOracle (echo r y x) := by cases x <;> first | exact True.intro | exact Only.call trivial
theorem only_follow (r : Rounds Γ) (x y) : Only IsOracle (follow k r x y) := by
  cases x <;> cases y <;> try exact True.intro
  rename_i id _ _
  simp only [follow]; cases r id
  · trivial
  · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
theorem only_claim (s : State₂ Γ) (id b l ℓ) : Only IsOracle (claimOf s id b l ℓ) := by
  unfold claimOf; split
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
theorem eval_claim {t : State₂ Γ} {id b q x ct n c os} (e : t.2 id = some q) (e' : t.1.2.1.pools id = some x) (st : x.stage b = .proved ct n c os)
    (l ℓ) : Hop.eval (asMoves g) (claimOf t id b l ℓ) = some (q, claimAt g q l (q.order.number b n) ct c (os l) ℓ) := by
  simp only [claimOf, e, e', Option.map_some, st]; rfl

abbrev Outer (Γ : Setting) := Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Desk Γ
abbrev Reply (Γ : Setting) := Option ((Said₂ Γ × Option Opening) × List (Note (types Γ)))
/-- The step itself, and what the reduction does after it. -/
def rest (k : Public) (i : Party Γ.ρ) (run : ℕ) (w : Log (scheme₂ Γ)) (st : Party Γ.ρ → State₂ Γ) (u : In₂ Γ × Desk Γ) :
    OnBoard Γ (Reply Γ × Outer Γ) := do
  let y := (← move₂ (.step i run (.inr u.1))).elim (.inner .refused) (·.1)
  let l ← u.1.inner.elim (pure (st i).1.2.1) fun x => (·.2) <$> (control k i run (.inr x) (st i).1.2.1).via (echo (st i).2 y)
  let s : State₂ Γ := (((st i).1.1, l, (st i).1.2.2), ← follow k (st i).2 u.1 y)
  let (o, d) ← after i s u.2 u.1 y
  pure (some ((y, o), []), w.add (.step i run (.inr u.1) y []), update st i s, d)
theorem extractor_step (x os w st d) : extractor C Qa Qs Qr k (.step i run (.inr (x, os))) (w, st, d) =
    if i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows w i run (.inr x) then
      before i (st i) os d (if Empty₃ (Γ := Γ) (.inr (x, os)) then .pool1 0 ∅ 0 else x) >>= rest k i run w st
    else pure (none, w, st, d) := rfl
def afterLaw (g : Fixed Γ) (i : Party Γ.ρ) (s : State₂ Γ) (d : Desk Γ) : In₂ Γ → Said₂ Γ → PMF (Option Opening × Desk Γ)
  | .pool1 id _ B, .line own => (shut (d.made (id, i, own.1) B.shape)).map (none, ·)
  | .prove id b _ _, .proved _ ℓ => (Hop.eval (asMoves g) (claimOf s id b i ℓ)).elim (.pure (none, d)) fun c => shut (d.opening id i c.2.shown)
  | _, _ => .pure (none, d)
theorem law_after (s d x y c) : lawWith (game₂ g Qa Qs Qr) (after i s d x y) c = (afterLaw g i s d x y).map (·, c) := by
  cases x <;> cases y <;> try exact (PMF.pure_map (·, c) _).symm
  · simp only [after, afterLaw, lawWith_map, law_made, PMF.map_comp]; rfl
  · simp only [after, afterLaw, lawWith_seq, law_only g Qa Qs Qr (only_claim ..), PMF.pure_bind]
    cases Hop.eval (asMoves g) (claimOf ..)
    · exact (PMF.pure_map (·, c) _).symm
    · exact law_opening ..
variable (g k i run) (w log : Log (scheme₂ Γ)) (st state : Party Γ.ρ → State₂ Γ)
/-- The reply and all states after a step on the input `x`. -/
def ending (x : In₂ Γ) (r : Said₂ Γ × State₂ Γ) (a : Option Opening × Desk Γ) (z : Ideal Γ) : (Reply Γ × Outer Γ) × Config (scheme₂ Γ) :=
  ((some ((r.1, a.1), []), w.add (.step i run (.inr x) r.1 []), update st i (track g i k run (.inr x) r.1 (st i)), a.2),
    ⟨log.add (.step i run (.inr x) r.1 []), update state i r.2, z⟩)
variable {g k i run w log st state}
theorem law_rest (bad : log.Corrupt = (· ∈ C)) (hi : i ∉ C) {x} (al : (model₂ Γ Qa Qs Qr).allows log i run (.inr x)) (d z) :
    lawWith (game₂ g Qa Qs Qr) (rest k i run w st (x, d)) ⟨log, state, z⟩ = (lawWith (asked C i) (stepAt g i run (.inr x) (state i)) z).bind
      fun r => (afterLaw g i (track g i k run (.inr x) r.1.1 (st i)) d x r.1.1).map fun a => ending g k i run w log st state x r.1 a r.2 := by
  have led (y c) : lawWith (game₂ g Qa Qs Qr) (x.inner.elim (pure (st i).1.2.1) fun x =>
      (·.2) <$> (control k i run (.inr x) (st i).1.2.1).via (echo (st i).2 y)) c = .pure ((track g i k run (.inr x) y (st i)).1.2.1, c) := by
    simp only [track]; cases x.inner
    · rfl
    · simp only [Option.elim_some, lawWith_map, law_only g Qa Qs Qr ((only_control ..).via fun x _ => only_echo _ _ x), PMF.pure_map]
  rw [rest, lawWith_seq, law_move g i Qa Qs Qr bad, if_pos ⟨hi, al, nofun⟩, PMF.bind_map]
  congr 1; funext r
  simp only [Function.comp, lawWith_seq, led, PMF.pure_bind, law_only g Qa Qs Qr (only_follow ..), law_after, PMF.bind_map]
  rfl

/-- The simulator holds the trees of each pool that the party has joined. -/
def Faces (d : Desk Γ) (i : Party Γ.ρ) (t : State₂ Γ) : Prop := ∀ id p, t.2 id = some p →
  ∃ m, d.faked (id, i) = some m ∧ m.tree.top = p.own.1 ∧ m.B = p.order.shape ∧ ∀ b < p.order.blocks, m.block b ≠ none
theorem Faces.keep {d d' : Desk Γ} {t x y} (h : Faces d i t) (e : d'.faked = d.faked) (n : ∀ id S B own, x = .pool1 id S B → y ≠ .line own) :
    Faces d' i (track g i k run (.inr x) y t) := by
  have same : Faces d' i t := fun id p m => e ▸ h id p m
  have change (id : B32) (f : Round Γ → Round Γ) (hf : ∀ p, (f p).own = p.own ∧ (f p).order = p.order) (a) :
      Faces d' i (a, update t.2 id ((t.2 id).map f)) := fun id' p m => by
    by_cases e' : id' = id
    · subst e'
      obtain ⟨q, e₁, rfl⟩ := Option.map_eq_some_iff.1 ((update_self id' _ t.2).symm.trans m)
      rw [(hf q).1, (hf q).2]; exact same id' q e₁
    · exact same id' p ((update_of_ne e' ..).symm.trans m)
  cases x <;> cases y <;> first | exact same | (refine change _ _ ?_ _; exact fun _ => ⟨rfl, rfl⟩) | exact (n _ _ _ _ rfl rfl).elim | skip
  rename_i id _ _
  simp only [track, follow]
  obtain q | ⟨p, q⟩ := Option.eq_none_or_eq_some (t.2 id) <;> rw (occs := [1]) [q]
  · exact same
  · refine change _ _ ?_ _; exact fun _ => ⟨rfl, rfl⟩
variable (g k i run w log st state) in
/-- The relation at the end of a step on `x`, which began with the simulator `d`. -/
def Ends (x : In₂ Γ) (d : Desk Γ) (r : (Said₂ Γ × State₂ Γ) × Near Γ) (r' : (Reply Γ × Outer Γ) × Config (scheme₂ Γ)) : Prop :=
  ∃ x', Like x x' ∧ track g i k run (.inr x') r.1.1 (st i) = track g i k run (.inr x) r.1.1 (st i) ∧
    r' = ending g k i run w log st state x' r.1 (r.2.1.2, r.2.2.1) (merge r.2.1.1 r.2.2.2) ∧
    Faces r.2.2.1 i (track g i k run (.inr x) r.1.1 (st i)) ∧ ∀ id l, l ≠ i → r.2.2.1.faked (id, l) = d.faked (id, l)
variable (g C k i run Qa Qs Qr w log st state) in
/-- The claim on one step. -/
def Claim (os : Party Γ.ρ → Option Opening) (x : In₂ Γ) (z : Ideal Γ) (d : Desk Γ) (b : Ideal Γ) : Prop :=
  Tied (Ends g k i run w log st state x d) (lawWith (loose C i os) (stepAt g i run (.inr x) (state i)) ((z, none), d, b))
    (lawWith (game₂ g Qa Qs Qr) (before i (st i) os d x >>= rest k i run w st) ⟨log, state, merge z b⟩)
variable (C k i run Qa Qs Qr log st state) in
/-- What holds before a step. -/
structure Begins (x : In₂ Γ) (z : Ideal Γ) (n : Noted Γ) (d : Desk Γ) : Prop where
  bad : log.Corrupt = (· ∈ C)
  honest : i ∉ C
  allows : ∀ x', Like x x' → (model₂ Γ Qa Qs Qr).allows log i run (.inr x')
  sound : Sound i k (state i) (z, n)
  sized : Sized (z, n)
  shadow : Shadow (state i) (st i)
  faces : Faces d i (st i)
variable {x : In₂ Γ} {z b : Ideal Γ} {n : Noted Γ} {d : Desk Γ} {os : Party Γ.ρ → Option Opening}
/-- A step that calls neither coins nor board. -/
theorem Begins.quiet (h : Begins C k i run Qa Qs Qr log st state x z n d) {x'} (like : Like x x')
    (pre : lawWith (game₂ g Qa Qs Qr) (before i (st i) os d x) ⟨log, state, merge z b⟩ = .pure ((x', d), ⟨log, state, merge z b⟩))
    (tr : ∀ y, track g i k run (.inr x') y (st i) = track g i k run (.inr x) y (st i))
    (same : stepAt g i run (.inr x') (state i) = stepAt g i run (.inr x) (state i))
    (q : Quiet (fun r => ¬ Special (.inr x) ∨ r.1 = .inner .refused) (stepAt g i run (.inr x) (state i))) :
    Claim g C k i run Qa Qs Qr w log st state os x z d b := by
  obtain ⟨μ, hμ, e⟩ := q.law
  rw [Claim, lawWith_seq, pre, PMF.pure_bind, law_rest h.bad h.honest (h.allows _ like), same, e, e, PMF.bind_map]
  refine Tied.both μ fun r hr => ?_
  have : afterLaw g i (track g i k run (.inr x') r.1 (st i)) d x' r.1 = .pure (none, d) := by
    obtain m | m := hμ r hr
    · obtain rfl | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ := like
      · cases x' <;> first | rfl | exact (m trivial).elim
      all_goals exact (m trivial).elim
    · rw [m]; cases x' <;> rfl
  simp only [Function.comp, this, PMF.pure_map]
  refine Coupled.pure ⟨x', like, tr _, rfl, h.faces.keep rfl fun _ _ _ _ e m => ?_, fun _ _ _ => rfl⟩
  subst e
  exact (hμ r hr).elim (· trivial) fun m' => by cases m'.symm.trans m
theorem Begins.calm (h : Begins C k i run Qa Qs Qr log st state x z n d) (hx : ¬ Special (.inr x)) :
    Claim g C k i run Qa Qs Qr w log st state os x z d b :=
  h.quiet (.inl rfl) (by cases x <;> first | rfl | exact (hx trivial).elim) (fun _ => rfl) rfl
    ((Host.calm h.sound h.sized hx).mono fun _ _ => .inl hx)

end Glaze.Game.Argument.Host
