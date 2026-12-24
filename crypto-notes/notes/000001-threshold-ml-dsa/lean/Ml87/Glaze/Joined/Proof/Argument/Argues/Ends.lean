import Ml87.Glaze.Joined.Proof.Argument.Argues.Hosts
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Ends` at the constants of ML-DSA-87.
/-! # The end of a step in the reduction -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {C : Finset (Party Γ.ρ)} {k : Public} {i : Party Γ.ρ} {run Qa Qs : ℕ}

attribute [local irreducible] each in
theorem only_control (x l) : Only (fun _ => True) (control (Γ := Γ) k i run x l) := by
  have d (pk m) : Only (fun _ => True) (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
  rcases x with t | x
  · cases t <;> trivial
  cases x <;> rw [control] <;> repeat' first
    | exact True.intro | exact d .. | exact only_steer (fun _ => trivial) .. | exact only_rebound (fun _ => trivial) .. | exact Only.call trivial | split
    | refine only_among fun _ _ => ?_ | refine Only.each fun _ => ?_ | refine Only.bind ?_ fun _ => ?_ | refine Only.map ?_
    | (show Only _ (Option.elim ?c _ _); cases ?c <;> dsimp only [Option.elim]) | dsimp only
theorem only_echo (r : Rounds Γ) (y x) : Only IsOracle (echo (S := S) r y x) := by cases x <;> first | exact True.intro | exact Only.call trivial
theorem only_follow (r : Rounds Γ) (x y) : Only IsOracle (follow (S := S) k r x y) := by
  cases x <;> rcases y with y | y | y | y | y <;> try exact True.intro
  · rename_i id _ _
    simp only [follow]; cases r id
    · trivial
    · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  · cases y <;> trivial
theorem law_pool (z c) : lawWith (game₂ (S := S) g Qa Qs) (onPool z) c = .pure (at₂ g z, c) := law_only g Qa Qs (p := onPool z) ⟨trivial, fun _ => trivial⟩ c
theorem law_claim (p : Round Γ) (x c) : lawWith (game₂ (S := S) g Qa Qs) (p.claim onPool x) c = .pure (claimAt g p x, c) :=
  law_only g Qa Qs (p := p.claim onPool x) ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩ c

abbrev Reply (Γ : Setting) := Option (Said₃ Γ × List (Note (types Γ)))
/-- The step itself, and what the reduction does after it. -/
def rest (k : Public) (i : Party Γ.ρ) (run : ℕ) (w : Log (scheme₂ Γ realTest S)) (st : Party Γ.ρ → State₂ Γ) (u : In₂ Γ × Desk Γ) :
    OnBoard S (Reply Γ × Outer S) := do
  let y := (← move₂ (.step i run (.inr u.1))).elim (.inner .refused) (·.1)
  let l ← u.1.inner.elim (pure (st i).1.2.1) fun x => (·.2) <$> (control k i run (.inr x) (st i).1.2.1).via (echo (st i).2 y)
  let s : State₂ Γ := (((st i).1.1, l, (st i).1.2.2), ← follow k (st i).2 u.1 y)
  let (o, d) ← afterStep i s u.2 u.1 y
  pure (some ((y, o), []), w.add (.step i run (.inr u.1) y []), update st i s, d)
theorem extractor_step (x os w st d) : extractor (S := S) C Qa Qs k (.step i run (.inr (x, os))) (w, st, d) =
    if i ∉ C ∧ (model₂ Γ realTest S Qa Qs).allows w i run (.inr x) then beforeStep i (st i) os d x >>= rest k i run w st else pure (none, w, st, d) := rfl
def afterLaw (g : Fixed Γ) (i : Party Γ.ρ) (s : State₂ Γ) (d : Desk Γ) : In₂ Γ → Said₂ Γ → PMF (Option Evidence × Desk Γ)
  | .list id _ B, .listed own => (shut (d.made id i B.K (own.nodes, own.key))).map (none, ·)
  | .link id _, .links _ tie => (s.2 id).elim (.pure (none, d)) fun p =>
      (shut (d.tying id i ⟨p.seed, at₂ g (.tie p.seed i), tie⟩)).map fun r => (r.1.map .inr, r.2)
  | .prove id b .., .proved _ τ => match s.2 id, (s.1.2.1.pools id).map fun h : Held Γ => h.stage b with
    | some p, some (Stage.proved ct k x scores ℓ) =>
      (shut (d.opening id i (claimAt g p ⟨p.order.number b k, i, ct, x, scores i, ℓ⟩).shown τ)).map fun r => (r.1.map .inl, r.2)
    | _, _ => .pure (none, d)
  | _, _ => .pure (none, d)
theorem law_after (s d x y c) : lawWith (game₂ (S := S) g Qa Qs) (afterStep i s d x y) c = (afterLaw g i s d x y).map (·, c) := by
  cases x <;> cases y <;> try exact (PMF.pure_map (·, c) _).symm
  · simp only [afterStep, afterLaw, lawWith_map, law_made, PMF.map_comp]; rfl
  · simp only [afterStep, afterLaw]
    cases s.2 _
    · exact (PMF.pure_map (·, c) _).symm
    · rw [Option.elim_some, lawWith_seq, law_pool]
      simp only [Option.elim_some, PMF.pure_bind, lawWith_map, law_tying, PMF.map_comp]; rfl
  · simp only [afterStep, afterLaw]
    split
    · simp only [*, lawWith_seq, law_claim, PMF.pure_bind, lawWith_map, law_opening, PMF.map_comp]; rfl
    · split
      · exact (‹∀ _ _ _ _ _ _, _ → _ → False› _ _ _ _ _ _ ‹_› ‹_›).elim
      · exact (PMF.pure_map (·, c) _).symm
variable (g k i run) (w log : Log (scheme₂ Γ realTest S)) (st state : Party Γ.ρ → State₂ Γ)
/-- The reply and all states after a step on the input `x`. -/
def ending (x : In₂ Γ) (r : Said₂ Γ × State₂ Γ) (a : Option Evidence × Desk Γ) (z : Ideal S) : (Reply Γ × Outer S) × Game₂ S :=
  ((some ((r.1, a.1), []), w.add (.step i run (.inr x) r.1 []), update st i (track g i S k run (.inr x) r.1 (st i)), a.2),
    ⟨log.add (.step i run (.inr x) r.1 []), update state i r.2, z⟩)
/-- The law of the end of a step whose code is `p`. -/
def closing (C : Finset (Party Γ.ρ)) (x : In₂ Γ) (p : Asks Γ (Said₂ Γ × State₂ Γ)) (d : Desk Γ) (z : Ideal S) : PMF ((Reply Γ × Outer S) × Game₂ S) :=
  (lawWith (asked C i) p z).bind fun r =>
    (afterLaw g i (track g i S k run (.inr x) r.1.1 (st i)) d x r.1.1).map fun a => ending g k i run w log st state x r.1 a r.2
variable {g k i run w log st state}
theorem law_rest (late : S.late = false) (bad : log.Corrupt = (· ∈ C)) (hi : i ∉ C) {x} (al : (model₂ Γ realTest S Qa Qs).allows log i run (.inr x)) (d z) :
    lawWith (game₂ g Qa Qs) (rest k i run w st (x, d)) ⟨log, state, z⟩ = closing g k i run w log st state C x (stepAt g i run (.inr x) (state i)) d z := by
  have led (y c) : lawWith (game₂ (S := S) g Qa Qs) (x.inner.elim (pure (st i).1.2.1) fun x =>
      (·.2) <$> (control k i run (.inr x) (st i).1.2.1).via (echo (st i).2 y)) c = .pure ((track g i S k run (.inr x) y (st i)).1.2.1, c) := by
    simp only [track]; cases x.inner
    · rfl
    · simp only [Option.elim_some, lawWith_map, law_only g Qa Qs ((only_control ..).via fun x _ => only_echo _ _ x), PMF.pure_map]; rfl
  rw [rest, lawWith_seq, law_move g i Qa Qs bad state z late, if_pos ⟨hi, al, nofun⟩, PMF.bind_map, closing]
  congr 1; funext r
  simp only [Function.comp, lawWith_seq, led, PMF.pure_bind, law_only g Qa Qs (only_follow ..), law_after, PMF.bind_map]
  rfl

theorem Faces.keep {d d' : Desk Γ} {t x y} (h : Faces d i t) (e : d'.faked = d.faked) (n : ∀ own, y ≠ .listed own) :
    Faces d' i (track g i S k run (.inr x) y t) := by
  have same : Faces d' i t := fun id p m => e ▸ h id p m
  have change (id : Sid) (f : Round Γ → Round Γ) (hf : ∀ p, (f p).own = p.own ∧ (f p).order = p.order) (a) :
      Faces d' i (a, update t.2 id ((t.2 id).map f)) := fun id' p m => by
    by_cases e' : id' = id
    · subst e'
      obtain ⟨q, e₁, rfl⟩ := Option.map_eq_some_iff.1 ((update_self id' _ t.2).symm.trans m)
      rw [(hf q).1, (hf q).2]; exact same id' q e₁
    · exact same id' p ((update_of_ne e' ..).symm.trans m)
  cases x <;> rcases y with y | y | y | y | y <;>
    first | exact same | (refine change _ _ ?_ _; exact fun _ => ⟨rfl, rfl⟩) | exact (n _ rfl).elim | skip
  · rename_i id _ _
    simp only [track, follow]
    obtain q | ⟨p, q⟩ := Option.eq_none_or_eq_some (t.2 id) <;> rw (occs := [1]) [q]
    · exact same
    · refine change _ _ ?_ _; exact fun _ => ⟨rfl, rfl⟩
  · cases y <;> first | exact same | (refine change _ _ ?_ _; exact fun _ => ⟨rfl, rfl⟩)
variable (g k i run w log st state) in
/-- The relation at the end of a step on `x`, which began with the simulator `d`. -/
def Ends (x : In₂ Γ) (d : Desk Γ) (r : (Said₂ Γ × State₂ Γ) × Near S) (r' : (Reply Γ × Outer S) × Game₂ S) : Prop :=
  ∃ x', Like x x' ∧ track g i S k run (.inr x') r.1.1 (st i) = track g i S k run (.inr x) r.1.1 (st i) ∧
    r' = ending g k i run w log st state x' r.1 (r.2.1.2.2, r.2.2.1) (r.2.1.1, r.2.2.2) ∧
    Faces r.2.2.1 i (track g i S k run (.inr x) r.1.1 (st i)) ∧ ∀ id l, l ≠ i → r.2.2.1.faked (id, l) = d.faked (id, l)
variable (g C k i run Qa Qs w log st state) in
/-- The claim on one step. -/
def Claim (os : Party Γ.ρ → Option Evidence) (x : In₂ Γ) (z : S.State) (o : Own) (d : Desk Γ) (b : Board Γ) : Prop :=
  Tied (Ends g k i run w log st state x d) (lawWith (loose C i os) (stepAt g i run (.inr x) (state i)) ((z, o, none), d, b))
    (lawWith (game₂ g Qa Qs) (beforeStep i (st i) os d x >>= rest k i run w st) ⟨log, state, z, b⟩)
variable (C k i run Qa Qs log st state) in
/-- What holds before a step. -/
structure Begins (x : In₂ Γ) (o : Own) (n : Noted Γ) (d : Desk Γ) : Prop where
  late : S.late = false
  bad : log.Corrupt = (· ∈ C)
  honest : i ∉ C
  allows : ∀ x', Like x x' → (model₂ Γ realTest S Qa Qs).allows log i run (.inr x')
  sound : Sound i k (state i) o n
  shadow : Shadow (state i) (st i)
  faces : Faces d i (st i)

/-! ## Code that calls the session alone -/
/-- The code calls the session alone, and each result meets `P`. -/
abbrev Local {α : Type} (P : α → Prop) (p : Asks Γ α) : Prop := Wp (fun x (_ : Unit) => x.isLeft) (fun _ _ _ _ => True) p () fun a _ => P a
theorem Local.ses {α : Type} {P : α → Prop} {x : Run Γ} {F : x.Ans → α} (h : ∀ r, P (F r)) : Local P (F <$> ses x) := ⟨rfl, fun r _ _ => h r⟩
theorem Local.tied {α : Type} {P : α → Prop} {p : Asks Γ α} (q : Local P p) (os) (u : Near S) :
    Tied (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ r.2.1.2.2 = u.1.2.2 ∧ r.2.2 = u.2 ∧ r'.2 = (r.2.1.1, u.2.2)) (lawWith (loose C i os) p u) (lawWith (asked C i) p (u.1.1, u.2.2)) :=
  Tied.imp (Wp.tied (Rel := fun _ (v : Near S) (z : Ideal S) => v.1.2.2 = u.1.2.2 ∧ v.2 = u.2 ∧ z = (v.1.1, u.2.2)) (by
    rintro (x | x) _ v _ c ⟨a, b, rfl⟩
    · exact Tied.maps _ fun r _ => ⟨rfl, (), trivial, a, b, rfl⟩
    · cases c) q ⟨rfl, rfl, rfl⟩) fun _ _ ⟨e, _, a, b⟩ => ⟨e, a, b⟩
/-- A reply after which the reduction makes neither trees nor proofs. -/
def Bare : Said₂ Γ → Prop | .inner _ | .secret _ => True | _ => False
theorem Bare.after {y : Said₂ Γ} (h : Bare y) (s d x) : afterLaw g i s d x y = .pure (none, d) := by
  cases y <;> first | exact h.elim | (cases x <;> rfl)
variable {x : In₂ Γ} {z : S.State} {o : Own} {b : Board Γ} {n : Noted Γ} {d : Desk Γ} {os : Party Γ.ρ → Option Evidence}
/-- The rest of a step, where it calls the session alone. -/
theorem Begins.tail (h : Begins C k i run Qa Qs log st state x o n d) {x' p z o' d' b} (like : Like x x')
    (tr : ∀ y, track g i S k run (.inr x') y (st i) = track g i S k run (.inr x) y (st i)) (fk : d'.faked = d.faked) (q : Local (fun r => Bare r.1) p) :
    Tied (Ends g k i run w log st state x d) (lawWith (loose C i os) p ((z, o', none), d', b)) (closing g k i run w log st state C x' p d' (z, b)) := by
  rw [← PMF.bind_pure (lawWith (loose C i os) p _)]
  refine (q.tied os ((z, o', none), d', b)).seq ?_
  rintro ⟨r, ⟨z', o'', _⟩, _⟩ ⟨_, _⟩ ⟨rfl, a, rfl, rfl, rfl⟩
  rw [a.after, PMF.pure_map]
  exact Coupled.pure ⟨x', like, tr _, rfl, h.faces.keep fk fun _ e => (e ▸ a :), fun _ _ _ => by rw [fk]⟩
/-- A step that calls the session alone. -/
theorem Begins.quiet (h : Begins C k i run Qa Qs log st state x o n d)
    (pre : lawWith (game₂ g Qa Qs) (beforeStep i (st i) os d x) ⟨log, state, z, b⟩ = .pure ((x, d), ⟨log, state, z, b⟩))
    (q : Local (fun r => Bare r.1) (stepAt g i run (.inr x) (state i))) : Claim g C k i run Qa Qs w log st state os x z o d b := by
  rw [Claim, lawWith_seq, pre, PMF.pure_bind, law_rest h.late h.bad h.honest (h.allows _ (.inl rfl))]
  exact h.tail (.inl rfl) (fun _ => rfl) rfl q
theorem local_plain {y s} {P : Said Γ × State₂ Γ → Prop} (q : Quiet P (innerAt g i (fun _ => true) run y s)) : Local (fun r => Bare r.1) (plainAt g i run y s) :=
  Wp.quiet (q.map (E := fun r : Said₂ Γ × State₂ Γ => Bare r.1) fun _ _ => trivial) fun _ h => h
theorem Begins.calm (h : Begins C k i run Qa Qs log st state x o n d) (hx : ¬ Special (.inr x)) : Claim g C k i run Qa Qs w log st state os x z o d b := by
  refine h.quiet (by cases x <;> first | rfl | exact (hx trivial).elim) ?_
  rw [step_eq]
  cases x <;> try exact (hx trivial).elim
  exacts [local_plain (plain_commit (S := S) h.sound _), local_plain (plain_reveal (S := S) h.sound _ _), local_plain (plain_score (S := S) h.sound _ _)]

end Glaze.Game.Joined.Arguing
