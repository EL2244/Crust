import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Seats
/-! # The end of a step in the reduction -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed IsOracle Like Only Quiet Special Tied asMoves asked first law_move law_only merge only_claim only_control only_echo only_follow stepAt track)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (both)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (own)
end Glaze.Game.At228.Quantum
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument At228.Argument.Host
open _root_.Quantum.Extract (Call lift)
open _root_.Quantum.Extract renaming beside → besides
open Finset hiding image
variable {Γ : Setting} {τ Z : Type} {V : Z → Type} {H : Depth Γ τ} {g : Host.Fixed Γ} {gz : (z : Z) → V z} {C : Finset (Party Γ.ρ)} {k : Public}
  {i : Party Γ.ρ} {run Qa Qs Qr : ℕ}

theorem deep_only {α : Type} {p : OnBoard Γ α} (h : Host.Only IsOracle p) (c u) :
    lawWith (groundHost H g gz Qa Qs Qr) (boarded p) (c, u) = .pure (Hop.eval (asMoves g) p, c, u) := by
  rw [law_boarded, law_only g Qa Qs Qr h, PMF.pure_map]
abbrev Kept' (Γ : Setting) := Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Bench Γ
/-- The step itself, and what the reduction does after it. -/
def remain (k : Public) (i : Party Γ.ρ) (run : ℕ) (w : Log (scheme₂ Γ)) (st : Party Γ.ρ → State₂ Γ) (u : In₂ Γ × Bench Γ) :
    OnBench V Γ (Reply Γ × Kept' Γ) := do
  let y := (← boarded (move₂ (.step i run (.inr u.1)))).elim (.inner .refused) (·.1)
  let l ← boarded (u.1.inner.elim (pure (st i).1.2.1) fun x => (·.2) <$> (control k i run (.inr x) (st i).1.2.1).via (echo (st i).2 y))
  let s : State₂ Γ := (((st i).1.1, l, (st i).1.2.2), ← boarded (follow k (st i).2 u.1 y))
  let (o, d) ← behind i s u.2 u.1 y
  pure (some ((y, o), []), w.add (.step i run (.inr u.1) y []), update st i s, d)
theorem measurer_step (x os w st d) : measurer (V := V) C Qa Qs Qr k (.inl (.step i run (.inr (x, os)))) (w, st, d) =
    if i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows w i run (.inr x) then
      ahead C i (st i) os d (if Empty₃ (Γ := Γ) (.inr (x, os)) then .pool1 0 ∅ 0 else x) >>= remain k i run w st
    else pure (none, w, st, d) := rfl
def behindLaw (H : Depth Γ τ) (g : Host.Fixed Γ) (i : Party Γ.ρ) (s : State₂ Γ) (d : Seat Γ τ) : In₂ Γ → Said₂ Γ → PMF (Option Opening × Seat Γ τ)
  | .pool1 id _ B, .line own => (if B * Γ.ρ.K < 2 ^ 16 then madeLaw H d (id, i, own.1) B else .pure d).map (none, ·)
  | .prove id b _ _, .proved _ ℓ => (Hop.eval (asMoves g) (claimOf s id b i ℓ)).elim (.pure (none, d)) fun c => openLaw H d id i c.2.shown
  | _, _ => .pure (none, d)
theorem law_behind (s) (d : Seat Γ τ) (x y c) : lawWith (groundHost H g gz Qa Qs Qr) (behind i s d.1 x y) (c, d.2) =
    (behindLaw H g i s d x y).map fun a => ((a.1, a.2.1), c, a.2.2) := by
  cases x <;> cases y <;> try exact (PMF.pure_map (fun a : Option Opening × Seat Γ τ => ((a.1, a.2.1), c, a.2.2)) (none, d)).symm
  · simp only [behind, behindLaw, lawWith_map]
    split
    · simp only [law_bench, madeLaw, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]
  · simp only [behind, behindLaw, lawWith_seq, deep_only (only_claim ..), PMF.pure_bind]
    cases Hop.eval (asMoves g) (claimOf ..)
    · exact (PMF.pure_map (fun a : Option Opening × Seat Γ τ => ((a.1, a.2.1), c, a.2.2)) (none, d)).symm
    · simp only [Option.elim_some, law_bench, openLaw, seated, PMF.map_comp]; rfl
variable (g k i run) (w log : Log (scheme₂ Γ)) (st state : Party Γ.ρ → State₂ Γ)
/-- The reply and all states after a step on the input `x`. -/
def closing (x : In₂ Γ) (r : Said₂ Γ × State₂ Γ) (a : Option Opening × Seat Γ τ) (z : Ideal Γ) :
    (Reply Γ × Kept' Γ) × Config (scheme₂ Γ) × τ :=
  ((some ((r.1, a.1), []), w.add (.step i run (.inr x) r.1 []), update st i (track g i k run (.inr x) r.1 (st i)), a.2.1),
    ⟨log.add (.step i run (.inr x) r.1 []), update state i r.2, z⟩, a.2.2)
variable {g k i run w log st state}
theorem law_remain (bad : log.Corrupt = (· ∈ C)) (hi : i ∉ C) {x} (al : (model₂ Γ Qa Qs Qr).allows log i run (.inr x)) (b u z) :
    lawWith (groundHost H g gz Qa Qs Qr) (remain k i run w st (x, b)) (⟨log, state, z⟩, u) =
      (lawWith (asked C i) (stepAt g i run (.inr x) (state i)) z).bind fun r =>
        (behindLaw H g i (track g i k run (.inr x) r.1.1 (st i)) (b, u) x r.1.1).map fun a => closing g k i run w log st state x r.1 a r.2 := by
  have led (y c) : lawWith (groundHost H g gz Qa Qs Qr) (boarded (x.inner.elim (pure (st i).1.2.1) fun x =>
      (·.2) <$> (control k i run (.inr x) (st i).1.2.1).via (echo (st i).2 y))) (c, u) =
        .pure ((track g i k run (.inr x) y (st i)).1.2.1, c, u) := by
    simp only [track]; cases x.inner
    · rfl
    · rw [Option.elim_some, deep_only (((only_control ..).via fun x _ => only_echo _ _ x).map)]; simp only [Hop.eval_map, Option.elim_some]
  rw [remain, lawWith_seq, law_boarded, law_move g i Qa Qs Qr bad, if_pos ⟨hi, al, nofun⟩, PMF.map_comp, PMF.bind_map]
  congr 1; funext r
  simp only [Function.comp, lawWith_seq, led, PMF.pure_bind, deep_only (only_follow ..)]
  rw [law_behind (d := (b, u)), PMF.bind_map]
  rfl
variable (g k i run w log st state) in
/-- The relation at the end of a step on `x`, which began with the simulator `d`. -/
def Closes (x : In₂ Γ) (d : Bench Γ) (r : (Said₂ Γ × State₂ Γ) × Side Γ τ) (r' : (Reply Γ × Kept' Γ) × Config (scheme₂ Γ) × τ) : Prop :=
  ∃ x', Like x x' ∧ track g i k run (.inr x') r.1.1 (st i) = track g i k run (.inr x) r.1.1 (st i) ∧
    r' = closing g k i run w log st state x' r.1 (r.2.1.2, r.2.2.1) (merge r.2.1.1 r.2.2.2) ∧
    Faces (deskOf r.2.2.1.1) i (track g i k run (.inr x) r.1.1 (st i)) ∧ ∀ id l, l ≠ i → r.2.2.1.1.faked (id, l) = d.faked (id, l)
variable (H g gz C k i run Qa Qs Qr w log st state) in
/-- The claim on one step. -/
def Paired (os : Party Γ.ρ → Option Opening) (x : In₂ Γ) (z : Ideal Γ) (d : Bench Γ) (u : τ) (b : Ideal Γ) : Prop :=
  Tied (Closes g k i run w log st state x d) (lawWith (unbarred H C i os) (stepAt g i run (.inr x) (state i)) ((z, none), (d, u), b))
    (lawWith (groundHost H g gz Qa Qs Qr) (ahead C i (st i) os d x >>= remain k i run w st) (⟨log, state, merge z b⟩, u))
variable {x : In₂ Γ} {z b : Ideal Γ} {n : Noted Γ} {d : Bench Γ} {u : τ} {os : Party Γ.ρ → Option Opening}
/-- A step that calls neither coins nor board. -/
theorem paired_quiet (h : Begins C k i run Qa Qs Qr log st state x z n (deskOf d)) {x'} (like : Like x x')
    (pre : ahead (V := V) C i (st i) os d x = pure (x', d))
    (tr : ∀ y, track g i k run (.inr x') y (st i) = track g i k run (.inr x) y (st i))
    (same : stepAt g i run (.inr x') (state i) = stepAt g i run (.inr x) (state i))
    (q : Quiet (fun r => ¬ Special (.inr x) ∨ r.1 = .inner .refused) (stepAt g i run (.inr x) (state i))) :
    Paired H g gz C k i run Qa Qs Qr w log st state os x z d u b := by
  obtain ⟨μ, hμ, e⟩ := q.law
  rw [Paired, pre, pure_bind, law_remain h.bad h.honest (h.allows _ like), same, e, e, PMF.bind_map]
  refine Tied.both μ fun r hr => ?_
  have : behindLaw H g i (track g i k run (.inr x') r.1 (st i)) (d, u) x' r.1 = .pure (none, d, u) := by
    obtain m | m := hμ r hr
    · obtain rfl | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ := like
      · cases x' <;> first | rfl | exact (m trivial).elim
      all_goals exact (m trivial).elim
    · rw [m]; cases x' <;> rfl
  simp only [Function.comp, this, PMF.pure_map]
  refine Coupled.pure ⟨x', like, tr _, rfl, h.faces.keep rfl fun _ _ _ _ e m => ?_, fun _ _ _ => rfl⟩
  subst e
  exact (hμ r hr).elim (· trivial) fun m' => by cases m'.symm.trans m
theorem paired_calm (h : Begins C k i run Qa Qs Qr log st state x z n (deskOf d)) (hx : ¬ Special (.inr x)) :
    Paired H g gz C k i run Qa Qs Qr w log st state os x z d u b :=
  paired_quiet h (.inl rfl) (by cases x <;> first | rfl | exact (hx trivial).elim) (fun _ => rfl) rfl
    ((Host.calm h.sound h.sized hx).mono fun _ _ => .inl hx)

end Glaze.Game.At228.Quantum.Argument.Reduce
