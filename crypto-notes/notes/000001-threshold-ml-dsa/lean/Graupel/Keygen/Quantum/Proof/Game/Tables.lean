import Graupel.Keygen.Quantum.Statement.Game
import Graupel.Keygen.Quantum.Proof.Early.Written
import MoulinUnaided.Proof.EngineWire.Parts
/-! # G from the tables of the network, and G as a random oracle -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Function Common MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup)

section
variable {Q Q₁ Q₂ α σ σ' τ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- The host new over the host k acts as the host old on the joined state. -/
def Sim (new : (x : Q) → σ' → Prog Q₁ R₁ (R x × σ')) (old : (x : Q) → σ → Prog Q₂ R₂ (R x × σ))
    (k : (y : Q₁) → τ → Prog Q₂ R₂ (R₁ y × τ)) (put : σ' → τ → σ) : Prop :=
  ∀ x s t, ((fun r => (r.1.1, put r.1.2 r.2)) <$> (new x s).serve k t).Same (old x (put s t))
theorem Sim.serve {new : (x : Q) → σ' → Prog Q₁ R₁ (R x × σ')} {old : (x : Q) → σ → Prog Q₂ R₂ (R x × σ)}
    {k : (y : Q₁) → τ → Prog Q₂ R₂ (R₁ y × τ)} {put : σ' → τ → σ} (h : Sim new old k put) (p : Prog Q R α) (s t) :
    ((fun r => (r.1.1, put r.1.2 r.2)) <$> (p.serve new s).serve k t).Same (p.serve old (put s t)) := by
  induction p generalizing s t with
  | ret a => exact .refl _
  | draw μ f ih => exact Prog.Same.sample_right μ fun b _ => ih b s t
  | ask x f ih =>
    show (_ <$> (new x s >>= _).serve k t).Same (old x (put s t) >>= _)
    rw [serve_seq, _root_.map_bind]
    refine .trans (.right _ fun r => ih r.1.1 r.1.2 r.2) (.trans (.of_eq ?_) ((h x s t).left _))
    rw [bind_map_left]
theorem abs_same (abs : σ → τ) {h : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {h' : (x : Q) → τ → Prog Q₁ R₁ (R x × τ)}
    (e : ∀ x s, ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s))) (p : Prog Q R α) (s : σ) :
    ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw μ f ih => exact Prog.Same.sample_right μ fun b _ => ih b s
  | ask x f ih =>
    show (_ <$> (h x s >>= _)).Same (h' x (abs s) >>= _)
    rw [_root_.map_bind]
    refine .trans (.right _ fun r => ih r.1 r.2) (.trans (.of_eq ?_) ((e x s).left _))
    rw [bind_map_left]
/-- A host that passes the calls of a program on, under other names, keeps its state. -/
theorem serve_passed {g : (x : Q) → Prog Q₁ R₁ (R x)} {g' : (x : Q) → Prog Q₂ R₂ (R x)} {k : (y : Q₁) → τ → Prog Q₂ R₂ (R₁ y × τ)} {t : τ}
    (e : ∀ x, (g x).serve k t = (·, t) <$> g' x) (p : Prog Q R α) : (p.via g).serve k t = (·, t) <$> p.via g' := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [via_bind, via_call, serve_seq, e, bind_map_left, _root_.map_bind, ih]
end

variable {G : Setup} {Γ : Suite G} {Q β : Type} {R : Q → Type}
abbrev Com (Γ : Suite G) := Γ.plan.S × Γ.plan.Id × Γ.plan.Rnd → Option (Γ.plan.Fp × Γ.plan.W)
/-- Commitments from a table, and tosses and matrices from the tables by parts. -/
def committing : (y : Q ⊕ Hashing Γ) → Com Γ → WithTables Γ R (Two R (Hashing.Ans Γ) y × Com Γ)
  | .inl y, c => .ask (.inl y) fun r => .ret (r, c)
  | .inr (.inl (.commit s j r)), c => sample (value (unif _) c (s, j, r))
  | .inr (.inl (.toss s m)), c => .ask (.inr (.whole (.inl (s, m)))) fun r => .ret (r, c)
  | .inr (.inl (.crs m)), c => .ask (.inr (.whole (.inr m))) fun r => .ret (r, c)
  | .inr (.inr y), c => .ask (.inr (.part y.1 y.2)) fun r => .ret (r, c)
/-- Both tables as one host. -/
def tabled (y : Q ⊕ Hashing Γ) (t : Com Γ × Parts.Known Γ.tables) : Prog Q R (Two R (Hashing.Ans Γ) y × Com Γ × Parts.Known Γ.tables) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (committing y t.1).serve (keeping Parts.byParts) t.2
/-- A call for a part becomes a call for the whole value. -/
def whole : (y : Q ⊕ Hashing Γ) → Prog (Q ⊕ Tosses.Hash Γ.plan) (Two R (Tosses.Hash.Ans Γ.plan)) (Two R (Hashing.Ans Γ) y)
  | .inl y => .ask (.inl y) .ret
  | .inr (.inl h) => .ask (.inr h) .ret
  | .inr (.inr y) => Early.part (fun x => .ask (.inr x) .ret) y
def split (T : Tab (Tosses.Hash.Ans Γ.plan)) : Com Γ × Parts.Wholes Γ.tables :=
  (fun x => T (.commit x.1 x.2.1 x.2.2), fun | .inl x => T (.toss x.1 x.2) | .inr m => T (.crs m))
section
variable (T : Tab (Tosses.Hash.Ans Γ.plan)) {i : DecidableEq (Tosses.Hash Γ.plan)}
theorem split_commit (s j r v) {i'} :
    split (@update _ _ i T (.commit s j r) (some v)) = (@update _ _ i' (split T).1 (s, j, r) (some v), (split T).2) := by
  refine Prod.ext (funext fun ⟨a, b, c⟩ => ?_) (funext fun | .inl _ => ?_ | .inr _ => ?_) <;> dsimp only [split]
  · by_cases e : (a, b, c) = (s, j, r)
    · obtain ⟨rfl, rfl, rfl⟩ : a = s ∧ b = j ∧ c = r := by simpa using e
      rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne fun h => e (by injection h with h₁ h₂ h₃; rw [h₁, h₂, h₃])]
  all_goals rw [update_of_ne (by simp)]
theorem split_toss (s m v) {i'} :
    split (@update _ _ i T (.toss s m) (some v)) = ((split T).1, @update _ _ i' (split T).2 (.inl (s, m)) (some v)) := by
  refine Prod.ext (funext fun _ => ?_) (funext fun | .inl ⟨a, b⟩ => ?_ | .inr _ => ?_) <;> dsimp only [split]
  · rw [update_of_ne (by simp)]
  · by_cases e : a = s ∧ b = m
    · obtain ⟨rfl, rfl⟩ := e
      rw [update_self, update_self]
    · rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e)]
  · rw [update_of_ne (by simp), update_of_ne (by simp)]
theorem split_crs (m v) {i'} :
    split (@update _ _ i T (.crs m) (some v)) = ((split T).1, @update _ _ i' (split T).2 (.inr m) (some v)) := by
  refine Prod.ext (funext fun _ => ?_) (funext fun | .inl _ => ?_ | .inr a => ?_) <;> dsimp only [split]
  · rw [update_of_ne (by simp)]
  · rw [update_of_ne (by simp), update_of_ne (by simp)]
  · by_cases e : a = m
    · subst e
      rw [update_self, update_self]
    · rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e)]
end
theorem keeps_same {Z γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) (f : V z × Tab V → Prog Q R γ) :
    (keeps (V := R) ν (.inr z) T >>= f).Same (sample ((T z).elim (ν z) .pure) >>= fun v => f (v, update T z (some v))) := by
  rw [keeps]
  split
  · next v e =>
    rw [e]
    refine .trans (.of_eq ?_) (Prog.Same.sample_pure v _).symm
    rw [← e, update_eq_self]; rfl
  · next e => rw [e]; exact .of_eq (bind_map_left ..)
theorem whole_step (y : Q ⊕ Hashing Γ) (T : Tab (Tosses.Hash.Ans Γ.plan)) :
    ((fun r => (r.1, split r.2)) <$> (whole (R := R) y).serve (keeps Tosses.Lifted.law) T).Same
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (committing y (split T).1).serve (keeping Parts.atOnce) (split T).2) := by
  rcases y with y | (⟨s, j, r⟩ | ⟨s, m⟩ | m) | ⟨p | m, i⟩
  · exact .refl _
  all_goals
    refine .trans (.of_eq (Law.bind_assoc ..)) (.trans (keeps_same _ _ _ _) (.trans (.of_eq ?_) (Prog.Same.symm (Prog.Same.sample_map _ _ _))))
    refine congrArg (Prog.draw _) (funext fun v => congrArg (fun t => Prog.ret (_, t)) ?_)
    dsimp only
    first | exact split_commit T _ _ _ v | exact split_toss T _ _ v | exact split_crs T _ v
/-- **Tables in the state act as private random oracles.** -/
theorem tabled_same (p : Prog (Q ⊕ Hashing Γ) (Two R (Hashing.Ans Γ)) β) :
    (Prod.fst <$> p.serve tabled (fun _ => none, fun _ _ => none)).Same (aside Tosses.Lifted.law (p.via whole)) := by
  have a := parted_same (Γ := Γ) (Prod.fst <$> p.serve committing fun _ => none)
  rw [parted, wholly, serve_map, serve_map, serve_serve_pair, serve_serve_pair] at a
  simp only [Functor.map_map] at a
  have b := (abs_same (split (Γ := Γ)) (h := fun y T => (whole (R := R) y).serve (keeps Tosses.Lifted.law) T) (h' := fun y t =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (committing y t.1).serve (keeping Parts.atOnce) t.2) whole_step p fun _ => none).map Prod.fst
  rw [Functor.map_map] at b
  rw [aside, serve_via]
  refine a.trans (.trans (.of_eq ?_) b.symm)
  exact congrArg (fun t => Prod.fst <$> p.serve _ t) (Prod.ext rfl (funext fun | .inl _ => rfl | .inr _ => rfl))
theorem raw_law (x : Tosses.Hash Γ.plan) : (Raw.law x).map (Raw.value x) = Tosses.Lifted.law x := by
  cases x; exacts [PMF.map_id _, PMF.map_id _, Early.grid_law]
/-- A call for a value becomes a call for its string. -/
def valued : (y : Q ⊕ Tosses.Hash Γ.plan) → Prog (Q ⊕ Tosses.Hash Γ.plan) (Two R Raw) (Two R (Tosses.Hash.Ans Γ.plan) y)
  | .inl y => .ask (.inl y) .ret
  | .inr h => .ask (.inr h) fun v => .ret (Raw.value h v)
theorem valued_same (p : Prog (Q ⊕ Tosses.Hash Γ.plan) (Two R (Tosses.Hash.Ans Γ.plan)) β) :
    (aside Tosses.Lifted.law p).Same (aside Raw.law (p.via valued)) := by
  have b := (abs_same (fun (T : Tab (Raw (Γ := Γ))) h => (T h).map (Raw.value h)) (h := fun y T => (valued (R := R) y).serve (keeps Raw.law) T)
    (h' := keeps Tosses.Lifted.law) (fun y T => ?_) p fun _ => none).map Prod.fst
  · rw [Functor.map_map] at b
    rw [aside, aside, serve_via]
    exact b.symm
  rcases y with y | z
  · exact .refl _
  simp only [valued, Prog.serve, keeps]
  cases T z with
  | some v => exact .refl _
  | none =>
    rw [Option.map_none, ← raw_law]
    refine .trans (.of_eq ?_) (Prog.Same.symm (Prog.Same.sample_map _ _ _))
    refine congrArg (Prog.draw _) (funext fun v => congrArg (fun t => Prog.ret (_, t)) (funext fun h => ?_))
    by_cases e : h = z
    · subst e; simp
    · simp [Function.update_of_ne e]
def strings : (y : Q ⊕ Hashing Γ) → Prog (Q ⊕ Tosses.Hash Γ.plan) (Two R Raw) (Two R (Hashing.Ans Γ) y)
  | .inl y => .ask (.inl y) .ret
  | .inr (.inl h) => .ask (.inr h) fun v => .ret (Raw.value h v)
  | .inr (.inr y) => Early.part (fun x => .ask (.inr x) fun v => .ret (Raw.value x v)) y
theorem tabled_raw (p : Prog (Q ⊕ Hashing Γ) (Two R (Hashing.Ans Γ)) β) :
    (Prod.fst <$> p.serve tabled (fun _ => none, fun _ _ => none)).Same (aside Raw.law (p.via strings)) := by
  refine (tabled_same p).trans ((valued_same _).trans (.of_eq ?_))
  rw [via_via]
  exact congrArg (fun g => aside Raw.law (p.via g)) (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr ⟨.inl _, _⟩) => rfl | .inr (.inr ⟨.inr _, _⟩) => rfl)
end Graupel.Keygen.Quantum.Game
