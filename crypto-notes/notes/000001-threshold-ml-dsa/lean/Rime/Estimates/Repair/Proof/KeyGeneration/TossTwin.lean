import Rime.Estimates.Repair.Proof.KeyGeneration.Box
import Rime.Estimates.Repair.Proof.KeyGeneration.TossGen
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β γ δ : Type}
def plain : Ora T ⊕ Cell G → Prop | .inl (.a _) | .inr (.rho ..) | .inr (.toss ..) => False | _ => True
abbrev setX (y : Key × Dig × Mat) (s : Box' T) : Box' T := { s with rho₀ := y.1, sid₀ := y.2.1, A₀ := y.2.2 }
abbrev Data (G : Setting) := Dig × Dig × (Party G → Key) × (Party G → Coin)
def data (s : Box' T) : Option (Data G) := s.toss.map fun t => (s.pid.getD 0, t.2)
def Inv (s : Box' T) : Prop := (s.mine.isSome → s.pid.isSome) ∧ (s.toss.isSome → s.pid.isSome)
def Kept (s s' : Box' T) : Prop := Inv s → Inv s' ∧ ∀ e, data s = some e → data s' = some e
inductive Twin (P : α → β → Prop) : Low T α → Low T β → Prop
  | ret {a b} : P a b → Twin P (.ret a) (.ret b)
  | draw {ι : Type} (q : PMF ι) {k k'} : (∀ i, Twin P (k i) (k' i)) → Twin P (.draw q k) (.draw q k')
  | ask (z) {k k'} : plain z → (∀ v, Twin P (k v) (k' v)) → Twin P (.ask z k) (.ask z k')
theorem Twin.out {P : α → β → Prop} {p : Low T α} {p' : Low T β} (h : Twin P p p') {g : α → β} {L : α → Prop}
    (e : ∀ a b, P a b → b = g a ∧ L a) : p' = g <$> p ∧ Uses plain p ∧ Leaves L p := by
  induction h with
  | ret h => obtain ⟨rfl, l⟩ := e _ _ h; exact ⟨rfl, trivial, l⟩
  | draw q _ ih => exact ⟨congrArg (Prog.draw q) (funext fun i => (ih i).1), fun i => (ih i).2.1, fun i => (ih i).2.2⟩
  | ask z u _ ih => exact ⟨congrArg (Prog.ask z) (funext fun i => (ih i).1), ⟨u, fun i => (ih i).2.1⟩, fun i => (ih i).2.2⟩
theorem twin_bind {P : γ → δ → Prop} {p : Low T α} {f : α → Low T γ} {f' : α → Low T δ} (h : Uses plain p)
    (h' : ∀ a, Twin P (f a) (f' a)) : Twin P (p >>= f) (p >>= f') := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact .draw q fun i => ih i (h i)
  | ask z k ih => exact .ask z h.1 fun v => ih v (h.2 v)
def Both (P : α → β → Prop) (p : Act T α) (p' : Act T β) : Prop :=
  Twin (fun a b => (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ P x y) p.run p'.run
def Calm (p : Act T α) : Prop := Uses plain p.run
variable {P : γ → δ → Prop}
theorem both_pure {a b} (h : P a b) : Both (T := T) P (pure a) (pure b) := .ret (.inr ⟨a, b, rfl, rfl, h⟩)
theorem both_fail : Both (T := T) P failure failure := .ret (.inl ⟨rfl, rfl⟩)
theorem both_must {c : Prop} {f : Unit → Act T γ} {f' : Unit → Act T δ} (h : c → Both P (f ()) (f' ())) :
    Both P (must c >>= f) (must c >>= f') := by
  by_cases e : c <;> simp only [must, e, if_true, if_false]
  · exact h e
  · exact both_fail
theorem both_got {o : Option α} {f : α → Act T γ} {f' : α → Act T δ} (h : ∀ a, o = some a → Both P (f a) (f' a)) :
    Both P (got o >>= f) (got o >>= f') := by
  cases o with
  | none => exact both_fail
  | some a => exact h a rfl
theorem both_bind {p : Act T α} {f : α → Act T γ} {f' : α → Act T δ} (h : Calm p) (h' : ∀ a, Both P (f a) (f' a)) :
    Both P (p >>= f) (p >>= f') := twin_bind (p := p.run) h fun | some a => h' a | none => both_fail
theorem calm_bind {p : Act T α} {f : α → Act T β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  uses_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem calm_pure (a : α) : Calm (T := T) (pure a) := trivial
theorem calm_got (o : Option α) : Calm (T := T) (got o) := trivial
theorem calm_must (c : Prop) : Calm (T := T) (must c) := by unfold must; split <;> trivial
theorem calm_up {p : Low T α} (h : Uses plain p) : Calm (up p) := uses_bind h fun _ => trivial
theorem calm_ite {c : Prop} [Decidable c] {p p' : Act T α} (h : Calm p) (h' : Calm p') : Calm (if c then p else p') := by
  split <;> assumption
theorem calm_mapM {ι : Type} {f : ι → Act T α} (h : ∀ i, Calm (f i)) (l : List ι) : Calm (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact calm_bind (h a) fun _ => calm_bind ih fun _ => trivial
theorem uses_sample (q : PMF α) : Uses plain (sample q : Low T α) := fun _ => trivial
theorem uses_cell {c : Cell G} (h : plain (T := T) (.inr c)) : Uses plain (cell (T := T) c) := uses_call h
theorem uses_base {z : Ora T} (h : plain (T := T) (.inl z)) : Uses plain (base z) := uses_call h
theorem discard_eq (p : Act T α) : discard p = p >>= fun _ => pure () := by simp [Functor.discard, map_const]
variable (C' : PieceSet G) (ld : Party G) (s : Box' T) (y : Key × Dig × Mat) {lv : ℕ}
theorem image_eq (hl : lv = 10 ∨ lv = 11) (V j x) :
    read ld lv (setX y s) (.image V j x) = read ld 10 s (.image V j x) := by
  rcases hl with rfl | rfl <;> simp only [read, readImage, Nat.reduceLeDiff]
theorem image_plain (V j x) : Uses plain (read ld 10 s (.image V j x)) := by
  simp only [read, readImage, Nat.reduceLeDiff, if_false]
  split <;> [split_ifs; skip] <;> first | exact uses_call trivial | trivial
theorem serves_eq (hl : lv = 10 ∨ lv = 11) (i k) : serves C' lv (setX y s) i k = serves C' 10 s i k := by
  rcases hl with rfl | rfl <;> rfl
theorem serves_plain (i k x) : Uses plain (serves C' 10 s i k x) := by
  cases x with
  | h x => exact uses_call trivial
  | f x => exact uses_call trivial
  | own u =>
    refine uses_map _ (show Calm _ from ?_)
    simp only [ownF, starOf, discard_eq, Nat.reduceLeDiff, if_true]
    repeat' first | exact calm_pure _ | exact calm_got _ | exact calm_must _ | exact calm_up (uses_cell trivial) | (refine calm_bind ?_ fun _ => ?_)
  | pair j u =>
    simp only [serves]; split
    · refine uses_map _ (show Calm _ from ?_)
      simp only [bothF, discard_eq, Nat.reduceLeDiff, if_true]
      repeat' first | exact calm_pure _ | exact calm_got _ | exact calm_must _ | exact calm_up (uses_cell trivial) | (refine calm_bind ?_ fun _ => ?_)
    · trivial
abbrev Rel (s : Box' T) (r r' : α × Box' T) : Prop := r' = (r.1, setX y r.2) ∧ Kept s r.2
theorem kept_same {s s' : Box' T} (a : s'.mine = s.mine) (b : s'.pid = s.pid) (c : s'.toss = s.toss) : Kept s s' := fun i => by
  unfold Inv data at *; rw [a, b, c]; exact ⟨i, fun _ => id⟩
theorem kept_make {s s' : Box' T} {p : Dig} {a b c d : Prop} (h : a ∧ b ∧ c ∧ (∀ q ∈ s.pid, q = p) ∧ d) (e : s'.pid = some p)
    (f : s'.toss = s.toss) : Kept s s' := fun i => by
  refine ⟨by simp [Inv, e], fun x hx => ?_⟩
  unfold data at *; rw [f, e]
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (i.2 (by cases u : s.toss <;> simp_all))
  rwa [hq, h.2.2.2.1 q hq] at hx
theorem kept_toss {s s' : Box' T} {m : ℕ} (h : s.toss = none) (g : s.mine = some m) (a : s'.mine = s.mine) (b : s'.pid = s.pid) :
    Kept s s' := fun i => ⟨by unfold Inv at *; rw [a, b]; exact ⟨i.1, fun _ => i.1 (by simp [g])⟩, by simp [data, h]⟩
def Op.reads : Op T → Prop | .pub _ | .seen _ => True | _ => False
set_option maxHeartbeats 1600000 in
theorem act_both (hl : lv = 10 ∨ lv = 11) (x : Op T) (hx : ¬ Op.reads x) :
    Both (Rel y s) (act C' ld 10 s x) (act C' ld lv (setX y s) x) := by
  rcases hl with rfl | rfl <;> cases x <;> first | exact (hx trivial).elim | skip
  all_goals
    simp only [act, drawOf, dealOf, starOf, kemOf, keyOf, siOf, pairOf, ownF, bothF, hidAt, seedsOf, leadOf, image_eq ld s y (.inl rfl),
      image_eq ld s y (.inr rfl), serves_eq C' s y (.inl rfl), serves_eq C' s y (.inr rfl), discard_eq, Nat.reduceLeDiff, Nat.reduceLT,
      if_true, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, and_true, true_and]
    repeat' first
      | exact both_pure ⟨rfl, kept_same rfl rfl rfl⟩ | exact both_pure ⟨rfl, kept_make ‹_› rfl rfl⟩
      | exact both_pure ⟨rfl, kept_toss ‹_› ‹_› rfl rfl⟩ | exact both_fail | (refine both_must fun _ => ?_) | (refine both_got fun _ _ => ?_)
      | exact calm_pure _ | exact calm_got _ | exact calm_must _ | exact calm_up (uses_sample _) | exact calm_up (uses_cell trivial)
      | exact calm_up (uses_base trivial) | exact calm_up (uses_via (uses_true _) fun z _ => serves_plain C' s _ _ z)
      | apply calm_ite | (refine calm_mapM (fun _ => ?_) _) | (refine calm_bind ?_ fun _ => ?_) | (refine both_bind ?_ fun _ => ?_)
      | exact calm_up (uses_each fun _ => uses_bind (by split; exacts [trivial, image_plain ..]) fun _ => trivial)
      | (split <;> try dsimp only)
end Rime.Estimates.Repair.Still.Keygen.Toss
