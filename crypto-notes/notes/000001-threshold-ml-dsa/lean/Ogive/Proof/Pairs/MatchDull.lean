import Ogive.Proof.Pairs.MatchPlan
/-! # Code on names that touches neither blocks nor the core -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
variable {slots : Bool} {Γ : Setting} {α β σ : Type}
theorem leaves_eval {Z : Type} {V : Z → Type} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (G) : P (eval G p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem quiet_of_dull {p : Below slots Γ α} (n : NoDraw p) (o : Only (fun y => Soft y ∧ Idle y) p) : Quiet p := by
  induction p with
  | ret a => trivial
  | draw => exact n
  | ask x k ih => exact ⟨o.1.1, fun r => ih r (n r) (o.2 r)⟩
def Dull (ans : Answers slots Γ) (G : Table slots Γ) (x : Code slots Γ α) : Prop :=
  Grows ans G NoCommit x ∧ ∀ t, Only (fun y => Soft y ∧ Idle y) (x t)
namespace Dull
variable {ans : Answers slots Γ} {G : Table slots Γ} {x y : Code slots Γ α}
theorem quiet (h : Dull ans G x) (t) : Quiet (x t) := quiet_of_dull (h.1.1 t) (h.2 t)
theorem pure (a : α) : Dull ans G (Pure.pure a : Code slots Γ α) := ⟨.pure a, fun _ => trivial⟩
theorem bind {f : α → Code slots Γ β} (h : Dull ans G x) (h' : ∀ a, Dull ans G (f a)) : Dull ans G (x >>= f) :=
  ⟨h.1.bind fun a => (h' a).1, fun t => (h.2 t).bind fun r => (h' r.1).2 r.2⟩
theorem map (j : α → β) (h : Dull ans G x) : Dull ans G (j <$> x) := ⟨h.1.map j, fun t => (h.2 t).bind fun _ => trivial⟩
theorem op {z : Op slots Γ} (h : ∀ y, z ≠ .pub y := by nofun) (o : Soft z ∧ Idle z := by trivial) : Dull ans G (Sym.op z) :=
  ⟨.op h, fun _ => ⟨o, fun _ => trivial⟩⟩
theorem mark (e : Event slots Γ) (o : Idle (.mark e) := by trivial) : Dull ans G (Sym.mark e) := op nofun ⟨trivial, o⟩
theorem check (c : Prop) : Dull ans G (Sym.check c : Code slots Γ _) := op nofun ⟨trivial, trivial⟩
theorem ite {c : Prop} [Decidable c] (h : Dull ans G x) (h' : Dull ans G y) : Dull ans G (if c then x else y) := by split_ifs <;> assumption
theorem elim {o : Option β} {f : β → Code slots Γ α} (h : Dull ans G x) (h' : ∀ b, Dull ans G (f b)) : Dull ans G (o.elim x f) := by
  cases o; exacts [h, h' _]
theorem step {x : OptionT (Code slots Γ) α} {f : α → OptionT (Code slots Γ) β} (h : Dull ans G x.run) (h' : ∀ a, Dull ans G (f a).run) :
    Dull ans G (x >>= f).run := ⟨h.1.step fun a => (h' a).1, fun t => (h.2 t).bind fun | (some a, t') => (h' a).2 t' | (none, _) => trivial⟩
theorem lift (h : Dull ans G x) : Dull ans G (OptionT.lift x).run := h.bind fun _ => pure _
theorem orElse {s : σ} {x : OptionT (Code slots Γ) (α × σ)} (h : Dull ans G x.run) : Dull ans G (Ogive.orElse s x) := h.map _
variable (e : ∀ z, ans (.pub z) = G z)
include e
theorem run {p : Pairs.Code slots Γ α} (n : NoDraw p) (o : Only NoCommit p) : Dull ans G (Sym.run p) := ⟨.run e n o, fun t => by
  clear o
  induction p generalizing t with
  | ret a => trivial
  | draw => exact n.elim
  | ask z k ih =>
    refine Only.bind (p := look z t) ?_ fun r => ih r.1 (n r.1) r.2
    rcases z with y | z <;> exact ⟨⟨trivial, trivial⟩, fun _ => trivial⟩⟩
variable (A : Mat) (tv : Vec 6 Fq) (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (n : ℕ)
theorem H {z : Point slots Γ} (m : Mild z) : Dull ans G (Sym.run (Ogive.H z)) := run e (noDraw_H _) (wide_noCommit.H m)
theorem via (u) : Dull ans G (via pid S p x u) :=
  ite (run e (noDraw_bind (noDraw_taken _ _ _ _) fun _ => noDraw_read _ _) (.bind (only_taken trivial) fun _ => wide_noCommit.read ..))
    (bind op fun _ => ite ((mark _).bind fun _ => op) op)
theorem bodiesA (l k used out c) : Dull ans G (bodiesA A rest pid S p x n l k used out c) := by
  have w := wide_noCommit (slots := slots) (Γ := Γ)
  induction l generalizing k used out c with
  | nil => exact pure _
  | cons y l ih =>
    exact (run e (noDraw_tested _ _ _ _ _ _) (w.tested trivial ..)).bind fun _ => (mark _).bind fun _ => bind (H e trivial) fun _ => (via e ..).bind fun _ =>
      bind (run e (noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_H _) (.bind (w.keys trivial ..) fun _ => w.H trivial)) fun _ =>
      bind (H e trivial) fun _ => bind (run e (noDraw_ite (noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_H _) (noDraw_bind trivial fun _ => noDraw_H _))
        (.ite (fun _ => .bind (w.keys trivial ..) fun _ => w.H trivial) fun _ => .bind (.pure _) fun _ => w.H trivial)) fun _ => ih ..
theorem enterA (d₁ c coin) : Dull ans G (enterA pid S p x d₁ c coin).run := by
  have w := wide_noCommit (slots := slots) (Γ := Γ)
  unfold Sym.enterA; split
  · exact step (lift (run e (noDraw_coinOf _ _ _ _) (w.coinOf trivial _))) fun _ => step (pure _) fun _ => lift <| bind (H e trivial) fun _ =>
      (mark _).bind fun _ => (mark _).bind fun _ => bind (run e (noDraw_stream _ _ _ _) (w.stream trivial _)) fun _ =>
      (via e ..).bind fun _ => bind (run e (noDraw_begin _ _ _ _) (w.begin trivial _)) fun _ => pure _
  · exact pure _
  · exact pure _
theorem flagsA (i k d₁ start m coin) : Dull ans G (flagsA A tv rest i k d₁ start m coin) :=
  have w := wide_noCommit (slots := slots) (Γ := Γ)
  orElse <| step (pure _) fun _ => step (pure _) fun _ => step (pure _) fun _ => step (lift ((check _).bind fun _ => mark _)) fun _ =>
    step (enterA e ..) fun _ => lift <| bind (run e (noDraw_picks _ _ _ _ _ _ _) (w.picks (fun _ _ _ => trivial) ..)) fun _ =>
    bind (run e (noDraw_filled _ _ _ _ _ _ _) (w.filled trivial ..)) fun _ => (bodiesA e ..).bind fun _ => pure _
end Dull
theorem Low.dull {A s} {c : Cells slots Γ} {t ℓ T t' κ} (h : Low s c t ℓ T t' κ) {x : Code slots Γ α} (d : Dull (said A s c T) (shown c T) x) :
    Low s c (eval (said A s c T) (x t)).2 (asked (said A s c T) (x t) ++ ℓ) T t' κ := h.grows A d.1 fun y m => ((d.2 t).asked _ y m).2
/-- The real Flags calls no commitment. -/
theorem realBodies_only (pid) (S : Seats slots Γ) (p x w) {how : Place → Pairs.Code slots Γ _} (o : ∀ y, Only NoCommit (how y)) (l m used out c) :
    Only NoCommit (bodies pid S p x w how l m used out c) := by
  have k := wide_noCommit (slots := slots) (Γ := Γ)
  induction l generalizing m used out c with
  | nil => trivial
  | cons y l ih =>
    refine (o y).bind fun ⟨flag, z⟩ => Only.bind (k.H trivial) fun _ => (only_taken trivial).bind fun _ => Only.bind (k.H trivial) fun _ =>
      (k.keys trivial ..).bind fun _ => Only.bind (k.H trivial) fun _ => Only.bind (k.H trivial) fun _ => ?_
    cases flag
    · exact (Only.pure _).bind fun _ => Only.bind (k.H trivial) fun _ => ih ..
    · exact (k.keys trivial ..).bind fun _ => Only.bind (k.H trivial) fun _ => ih ..
theorem realEnter_only (pid) (S : Seats slots Γ) (p x d₁ c coin) : Only NoCommit (enter pid S p x d₁ c coin).run := by
  have k := wide_noCommit (slots := slots) (Γ := Γ)
  unfold enter; split
  · exact .step (.lift (k.coinOf trivial _)) fun _ => .step trivial fun _ => .lift <| Only.bind (k.H trivial) fun _ => (k.stream trivial _).bind fun _ =>
      (only_taken trivial).bind fun _ => Only.bind (k.H trivial) fun _ => (k.begin trivial _).bind fun _ => trivial
  · trivial
  · trivial
theorem realFlags_only (A t s) (k : Pairs.Keeper slots Γ) (d₁ start n coin) : Only NoCommit (flags A t s k d₁ start n coin) :=
  have w := wide_noCommit (slots := slots) (Γ := Γ)
  .orElse <| .step trivial fun _ => .step trivial fun _ => .step trivial fun _ => .step (realEnter_only ..) fun _ => .lift <|
    (w.picks (fun _ _ _ => trivial) ..).bind fun _ => (w.filled trivial ..).bind fun _ => (realBodies_only _ _ _ _ _ (fun _ => w.tested trivial ..) ..).bind fun _ => trivial
end Ogive.Pairs.Sym.Fit
