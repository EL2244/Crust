import Glaze.Game.Proof.Generated.PlantPlan
import Common.Threshold.Proof.Simulate
import Common.Tools.Law
/-! # Changes of masks and contributions in the machine

Most answers of the machine read no mask and no contribution. They commute with each change of these. -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {α β σ τ : Type}

/-! ## Programs that avoid some calls -/
section Free
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {P : Q → Prop}
/-- All calls on all paths meet `P`. -/
def Free (P : Q → Prop) : Prog Q A α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Free P (k b)
  | .ask x k => P x ∧ ∀ r, Free P (k r)
theorem Free.pure (a : α) : Free P (pure a : Prog Q A α) := trivial
theorem Free.sample (p : PMF α) : Free P (sample p : Prog Q A α) := fun _ => trivial
theorem Free.call {x : Q} (h : P x) : Free P (call (R := A) x) := ⟨h, fun _ => trivial⟩
theorem Free.bind {p : Prog Q A α} {f : α → Prog Q A β} (h : Free P p) (h' : ∀ a, Free P (f a)) : Free P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Free.map {p : Prog Q A α} (f : α → β) (h : Free P p) : Free P (f <$> p) := h.bind fun _ => trivial
theorem Free.each {n} {f : Fin n → Prog Q A α} (h : ∀ i, Free P (f i)) : Free P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Free.across {ι : Type} [Fintype ι] {f : ι → Prog Q A α} (h : ∀ i, Free P (f i)) : Free P (across f) := (Free.each fun _ => h _).map _
theorem Free.via {g : (x : Q') → Prog Q A (A' x)} (h : ∀ x, Free P (g x)) (p : Prog Q' A' α) : Free P (p.via g) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact (h x).bind ih
theorem Free.serve (abs : σ → τ) {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {h' : (x : Q) → τ → Prog Q' A' (A x × τ)}
    (e : ∀ x s, P x → h' x (abs s) = (fun r => (r.1, abs r.2)) <$> h x s) {p : Prog Q A α} (hp : Free P p) (s : σ) :
    p.serve h' (abs s) = (fun r => (r.1, abs r.2)) <$> p.serve h s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, fun b => ih b (hp b)]
  | hc x k ih => simp only [serve_seq, serve_call, e x s hp.1, bind_map_left, map_bind, fun b => ih b (hp.2 b)]
/-- Calls that a host answers from its state with no change. -/
theorem serve_each_fixed (h : (x : Q) → σ → Prog Q' A' (A x × σ)) {n} {f : Fin n → Prog Q A α} {a : Fin n → α} {s : σ}
    (e : ∀ i, (f i).serve h s = pure (a i, s)) : (each n f).serve h s = pure (a, s) := by
  induction n with
  | zero => exact congrArg (fun v => Prog.ret (v, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, serve_seq, e, pure_bind, ih fun i => e i.succ, serve_pure]
    exact congrArg (fun v => pure (v, s)) (Fin.cons_self_tail a)
theorem upd_ne {ι : Type} {V : ι → Type} {i : DecidableEq ι} {a b : ι} (h : a ≠ b) (x : V b) (f : ∀ c, V c) : update f b x a = f a :=
  update_of_ne h x f
theorem upd_self {ι : Type} {V : ι → Type} {i : DecidableEq ι} (a : ι) (x : V a) (f : ∀ c, V c) : update f a x a = x := update_self a x f
/-- The change `a` of a table leaves the cell `n` alone. -/
def Spares {ι : Type} (a : (ι → Option α) → ι → Option α) (n : ι) : Prop := ∀ T, a T n = T n ∧ ∀ x, a (update T n x) = update (a T) n x
theorem Spares.cell {ι : Type} {a : (ι → Option α) → ι → Option α} {n : ι} (h : Spares a n) (T) (d : Prog Q A α) :
    cell (a T) n d = (fun r => (r.1, a r.2)) <$> cell T n d := by
  unfold Game.cell
  rw [(h T).1]
  cases T n with
  | none => simp only [Option.elim, Functor.map_map, (h T).2]
  | some x => rfl
theorem cell_some {ι : Type} {T : ι → Option α} {n : ι} {x : α} (h : T n = some x) (d : Prog Q A α) : cell T n d = pure (x, T) := by
  unfold Game.cell; rw [h]; rfl
theorem cell_grows {ι : Type} (T : ι → Option α) (n : ι) (d : Prog Q A α) :
    Leaves (fun r => ∀ c x, T c = some x → r.2 c = some x) (cell T n d) := by
  unfold Game.cell
  rcases e : T n with _ | y
  · refine Leaves.map _ (Leaves.of_forall (fun a c x h => ?_) _)
    exact (update_of_ne (by rintro rfl; cases e.symm.trans h) ..).trans h
  · exact fun _ _ h => h
end Free

/-! ## Changes -/
abbrev Cell (Γ : Setting) := Entries Γ.ρ × Party Γ.ρ × Party Γ.ρ
abbrev Opened (Γ : Setting) := Entries Γ.ρ → Option (Party Γ.ρ → Part)
structure Tweak (Γ : Setting) where
  (masks : (Cell Γ → Option Part) → Cell Γ → Option Part) (parts : Opened Γ → Opened Γ) (part : Party Γ.ρ × ℕ → Part → Part)
def Tweak.on (t : Tweak Γ) (m : Mach Γ R) : Mach Γ R :=
  { m with board := { m.board with masks := t.masks m.board.masks }, parts := t.parts m.parts
           secrets := fun p => { m.secrets p with part := t.part p (m.secrets p).part } }
def Tweak.lift (t : Tweak Γ) (r : α × Mach Γ R) : α × Mach Γ R := (r.1, t.on r.2)
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ) (X : Fin R → Full Γ) (t : Tweak Γ) (m : Mach Γ R)

theorem read_on (z) : (t.on m).read z = t.lift <$> m.read z := by
  show (m.table z).elim _ _ = _
  unfold Mach.read
  cases m.table z with
  | none => simp only [Option.elim, Functor.map_map]; rfl
  | some x => rfl
/-- The call reads no mask that `t` changes. -/
def Tweak.Misses (c : Option (Party Γ.ρ)) : Ask₅ Γ → Prop
  | .mask v l => ∀ i ∈ c, Spares t.masks (v, min i l, max i l)
  | _ => True
theorem ask_on (c x) (h : t.Misses c x) : (t.on m).ask C c x = t.lift <$> m.ask C c x := by
  unfold Mach.ask
  cases x with
  | sign x => cases c <;> rfl
  | check l x => rfl
  | send v U l s => simp only [board, map_pure]; split_ifs <;> rfl
  | read v U => rfl
  | mask v l =>
    cases c with
    | none => rfl
    | some i =>
      simp only [board, Option.elim, Functor.map_map]
      rw [show (t.on m).board.masks = t.masks m.board.masks from rfl, (h i rfl).cell, Functor.map_map]; rfl
  | coins x y =>
    simp only [board]
    rw [show (t.on m).board.Certified x = m.board.Certified x from rfl]
    split_ifs <;> simp only [Functor.map_map] <;> rfl
/-- The call is no read of a mask. -/
def Plain : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Prop | .inr (.mask ..) => False | _ => True
theorem low_ora_on (k i v) (y : Hash₃ Γ ⊕ Ora₅ Γ.ρ) : low C k i v (.inl y) (t.on m) = t.lift <$> low C k i v (.inl y) m := by
  rcases y with z | z
  · simp only [low, Functor.map_map]; rfl
  · cases z <;> simp only [low] <;> (try split_ifs) <;> first | exact read_on t m _ | (simp only [Functor.map_map]; rfl) | rfl
theorem low_on (k i v y) (h : Plain y) : low C k i v y (t.on m) = t.lift <$> low C k i v y m := by
  rcases y with y | x
  · exact low_ora_on C t m k i v y
  · exact ask_on C t m _ x (by cases x <;> first | trivial | exact h.elim)
theorem low_four : low (R := R) C 4 = low C 5 := by
  funext i v y m
  rcases y with (z | z) | x
  · rfl
  · cases z <;> simp only [low, Nat.reduceLeDiff, true_and, if_true]
  · rfl
theorem numbering_on (k v) : numbering C k X v (t.on m) = t.on <$> numbering C k X v m := by
  unfold numbering
  show (if h : (∀ l ∉ C, m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R then _ else _) = _
  split_ifs
  · simp only [map_bind, map_pure]; rfl
  · rfl
  · rfl
theorem allows_on (y) : (t.on m).Allows C n Qr R₀ y = m.Allows C n Qr R₀ y := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · rfl
  · rfl
  · cases x <;> rfl
  · cases x <;> rfl
theorem before_on (y) : (t.on m).before C y = t.on (m.before C y) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · rfl
  · rfl
  · rfl
  · cases x <;> rfl
theorem after_on (y a) : (t.on m).after y a = t.on (m.after y a) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · rfl
  · rfl
  · rfl
  · cases x
    case digests => simp only [Mach.after]; split_ifs <;> rfl
    case test => simp only [Mach.after]; split_ifs <;> rfl
    case session => cases a <;> rfl
    all_goals rfl
/-- The state on which the machine answers. -/
def ready (y : Inner Γ) : Mach Γ R := (m.halt (¬ m.Allows C n Qr R₀ y)).before C y
theorem ready_on (y) : ready C n Qr R₀ (t.on m) y = t.on (ready C n Qr R₀ m y) := by
  unfold ready
  rw [allows_on, ← before_on]; rfl
theorem won_on (x M) : (t.on m).Won C x M = m.Won C x M := rfl

/-! ## The answers at the last two levels -/
def coined (i : Party Γ.ρ) (run : ℕ) (v : Entries Γ.ρ) (c : B32) : Mach Γ R :=
  { m with table := update m.table (.coin i c) (some (v i).digest)
           opened := update m.opened v (update (m.opened v) i (some (c, (m.secrets (i, run)).seeds))) }
theorem coined_on (i run v c) : coined (t.on m) i run v c = t.on (coined m i run v c) := rfl
theorem answer_coin {k} (hk : 2 ≤ k) (i run v) : answer test C k X (.act i run (.coin v)) m =
    sample (Common.unif B32) >>= fun c => (c, ·) <$> numbering C k X v (coined m i run v c) := by
  simp only [answer, if_pos hk]; rfl
def seeded (v : Entries Γ.ρ) (salt : Dig) (A : Mat) (y : Dig × Rho) (A' : Mat) : Mach Γ R :=
  { m with seed := update m.seed v (y.1, y.2, A') }.halt (salt ≠ y.1 ∨ A ≠ A')
theorem seeded_on (v salt A y A') : seeded (t.on m) v salt A y A' = t.on (seeded m v salt A y A') := rfl
/-- The contribution of `i` with no masks. -/
def bare (x : Full Γ) (i : Party Γ.ρ) (A : Mat) : Part :=
  let σ := ∑ U with Deals i U, (x.1.2.1.heldBy i).piece U; (modPair (σ + x.2 i), image A σ)
def bound (x : Full Γ) (i : Party Γ.ρ) (run : ℕ) (part : Part) : Mach Γ R :=
  let d := x.1.2.1.heldBy i
  { m with secrets := update m.secrets (i, run) { m.secrets (i, run) with
      key := ⟨d.piece, update d.estimate ∅ 0⟩, pair := fun l => x.1.2.2 (min i l) (max i l), part } }
def masking (k : ℕ) (i : Party Γ.ρ) (v : Entries Γ.ρ) : OnHash Γ ((Party Γ.ρ → Part) × Mach Γ R) :=
  if 5 ≤ k then pure (0, m) else (forMembers (M := Calls₅ Γ) (univ.erase i) 0 fun l => ask₅ (.mask v l)).serve (low C k i v) m
def committing (k : ℕ) (i : Party Γ.ρ) (run : ℕ) (t : Trail Γ.ρ) (salt : Dig) (A : Mat) : OnHash Γ (Dig × Mach Γ R) :=
  (m.number (t.step 1)).elim (byCode test C k i run (t.step 1) (.commit t salt A) m) fun r => do
    let y ← masking C m k i (t.step 1)
    (·, bound y.2 (X r) i run (trim Γ.ρ (bare (X r) i A + signed univ i y.1))) <$> sample (Common.unif Dig)
theorem answer_commit {k} (hk : 4 ≤ k) (i run t salt A) : answer test C k X (.act i run (.commit t salt A)) m = (do
    let y ← m.read (.salt (t.step 1) (m.coins (t.step 1))); let a ← y.2.read (.matrix y.1.2)
    committing test C X (seeded a.2 (t.step 1) salt A y.1 a.1) k i run t salt A) := by
  simp only [answer, if_pos hk]
  refine bind_congr fun y => bind_congr fun a => ?_
  unfold committing masking
  show _ = (a.2.number (t.step 1)).elim _ _
  show (match a.2.number (t.step 1) with | none => _ | some r => _) = _
  cases a.2.number (t.step 1) with
  | none => rfl
  | some r => simp only [Option.elim]; split_ifs <;> rfl
def unsealing (i : Party Γ.ρ) (t : Trail Γ.ρ) (part : Part) : OnHash Γ ((Part × B32) × Mach Γ R) := do
  let fresh ← sample (Common.unif B32)
  pure ((part, fresh), { m with table := update m.table (.commit i (t.take 4) part fresh) (some (t.step 5 i).digest) })
theorem answer_open_four (i run t) : answer test C 4 X (.act i run (.open t)) m = unsealing m i t (m.secrets (i, run)).part := rfl
theorem answer_open_five (i run t) : answer test C 5 X (.act i run (.open t)) m =
    (m.number (t.step 1)).elim (unsealing m i t (m.secrets (i, run)).part) fun r =>
      ((m.parts (t.step 1)).elim (drawParts C (X r) (t.step 1) m) fun p => pure (p, m)) >>= fun y => unsealing y.2 i t (y.1 i) := by
  simp only [answer, Nat.reduceLeDiff, if_true, le_refl]
  cases m.number (t.step 1) with
  | none => rfl
  | some r => simp only [Option.elim, bind_map_left]; rfl
theorem unsealing_on (i u part) : unsealing (t.on m) i u part = t.lift <$> unsealing m i u part := rfl

end Glaze.Game.Generated.Plant.Masking
