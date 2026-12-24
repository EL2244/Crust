import Graupel.Proof.OffsetsJoint
import Graupel.Proof.TwoUpHeldRelay
import Graupel.Proof.UpHeldPeek
open Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys)
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends added either)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal
variable {α β σ δ : Type} {E : Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (κ : Keys E)

abbrev Asks (S : Setup E) := Prog (Step S ⊕ Empty) (Two Offsets.Call.Reply Nothing)
def step (q : Step S) : Asks S q.Reply := call (Sum.inl q)
structure Copy (S : Setup E) where
  (s : State S (Vec 5 Fq)) (seen : Rid 128 → Bool) (who : ℕ → ℕ × Party) (mine : ℕ → ℕ → Party → Option S.Share)
def Copy.disks (c : Copy S) : Disks S := ⟨0, fun _ => .gone, c.mine, fun _ => none⟩
def Copy.wrote (c : Copy S) (p name : ℕ) (v : Option S.Share) : Copy S :=
  { c with mine := fun r a k => if r = (c.who p).1 ∧ a = name ∧ k = (c.who p).2 then v else c.mine r a k }
def Copy.listed (c : Copy S) (p : ℕ) : Option (Rid 128 × Party × Values) → Copy S
  | none => c
  | some y => { c with
      s := { c.s with fixed := c.s.fixed || !c.seen y.1, lists := c.s.lists + (!c.seen y.1).toNat }
      seen := update c.seen y.1 true, who := update c.who p (y.1.task.target, y.2.1) }
def after : (q : Step S) → q.Reply → Copy S → Asks S (Copy S)
  | .write p name, b, c => bif b then c.wrote p name <$> step (.peek (c.who p).1 name (c.who p).2) else pure c
  | _, _, c => pure c
def copying : (x : Ask S) → Copy S → Asks S (x.Reply × Copy S)
  | .add e, c => pure ((c.s.add R e).1, { c with s := (c.s.add R e).2 })
  | .sum x r name, c => guarded R c.disks r name c x ((fun y => (y.1, { c with s := y.2 })) <$>
      (c.s.sum R C (added κ.table c.s.e) (direct R (added κ.table c.s.e)) x r (stored c.disks r name)).via fun z => pure (g z))
  | .hand q, c => if q.shows then pure (none, c) else step q >>= fun y => (some y, ·) <$> after q y c
  | .list p ρ, c => if Ranged ρ then (fun y => (y, c.listed p y)) <$> step (.list p (R.weights (added κ.table c.s.e) ρ))
      else pure (none, c)
def verdict (look : Look S α β) (v : Ends E β) (a : α) (s : State S (Vec 5 Fq)) (d : ℕ → ℕ → Party → Option S.Share) :
    Prog Sign.Top (Top.Ans E) Bool := (· && decide (R.Short κ (added κ.table s.e) ∧ s.lists ≤ H)) <$>
  v (look a (fun r name i => (d r name i).map (· - R.targets.ell r i • S.whole κ)) (added κ.table s.e)) κ.table.pk s.t.mus
def copied (look : Look S α β) (v : Ends E β) : Layer (Given S) (Ask.Reply (S := S)) α (Party → S.Share)
    (Offsets.Call.Reply (K := ZQ) (M := S.Share) (N := Values) (n := 128)) Bool where
  σ := Copy S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun d => ((κ.table.toPublic, i), ⟨.start, fun _ => false, 0, fun r a k => if r = 0 ∧ a = 0 then d k else none⟩)) <$>
    each 128 fun k => step (.peek 0 0 k)
  host := copying R C g κ
  last a c := (verdict R H κ look v a c.s c.mine).via fun z => pure (g z)

variable (h : Cell 128 → S.Share × Values) (φ : Rid 128 → Party → PMF Values)
def ans (q : Step S) (d : Disks S) : PMF (q.Reply × Disks S) := R.targets.answer .nothing (fun c => .pure (h c)) φ q d
theorem fixed_answer {Z : Type} {V : Z → Type} (t : (z : Z) → V z) (read : Cell 128 → Prog Z V (S.Share × Values))
    (e : ∀ c, fixed t (read c) = .pure (h c)) (q d) :
    fixed t (R.targets.answer .nothing read (fun ρ j => sample (φ ρ j)) q d) = ans R h φ q d := by
  rw [(Offsets.keeps_fixed t).answer]; simp only [e, PadGame.fix_sample']; rfl
def Knows (who : ℕ → ℕ × Party) (d : Disks S) : Prop := ∀ p ρ i x, d.proc p = .listed ρ i x → who p = (ρ.task.target, i)
variable {R h φ} {who : ℕ → ℕ × Party} {d : Disks S}
theorem Knows.put (k : Knows who d) {p y} (e : ∀ ρ i x, y ≠ .listed ρ i x) : Knows who (d.put p y) := fun p' ρ i x u => by
  by_cases t : p' = p
  · exact (e ρ i x (by simpa [Offsets.State.put, t] using u)).elim
  · exact k p' ρ i x (by simpa [Offsets.State.put, t] using u)
theorem ans_quiet {q : Step S} (n : q.shows = false) (w : ∀ p name, q ≠ .write p name) (k : Knows who d) :
    ∀ r ∈ (ans R h φ q d).support, r.2.disk = d.disk ∧ r.2.echo = d.echo ∧ Knows who r.2 := by
  have one {γ : Type} {y : γ × Disks S} (u : y.2.disk = d.disk ∧ y.2.echo = d.echo ∧ Knows who y.2) :
    ∀ r ∈ (pure y : PMF _).support, r.2.disk = d.disk ∧ r.2.echo = d.echo ∧ Knows who r.2 := fun r m =>
    (PMF.mem_support_pure_iff _ _).1 m ▸ u
  have next {γ γ' : Type} {P : γ' → Prop} {p : PMF γ} {f : γ → PMF γ'} (u : ∀ a, ∀ r ∈ (f a).support, P r) :
    ∀ r ∈ (p >>= f).support, P r := fun r m => let ⟨a, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; u a r m
  rcases q with _ | _ | _ | _ | _ | _ | _ | _
  case list | opens | peek => exact (Bool.noConfusion n)
  case write => exact (w _ _ rfl).elim
  all_goals rw [ans, Offsets.Setting.answer]
  · refine one ?_
    split
    exacts [either (fun y : _ × Disks S => y.2.disk = d.disk ∧ y.2.echo = d.echo ∧ Knows who y.2) (fun _ => ⟨rfl, rfl, k.put nofun⟩)
      ⟨rfl, rfl, k⟩, ⟨rfl, rfl, k⟩]
  · exact one (either (fun y : _ × Disks S => y.2.disk = d.disk ∧ y.2.echo = d.echo ∧ Knows who y.2)
      (fun _ => ⟨rfl, rfl, k.put nofun⟩) ⟨rfl, rfl, k⟩)
  · split
    exacts [either (fun p : PMF (_ × Disks S) => ∀ r ∈ p.support, r.2.disk = d.disk ∧ r.2.echo = d.echo ∧ Knows who r.2)
      (fun _ => next fun _ => next fun _ => one ⟨rfl, rfl, k.put nofun⟩)
      (one ⟨rfl, rfl, k⟩), one ⟨rfl, rfl, k⟩]
  · split
    exacts [either (fun p : PMF (_ × Disks S) => ∀ r ∈ p.support, r.2.disk = d.disk ∧ r.2.echo = d.echo ∧ Knows who r.2)
      (fun _ => next fun _ => one ⟨rfl, rfl, k.put nofun⟩)
      (one ⟨rfl, rfl, k⟩), one ⟨rfl, rfl, k⟩]
theorem ans_write (k : Knows who d) (p name) : ∃ r, ans R h φ (.write p name) d = .pure r ∧ r.2.echo = d.echo ∧ Knows who r.2 ∧
    r.2.disk = if r.1 then fun t a j => if t = (who p).1 ∧ a = name ∧ j = (who p).2 then r.2.disk (who p).1 name (who p).2
      else d.disk t a j else d.disk := by
  refine ⟨_, rfl, ?_⟩
  split
  · next ρ i x e =>
    by_cases n : d.disk ρ.task.target name i = none
    · rw [if_pos n]; exact ⟨rfl, k.put nofun, by simp [k p ρ i x e]⟩
    · rw [if_neg n]; exact ⟨rfl, k, rfl⟩
  · exact ⟨rfl, k, rfl⟩
theorem ans_list (k : Knows who d) (p w) : ∃ r, ans R h φ (.list p w) d = .pure r ∧ r.2.disk = d.disk ∧ (r = (none, d) ∨
    ∃ y, r.1 = some y ∧ r.2.echo = update d.echo y.1 (some w) ∧ Knows (update who p (y.1.task.target, y.2.1)) r.2) := by
  refine ⟨_, rfl, ?_⟩
  split
  · next ρ i x e =>
    refine either (fun r : Option (Rid 128 × Party × Values) × Disks S => r.2.disk = d.disk ∧ (r = (none, d) ∨ ∃ y, r.1 = some y ∧
      r.2.echo = update d.echo y.1 (some w) ∧ Knows (update who p (y.1.task.target, y.2.1)) r.2))
      (fun _ => ⟨rfl, .inr ⟨_, rfl, rfl, fun p' ρ' i' x' u => ?_⟩⟩) ⟨rfl, .inl rfl⟩
    by_cases t : p' = p
    · obtain ⟨rfl, rfl, -⟩ : ρ = ρ' ∧ i = i' ∧ x.1 = x' := by simpa [Offsets.State.put, t] using u
      simp [t]
    · rw [update_of_ne t]; exact k p' ρ' i' x' (by simpa [Offsets.State.put, t] using u)
  · exact ⟨rfl, .inl rfl⟩
theorem guarded_cases {Q τ : Type} {V : Q → Type} (d : Disks S) (r name) (x : Up.Sums.Call) :
    (∃ y, x = .moment y ∧ ¬ ∀ j ∈ y.set \ R.bad r, (d.disk r (name j) j).isSome) ∨
    (∀ y, x = .moment y → ∀ j ∈ y.set \ R.bad r, (d.disk r (name j) j).isSome) ∧
      ∀ (s : τ) (p : Prog Q V (x.Reply E × τ)), guarded R d r name s x p = p := by
  rcases x with _ | _ | y | _ | _
  case moment =>
    by_cases u : ∀ j ∈ y.set \ R.bad r, (d.disk r (name j) j).isSome
    exacts [.inr ⟨fun _ e => (by cases e; exact u), fun _ _ => if_pos u⟩, .inl ⟨y, rfl, u⟩]
  all_goals exact .inr ⟨fun _ e => (by cases e), fun _ _ => rfl⟩
end Graupel.Proof.Two.Up.Held
