import Gyre.Async.Statement.Game.Calls
import Common.OracleGames.Proof.HidePlainTop
import Common.OracleGames.Proof.Law
import Common.OracleGames.Statement.HashChain
noncomputable section
namespace Common.Link.Looks
open Classical Function Common.Ahead
open Gyre.Async.Base (table)
open scoped ENNReal
variable {X Y α β : Type}

abbrev Pl (X Y α : Type) := Prog (Probe X) (fun _ => Y) α
def note (c : Probe X) (y : Y) (D : Finset (X × Y)) : Finset (X × Y) := if c matches .look _ then insert (c.point, y) D else D
def ans (g : X → Y) (c : Probe X) (D : Finset (X × Y)) : Y × Finset (X × Y) := (g c.point, note c (g c.point) D)
def Within (S : Finset X) (g : X → Y) : Pl X Y α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Within S g (k b)
  | .ask c k => c.point ∈ S ∧ Within S g (k (g c.point))
inductive Runs (S : Finset X) (g : X → Y) : Pl X Y α → Finset (X × Y) → α → Finset (X × Y) → Prop
  | ret (b D) : Runs S g (.ret b) D b D
  | ask {c k D b D'} : c.point ∈ S → Runs S g (k (g c.point)) (note c (g c.point) D) b D' → Runs S g (.ask c k) D b D'
theorem Runs.bind {S : Finset X} {g : X → Y} {t : Pl X Y α} {D b D'} (h : Runs S g t D b D') (f : α → Pl X Y β)
    (φ : β → Finset (X × Y) → ℝ≥0∞) :
    (Within S g (f b) → Within S g (t.bind f)) ∧ val (ans g) φ (t.bind f) D = val (ans g) φ (f b) D' := by
  induction h with
  | ret b D => exact ⟨id, rfl⟩
  | ask hc _ ih => exact ⟨fun w => ⟨hc, ih.1 w⟩, (val_ask ..).trans ih.2⟩

variable [Fintype Y] [Nonempty Y]
theorem resample {S : Finset X} (z : S) (G : (S → Y) → ℝ≥0∞) :
    mean (unif Y) (fun v => mean (unif (S → Y)) fun f => G (update f z v)) = mean (unif (S → Y)) G := by
  let e : (S → Y) × Y → (S → Y) × Y := fun y => (update y.1 z y.2, y.1 z)
  have he : Involutive e := fun y => by simp [e]
  refine (mean_comm ..).trans ((mean_unif_prod fun y : (S → Y) × Y => G (e y).1).symm.trans ?_)
  refine (mean_unif_equiv (Involutive.toPerm e he) fun y => G y.1).trans ((mean_unif_prod _).trans ?_)
  simp only [mean_const]
variable [Zero Y]
def merge {S : Finset X} (T : X → Option Y) (f : S → Y) (y : X) : Y := (T y).getD (table S f y)
omit [Fintype Y] [Nonempty Y] in
theorem merge_update {S : Finset X} {T : X → Option Y} {z : X} (hz : z ∈ S) (h : T z = none) (f : S → Y) (v : Y) :
    merge (update T z (some v)) f = merge T (update f ⟨z, hz⟩ v) := by
  funext y
  by_cases e : y = z
  · subst e; simp [merge, table, h, hz]
  · by_cases hy : y ∈ S <;> simp [merge, table, e, hy]
theorem lazy_table (S : Finset X) (Wn : Finset (X × Y) → Prop) (P : Pl X Y α) : ∀ D (T : X → Option Y),
    (∀ g : X → Y, (∀ y v, T y = some v → g y = v) → Within S g P) →
    lazy (fun _ => unif Y) ((((fun _ => ()) <$> P).serve HashChain.answer D).bind fun r => .ret (decide (Wn r.2))) T true =
      mean (unif (S → Y)) fun f => val (ans (merge T f)) (fun _ D => ind (Wn D)) P D := by
  induction P with
  | ret a =>
    intro D T _
    refine Eq.trans ?_ (mean_const _ (ind (Wn D))).symm
    show PMF.pure _ true = _
    by_cases e : Wn D <;> simp [ind, e]
  | draw p k ih =>
    intro D T hw
    exact ((PMF.bind_apply ..).trans (mean_congr _ fun b hb => ih b D T fun g hg => hw g hg b hb)).trans (mean_comm ..)
  | ask c k ih =>
    intro D T hw
    have hz : c.point ∈ S := (hw (fun y => (T y).getD 0) fun y v e => by simp [e]).1
    simp only [val_ask]
    cases e : T c.point with
    | some v =>
      refine (congrArg (· true) (lazy_ask_some (ν := fun _ => unif Y) _ e)).trans ?_
      refine (ih v (note c v D) T fun g hg => hg _ _ e ▸ (hw g hg).2).trans (mean_congr _ fun f _ => ?_)
      simp only [ans, merge, e, Option.getD_some]
    | none =>
      refine (congrArg (· true) (lazy_ask_none (ν := fun _ => unif Y) _ e)).trans ((PMF.bind_apply ..).trans ?_)
      refine Eq.trans (mean_congr _ fun v _ => ?_) (resample ⟨_, hz⟩ _)
      refine (ih v (note c v D) _ fun g hg => ?_).trans (mean_congr _ fun f _ => ?_)
      · have := (hw g fun y u hy => hg y u (ext_update e v y u hy)).2
        rwa [hg c.point v (update_self ..)] at this
      · have : merge T (update f ⟨_, hz⟩ v) c.point = v := by rw [← merge_update hz e]; simp [merge]
        simp only [ans, this, merge_update hz e]
end Common.Link.Looks
