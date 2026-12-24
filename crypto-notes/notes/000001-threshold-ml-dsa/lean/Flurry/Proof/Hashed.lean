import Flurry.Proof.HideWorld
import Flurry.Proof.PathsEarlyMove
import Flurry.Proof.BaseVia
import Common.Hops.Main
/-! # The hash of a hidden uniform secret is a uniform key

A program may call a hash at any secret and rest, and at the hidden secret of the owner of a rest. In the second world the latter calls
read an oracle of their own. The program and its further oracles are free, so the step serves any game. -/
noncomputable section
open Common
namespace Flurry.Hashed
open Classical Function Hop PairHide
open scoped ENNReal
variable {N H X Y Z Q σ α : Type} {V : Z → Type} {R : Q → Type} (owner : X → H)

/-- A call at a secret and a rest, or at the hidden secret of the owner of a rest. -/
abbrev Asks (N X Y : Type) : (N × X) ⊕ X → Type := fun _ => Y
/-- The owners hold the secrets t. -/
def real (t : H → N) : (c : (N × X) ⊕ X) → Prog (N × X) (fun _ => Y) Y
  | .inl p => call p
  | .inr x => call (t (owner x), x)
/-- The oracle of the hidden calls, moved by t. -/
def moved [Add Y] (t : H → Y) : (c : (N × X) ⊕ X) → Prog ((N × X) ⊕ X) (Asks N X Y) Y
  | .inl p => call (.inl p)
  | .inr x => (· + t (owner x)) <$> call (.inr x)
theorem serve_at {W : Z → Type} {h : (x : Q) → σ → Prog Z W (R x × σ)} {h' : (x : Q) → Prog Z W (R x)} {s : σ}
    (e : ∀ x, h x s = (·, s) <$> h' x) (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via h' := serve_same e p
theorem lazy_beside {Z' Z'' : Type} {V' : Z' → Type} {V'' : Z'' → Type} (u : (z : Z') → PMF (V' z)) (ν : (z : Z) → PMF (V z))
    (a : (x : Z'') → Prog Z' V' (V'' x)) (q : Prog (Z'' ⊕ Z) (Two V'' V) α) :
    lazy u ((aside ν q).via a) (fun _ => none) = lazy (Common.laws u ν) (q.via (PairHide.under a)) fun _ => none := by
  rw [aside, Common.via_map, serve_under]
  refine (Common.moved _ _ _ _ _ _ _ _ _ _).trans ?_
  congr 1 <;> funext c <;> cases c <;> rfl

abbrev may (h : H) (x : X) : Prop := owner x = h
abbrev Box (N : Type) := Keyed.Call N (may owner)
abbrev Cells (N H X Y : Type) := Keyed.Cell.Ans (N := N) (H := H) fun _ : X => Y
def into : (c : (N × X) ⊕ X) → Prog (Box owner N) (Keyed.Call.Reply (fun _ => Y) (may owner)) Y
  | .inl p => call (Keyed.Call.ask p.1 p.2)
  | .inr x => call (Keyed.Call.eval (owner x) x rfl)
def layer : Layer Unit (Asks N X Y) Bool Unit (Keyed.Call.Reply (N := N) (fun _ => Y) (may owner)) Bool :=
  ⟨Unit, Empty, Nothing, fun _ => .pure (), fun _ => pure ((), ()),
    fun c s => (·, s) <$> (into owner c).via fun y => call (Sum.inl y), fun b _ => pure b⟩
theorem run_layer (B : Caller (Asks N X Y)) : (layer owner).run B = fun _ => (B ()).via (into owner) := by
  funext i
  show aside _ ((B ()).serve (fun c s => (·, s) <$> (into owner c).via fun y => call (Sum.inl y)) () >>= fun r => pure r.1) = _
  rw [serve_still, bind_map_left, bind_pure, ← via_via, aside, Paths.keeps_via, Functor.map_map]; exact id_map _
theorem bounds_into {B : Caller (Asks N X Y)} {v : Gains} (h : v.Bounds Sum.isLeft B) {o : Box owner N → Bool}
    (o1 : ∀ n x, o (.ask n x) = true) (o2 : ∀ x, o (.eval (owner x) x rfl) = false) :
    (v.under id 0).Bounds o fun _ : Unit => (B ()).via (into owner) := by
  rw [← run_layer]
  refine (passes _ _ _ _ _ _ _ _ (layer owner) Sum.isLeft _ id fun c s hc => ?_).1 ⟨()⟩ B v 0 (fun _ => ?_) h
  · rcases c with p | x; swap; · cases hc
    exact ⟨.ask (.inl (.ask p.1 p.2)) .ret, rfl, fun k => ⟨o1 .., le_rfl, fun _ => trivial⟩⟩
  · show (layer owner).Mine _ _ (B ()) () 0
    generalize B () = p
    induction p with
    | ret => trivial
    | draw q k ih => exact fun b _ => ih b
    | ask c k ih => rcases c with p | x; exacts [fun r => ih r, ⟨(congrArg Bool.toNat (o2 x)).le, fun r => (Nat.zero_sub _).symm ▸ ih r⟩]
theorem unif_add {A : Type} [Fintype A] [AddGroup A] (t : A) : (unif A).map (· + t) = unif A := Common.unif_map_equiv (Equiv.addRight t)
variable [Fintype N] [Nonempty N] [Fintype Y] [Nonempty Y]
abbrev cellLaw := Keyed.Cell.law (N := N) (H := H) fun _ : X => unif Y
theorem chance_box {τ : Type} (s : τ) (host : (x : Box owner N) → τ → Prog _ (Cells N H X Y) (x.Reply (fun _ => Y) (may owner) × τ))
    (a : (c : (N × X) ⊕ X) → Prog _ (Cells N H X Y) Y) (e : ∀ c, (into owner c).serve host s = (·, s) <$> a c)
    (p : Prog _ (Asks N X Y) Bool) : (Hop.box cellLaw s host fun _ => True).chance (fun _ => p.via (into owner)) =
      (lazy cellLaw (p.via a) (fun _ => none) true).toReal := by
  refine (fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1.trans ?_
  rw [Hop.play, pure_bind, Common.serve_via, serve_at e, bind_map_left]
  simp only [decide_true, Bool.and_true, bind_pure]
def base (p : N × X) : Keyed.Cell N H X := .base p.1 p.2
def place : (N × X) ⊕ X → Keyed.Cell N H X | .inl p => .base p.1 p.2 | .inr x => .own (owner x) x
def back : (c : (N × X) ⊕ X) → Cells N H X Y (place owner c) → Y | .inl _, y => y | .inr _, y => y
def turn [Add N] (t : H → N) : (c : Keyed.Cell N H X) → Cells N H X Y c → Cells N H X Y c
  | .name h, n => n + t h | .base .., y => y | .own .., y => y
def early : (c : (N × X) ⊕ X) → Prog _ (Cells N H X Y) Y
  | .inl p => call (Keyed.Cell.base p.1 p.2)
  | .inr x => .ask (.name (owner x)) fun n => call (Keyed.Cell.base n x)
variable [Fintype H] [DecidableEq H]
theorem real_le [AddGroup N] (p : Prog _ (Asks N X Y) Bool) :
    (mean (unif (H → N)) fun t => lazy (fun _ => unif Y) (p.via (real owner t)) (fun _ => none) true) ≤
      lazy cellLaw (p.via (early owner)) (fun _ => none) true := by
  have _ (c : Keyed.Cell N H X) : Countable (Cells N H X Y c) := by cases c <;> infer_instance
  have l (t : H → N) := (tables.1 _ _ _ (fun _ : N × X => Y) (Cells N H X Y) (fun _ => unif Y) cellLaw base (fun _ y => y)
    (p.via (real owner t)) (fun a b e => by cases a; cases b; cases e; rfl) fun _ => PMF.map_id _).symm
  have r (t : H → N) := (tables.1 _ _ _ (Cells N H X Y) (Cells N H X Y) cellLaw cellLaw id (turn t) (p.via (early owner))
    injective_id fun c => by
      cases c; exacts [PMF.map_id _, PMF.map_id _, unif_add (t _)]).symm
  rw [← mean_const (unif (H → N)) (lazy cellLaw (p.via (early owner)) (fun _ => none) true)]
  simp only [l, ← mean_ind_eq]
  rw [show (fun _ : H → N => mean (lazy cellLaw (p.via (early owner)) fun _ => none) fun a => ind (a = true)) = _ from
    funext fun t => by rw [r t], ← mean_bind, ← mean_bind]
  refine averaged _ _ _ _ cellLaw (.draw (unif (H → N)) _) (.draw (unif (H → N)) _) _ _ fun g => le_of_eq ?_
  let F (t : H → N) : ℝ≥0∞ :=
    mean (fixed (V := Asks N X Y) (fun | .inl y => g (.base y.1 y.2) | .inr x => g (.base (t (owner x)) x)) p) fun a => ind (a = true)
  show mean ((unif (H → N)).bind _) _ = mean ((unif (H → N)).bind _) _
  rw [mean_bind, mean_bind]
  refine Eq.trans (congrArg _ (funext fun t => ?_)) (Eq.trans (mean_unif_equiv (Equiv.addLeft fun h => g (.name h)) F).symm
    (congrArg _ (funext fun t => ?_)))
  · exact congrArg (mean · _) ((congrArg _ (via_via ..)).trans (fixed_via (by rintro (_ | _) <;> rfl) p))
  · exact congrArg (mean · _) ((congrArg _ (via_via ..)).trans (fixed_via (by rintro (_ | _) <;> rfl) p)).symm
/-- **The step.** The left world hashes uniform secrets. In the right world the hidden calls read their own oracle, moved by any uniform values. -/
theorem near [AddGroup N] [AddGroup Y] (ν : (z : Z) → PMF (V z)) (W : Prog (((N × X) ⊕ X) ⊕ Z) (Two (Asks N X Y) V) Bool) (v : Gains)
    (h : v.Bounds Sum.isLeft fun _ : Unit => aside ν W) : let μ : ℝ := 1 / Fintype.card N
    Near (mean (unif (H → N)) fun t =>
        lazy (Common.laws (fun _ => unif Y) ν) (W.via (PairHide.under (real owner t))) (fun _ => none) true).toReal
      (mean (unif (H → Y)) fun t =>
        lazy (Common.laws (fun _ => unif Y) ν) (W.via (PairHide.under (moved owner t))) (fun _ => none) true).toReal
      (v.hideX 1 0 μ) (v.hideE 1 0 μ) := by
  intro μ
  have k := keysApart N H X (fun _ => Y) (may owner) (fun _ => unif Y) _ _ (fun _ _ _ e e' => e.symm.trans e') 
    (bounds_into owner h (fun _ _ => rfl) fun _ => rfl)
  rw [Keyed.early, Keyed.late, chance_box owner _ _ (early owner) (by rintro (_ | _) <;> rfl),
    chance_box owner _ _ (fun c => back owner c <$> call (place owner c)) (by rintro (_ | _) <;> rfl),
    tables.1 _ _ _ (Asks N X Y) _ (fun _ => unif Y) _ _ _ _ (by rintro (⟨_, _⟩ | _) (⟨_, _⟩ | _) e <;> simp_all [place])
      (by rintro (_ | _) <;> exact PMF.map_id _)] at k
  have e (t : H → Y) : lazy (fun _ => unif Y) ((aside ν W).via (moved owner t)) (fun _ => none) =
      lazy (fun _ => unif Y) (aside ν W) fun _ => none :=
    Eq.trans (by congr 2; funext c; cases c <;> rfl) (tables.1 _ _ _ (Asks N X Y) (Asks N X Y) (fun _ => unif Y) (fun _ => unif Y) id
      (fun | .inl _, y => y | .inr x, y => y + t (owner x)) (aside ν W) injective_id
      (by rintro (_ | _); exacts [PMF.map_id _, unif_add _]))
  simp only [← lazy_beside, e, mean_const]
  exact le_trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (real_le owner _))) k
end Flurry.Hashed
