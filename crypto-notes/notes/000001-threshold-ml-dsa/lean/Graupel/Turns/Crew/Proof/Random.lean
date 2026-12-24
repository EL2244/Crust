import Graupel.Turns.Crew.Proof.RandomKeys
/-! # Graupel by turns: random functions in place of the PRF -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed)
open scoped ENNReal
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}
variable (F : Primitives E) (Z : Sizes) (C : Finset Party) (win : Goal (scheme F Z) α)

/-- A game that answers by a route, with no state. -/
theorem chance_routed (ν : (z : Q') → PMF (R' z)) (r : (x : Q) → Prog Q' R' (R x)) (D : Prog Q R Bool) :
    (Game.on ν (pure ((), ())) (fun c u => (·, u) <$> r c) fun b _ => pure b).chance (fun _ => D) =
      (lazy ν (D.via r) (fun _ => none) true).toReal := by
  rw [chance_on, play, pure_then, serve_kept (r := r) fun _ => rfl, map_then, bind_pure]
/-- Private oracles and the oracles below, as one family. -/
theorem lazy_aside {P : Type} {V : P → Type} (ν : (z : Q') → PMF (R' z)) (ν' : (z : P) → PMF (V z)) (r : (x : Q) → Prog Q' R' (R x))
    (p : Prog (Q ⊕ P) (Two R V) β) : lazy ν ((aside ν' p).via r) (fun _ => none) = lazy (laws ν ν') (p.via fun
      | .inl x => (r x).via fun z => call (R := Two R' V) (Sum.inl z)
      | .inr z => call (R := Two R' V) (Sum.inr z)) fun _ => none := by
  rw [← Out.lazy_side, aside, aside, Hop.via_map, Hop.via_serve, Proof.Text.serve_via]
  congr 3
  funext x T
  rcases x with x | z
  · rw [serve_via', serve_kept (r := call) fun _ => rfl, via_self]; exact (Hop.via_map ..).trans (by rw [via_call])
  · show _ = (keeps ν' (.inr z) T >>= _)
    simp only [keeps]
    cases T z <;> rfl
where serve_via' {σ γ : Type} {Q₁ Q₂ Q₃ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {f : (x : Q₁) → Prog Q₂ R₂ (R₁ x)}
    {h : (y : Q₂) → σ → Prog Q₃ R₃ (R₂ y × σ)} {p : Prog Q₁ R₁ γ} {s : σ} :
    (p.via f).serve h s = p.serve (fun x s => (f x).serve h s) s := Proof.Text.serve_via ..

/-! ## The first problem -/
def pairValue (K : Party × Party → Key) : (c : PairCall) → c.Ans | (k, .inl x) => F.prf (K k) x | (k, .inr d) => F.approvalKey (K k) d
theorem pair_true (D : Prog PairCall PairCall.Ans Bool) : (pairPrf F true).chance (fun _ => D) =
    (avg (unif (Party × Party → Key)) fun K => fixed (pairValue F K) D true).toReal := by
  rw [pairPrf, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun K => congrArg (fun p : PMF Bool => p true) ?_)))
  induction D with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask c k ih => rcases c with ⟨_, _ | _⟩ <;> exact ih _
theorem le_pair (log : ∀ a g g', g.log = g'.log → win a g = win a g') (A : Adversary F Z α) :
    chance F Z win C A ≤ (pairPrf F true).chance fun _ => (toPairPrf F Z C win).run A () := by
  refine (chance_le_run F Z C win A).trans ?_
  rw [pair_true, toPairPrf, playing_run]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)) ((run_le_keys F Z C win log A).trans_eq ?_)
  simp only [Out.fixed_side, run_via, routed_via, Hop.via_map, via_call, Out.settle]
  rfl

/-! ## Between the two problems -/
/-- The keys of directions are the values of the first problem's random functions. -/
def toPairs : Direction ⊕ Oracle ⊕ PrfCall → PairCall ⊕ Oracle
  | .inl d => .inl ((d.lo, d.hi), .inr d) | .inr (.inl z) => .inr z | .inr (.inr c) => .inl (c.1, .inl c.2)
theorem pair_false (A : Adversary F Z α) : (pairPrf F false).chance (fun _ => (toPairPrf F Z C win).run A ()) =
    (approvalPrf F true).chance fun _ => (toApprovalPrf F Z C win).run A () := by
  have e := chance_routed (R := fun _ : Approval => Key) (fun _ : Direction => unif Key)
    (fun x => (F.approve · x) <$> call x.toDirection) ((toApprovalPrf F Z C win).run A ())
  simp only [map_twice] at e
  rw [approvalPrf, e, pairPrf, chance_routed, toPairPrf, toApprovalPrf, playing_run, playing_run, lazy_aside, lazy_aside,
    ← Moment.tables.1 _ _ _ (Two (fun _ => Key) (Two Oracle.Ans PrfCall.Ans)) (Two PairCall.Ans Oracle.Ans) _
      (laws PairCall.dist Oracle.dist) toPairs (fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id) _ ?_ ?_]
  · simp only [run_via, routed_via]; rfl
  · rintro (_ | _ | ⟨_, _⟩) (_ | _ | ⟨_, _⟩) h <;> simp_all [toPairs]
  · rintro (_ | _ | _) <;> exact PMF.map_id _

/-! ## After the second problem -/
/-- The points that the run reads once each gate value names its pair. -/
inductive Point
  | approval (x : Approval) | oracle (z : Graupel.Oracle) | mask (q : Mask) | gate (lo hi : Party) (view : Digest) (towards : Party)
  | pad (k : Party × Party) (i j : Party) (m : Masked) (x : Context) | coins (k : Party × Party) (i : Party) (s : Seed) (u : Use) (x : Context)
abbrev Point.Ans : Point → Type
  | approval _ | gate .. => Key | oracle z => z.Ans | mask _ => Opener | pad _ _ _ m _ => m.Pad | coins _ _ _ u _ => u.Coins
def Point.dist : (c : Point) → PMF c.Ans
  | approval _ | gate .. => unif Key | oracle z => z.dist | mask _ => unif Opener
  | pad _ i j m x => PrfInput.dist (.pad i j m x) | coins _ i s u x => PrfInput.dist (.coins i s u x)
def Point.ora : (z : Oracle) → Prog Point Point.Ans z.Ans | .inl z => call (oracle z) | .inr q => call (mask q)
def Point.hidden : (c : PrfCall) → Prog Point Point.Ans c.Ans
  | (k, .pad i j m x) => call (pad k i j m x) | (_, .gate lo hi v j') => call (gate lo hi v j') | (k, .coins i s u x) => call (coins k i s u x)
def Point.problem : Point → Approval ⊕ Oracle ⊕ PrfCall
  | approval x => .inl x | oracle z => .inr (.inl (.inl z)) | mask q => .inr (.inl (.inr q))
  | gate lo hi v j' => .inr (.inr ((lo, hi), .gate lo hi v j')) | pad k i j m x => .inr (.inr (k, .pad i j m x))
  | coins k i s u x => .inr (.inr (k, .coins i s u x))
def Point.cell : Point → Cells
  | approval x => .inr (.inl (.piece (.approval x))) | oracle z => .inl (.inl z) | mask q => .inr (.inl (.base q))
  | gate lo hi v j' => .inr (.inl (.piece (.gate lo hi v j'))) | pad k i j m x => .inl (.inr (k, .pad i j m x))
  | coins k i s u x => .inl (.inr (k, .coins i s u x))
def pointed (A : Adversary F Z α) : Prog Point Point.Ans Bool :=
  run F Z C win Point.ora (routed F C Point.ora Point.hidden fun x => call (Point.approval x)) A
theorem approval_false (A : Adversary F Z α) : (approvalPrf F false).chance (fun _ => (toApprovalPrf F Z C win).run A ()) =
    (lazy Point.dist (pointed F Z C win A) (fun _ => none) true).toReal := by
  rw [approvalPrf, chance_routed, toApprovalPrf, playing_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two (fun _ => Key) (Two Oracle.Ans PrfCall.Ans)) Point.dist _ Point.problem
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z C win A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z C win _ (fun p x h => ?_) A)
      (congrArg (run F Z C win · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _) <;> try rfl
    obtain ⟨rfl, rfl⟩ := h; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.problem]
  · intro c; cases c <;> exact PMF.map_id _
theorem pointed_tabled (aim : Aim F Z α) (A : Adversary F Z α) :
    (lazy Point.dist (pointed F Z C aim.goal A) (fun _ => none) true).toReal = (tabled F Z C aim false).chance A := by
  erw [tabled, gameOf, chance_on]
  rw [← Moment.tables.1 _ _ _ Point.Ans Cells.Ans Point.dist Cells.dist Point.cell
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z C aim.goal A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (b := run F Z C aim.goal oracles (answers F C false) A) ?_ ?_)
    · congr 1
      · funext z; cases z <;> rfl
      · funext p x
        unfold answers
        congr 1
        · funext z; cases z <;> rfl
        · funext c; rcases c with ⟨_, _ | _ | ⟨_, _, u, _⟩⟩ <;> first | rfl | (cases u <;> rfl)
    · simp only [run, Aim.goal, via_twice, via_call]; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.cell]
  · intro c; cases c <;> exact PMF.map_id _

theorem random_functions : Random := fun _ F Z C _ aim A => by
  have a := le_pair F Z C aim.goal (fun a g g' e => by simp only [Aim.goal, e]) A
  have b := pair_false F Z C aim.goal A
  have c := (approval_false F Z C aim.goal A).trans (pointed_tabled F Z C aim A)
  have d := le_abs_self ((pairPrf F true).chance (fun _ => (toPairPrf F Z C aim.goal).run A ()) -
    (pairPrf F false).chance fun _ => (toPairPrf F Z C aim.goal).run A ())
  have e := le_abs_self ((approvalPrf F true).chance (fun _ => (toApprovalPrf F Z C aim.goal).run A ()) -
    (approvalPrf F false).chance fun _ => (toApprovalPrf F Z C aim.goal).run A ())
  unfold advPrfs advantage
  linarith
end Graupel.Turns.Crew
