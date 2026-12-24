import Refine.Nunatak.Statement.KeygenGame
import Common.Tools.Prog
import Common.Tools.Law
import Common.Threshold.Proof.Fixed
/-! # Two runs with the same draws -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Function
open Wire (world)

section Twin
variable {Q : Type} {S : Q → Type} {α β α' β' : Type}
/-- The two programs make the same draws, the second perhaps more, and end related. -/
inductive Twin (R : α → β → Prop) : Prog Q S α → Prog Q S β → Prop
  | ret {a b} : R a b → Twin R (.ret a) (.ret b)
  | draw {γ : Type} (l : PMF γ) {k k'} : (∀ x, Twin R (k x) (k' x)) → Twin R (.draw l k) (.draw l k')
  | right {γ : Type} (l : PMF γ) {p k'} : (∀ x, Twin R p (k' x)) → Twin R p (.draw l k')
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q S α} {f : α → Prog Q S β}
    (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q S α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  simpa using leaves_bind (f := pure) h i
/-- An invariant of the host holds at the end of a run. -/
theorem leaves_serve {Q' σ : Type} {S' : Q' → Type} {I : σ → Prop} {g : (x : Q) → σ → Prog Q' S' (S x × σ)}
    (hg : ∀ x s, I s → Leaves (fun r => I r.2) (g x s)) (p : Prog Q S α) {s : σ} (h : I s) :
    Leaves (fun r => I r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b h
  | ask x k ih => exact leaves_bind (hg x s h) fun r hr => ih r.1 hr
theorem Twin.pure {R : α → β → Prop} {a b} (h : R a b) : Twin (Q := Q) (S := S) R (pure a) (pure b) := .ret h
theorem Twin.bind {R : α → β → Prop} {R' : α' → β' → Prop} {p : Prog Q S α} {q} (h : Twin R p q)
    {f : α → Prog Q S α'} {g : β → Prog Q S β'} (ok : ∀ a b, R a b → Twin R' (f a) (g b)) :
    Twin R' (p >>= f) (q >>= g) := by
  induction h with
  | ret r => exact ok _ _ r
  | draw l _ ih => exact .draw l ih
  | right l _ ih => exact .right l ih
variable (g : (x : Q) → S x)
theorem fixed_leaves {p : Prog Q S α} {E : α → Prop} (h : Leaves E p) : fixed g (E <$> p) True = 1 := by
  induction p with
  | ret a => show PMF.pure (E a) True = 1; rw [eq_true (show E a from h)]; simp
  | draw l k ih =>
    show (l.bind fun b => fixed g (E <$> k b)) True = 1
    simp only [PMF.bind_apply, fun b => ih b (h b), mul_one, PMF.tsum_coe]
  | ask x k ih => exact ih _ (h _)
theorem fixed_never {p : Prog Q S α} {E : α → Prop} (h : Leaves (¬ E ·) p) : fixed g (E <$> p) True = 0 := by
  induction p with
  | ret a => show PMF.pure (E a) True = 0; rw [eq_false (show ¬ E a from h)]; simp
  | draw l k ih =>
    show (l.bind fun b => fixed g (E <$> k b)) True = 0
    simp only [PMF.bind_apply, fun b => ih b (h b), mul_zero, tsum_zero]
  | ask x k ih => exact ih _ (h _)
theorem Twin.eq {R : α → β → Prop} {p : Prog Q S α} {q} (h : Twin R p q) {E : α → Prop} {E' : β → Prop}
    (i : ∀ a b, R a b → E a = E' b) : fixed g (E <$> p) = fixed g (E' <$> q) := by
  induction h with
  | @ret a b r => exact congrArg PMF.pure (i a b r)
  | draw l _ ih => exact congrArg l.bind (funext ih)
  | @right γ l p k' _ ih =>
    exact (PMF.bind_const l _).symm.trans (congrArg l.bind (funext ih))
theorem fixed_via {Q' : Type} {S' : Q' → Type} (T : (x : Q') → S' x) (p : Prog Q' S' α) :
    fixed g (p.via fun x => (pure (T x) : Prog Q S _)) = fixed T p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
end Twin

abbrev Rec (Yb : Type) := Yb × Engine.Keygen.Wire.Link padLength
abbrev Runs (B : Hashes) (Yb : Type) := List (Run field (kem B) (Rec Yb))
variable {B : Hashes} {Yb : Type} [Fintype Yb] [Nonempty Yb] (h : Coded) (C : Outside B) (T : Tables B)
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party)
/-- The oracles answered by the table. -/
def tabled : (x : Call field (kem B) ⊕ Empty) → world.Prog (Two Call.Reply (fun e : Empty => e.elim) x)
  | .inl z => pure (T z)
  | .inr e => e.elim
/-- The host of the model's byte game, with its oracles answered by the table. -/
def modelHost (x : Call field (kem B) ⊕ Engine.Keygen.Wire.Ask field (kem B) Yb) (rs : Runs B Yb) :
    world.Prog (Two Call.Reply Engine.Keygen.Wire.Ask.Reply x × Runs B Yb) :=
  (Engine.Keygen.Wire.host (X := Empty) (RX := fun e => e.elim) (code h) (padName B) (linkMac B) F c expandA (fun _ => .real)
    (fun _ => .byRecord) x rs).via (tabled T)
/-- A move through the relay, against the model's byte game. -/
def below (m : Move B Yb) (N : List Note) (rs : Runs B Yb) : world.Prog ((m.Reply × List Note) × Runs B Yb) :=
  (relay c m N).serve (modelHost h T F c) rs
/-- The move gives one reply on both sides and keeps Inv. -/
def Matched (Inv : World B → List Note → Runs B Yb → Prop) (m : Move B Yb) : Prop := ∀ w N rs, Inv w N rs →
  Twin (fun a b => a.1 = b.1.1 ∧ Inv a.2 b.1.2 b.2) (host C T F c m w) (below h T F c m N rs)

theorem twin_run {Inv} (step : ∀ m, Matched h C T F c Inv m) {α : Type} (A : Prog (Move B Yb) Move.Reply α) {w N rs}
    (i : Inv w N rs) : Twin (fun a b => a.1 = b.1.1) (A.serve (host C T F c) w)
      ((A.serve (relay c) N).serve (modelHost h T F c) rs) := by
  induction A generalizing w N rs with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw l fun x => ih x i
  | ask m k ih =>
    show Twin _ (host C T F c m w >>= _) ((relay c m N >>= _).serve _ _)
    rw [Common.serve_seq]
    refine (step m w N rs i).bind fun a b r => ?_
    obtain ⟨⟨r₁, N'⟩, rs'⟩ := b
    obtain ⟨e, i⟩ := r
    dsimp only at e i ⊢
    rw [e]; exact ih r₁ i
theorem world_pr {α : Type} (p : world.Prog α) (E : α → Prop) :
    world.Pr (E <$> p) = (fixed (fun _ => ()) (E <$> p) True).toReal := Threshold.Witness.Env.Pr_fixed _ _
/-- The byte game of the model, with its oracles as calls. -/
def wireGame (A : Engine.Keygen.Wire.Adversary field (kem B) Yb) : Prog (Call field (kem B)) Call.Reply Prop :=
  (Engine.Keygen.Wire.play (X := Empty) (RX := fun e => e.elim) (code h) (padName B) (linkMac B) F c expandA (fun _ => .real)
    (fun _ => .byRecord) A).via fun
    | .inl x => call x
    | .inr e => e.elim
theorem fixed_real (A : Adversary B Yb) : fixed T (wireGame h F c (toWire c A)) =
    fixed (fun _ => ()) ((·.1.1) <$> (A.serve (relay c) []).serve (modelHost h T F c) []) := by
  rw [← fixed_via (Q := world.Q) (S := world.R) (fun _ => ())]
  congr 1
  unfold wireGame Engine.Keygen.Wire.play toWire
  rw [Common.via_via, Common.via_map, Common.via_serve, Common.serve_map, Functor.map_map]
  congr 2
  funext x s
  unfold modelHost
  congr 1
  funext y
  rcases y with z | e
  exacts [Common.via_call _ _, e.elim]
/-- For a fixed table, the guess on the code has its law in the model's byte game. -/
theorem perTable {Inv} (start : Inv ⟨[], false⟩ [] []) (step : ∀ m, Matched h C T F c Inv m) (A : Adversary B Yb) :
    fixed (fun _ => ()) ((·.1) <$> play C T F c A) = fixed T (wireGame h F c (toWire c A)) := by
  rw [fixed_real]
  exact (twin_run h C T F c step A start).eq _ fun _ _ r => r

end Refine.Nunatak.Keygen.Game
