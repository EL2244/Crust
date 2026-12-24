import Graupel.Flat.Proof.Plan.Order
import Graupel.Flat.Proof.Plan.Smudge
import Graupel.Proof.UpMoreBase
import Graupel.Proof.UpTool
/-! # Flat Graupel: the rules on sums, at a fixed table of the oracles -/
noncomputable section
namespace Graupel.Flat.Sums
open Classical Finset Function Common
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure val_draw)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Yields forgesOf)
open Graupel.Proof.Up (val_yields)
open scoped ENNReal
variable {Q Y σ α δ X : Type} {R : Q → Type} (g : (z : Top) → z.Ans)

/-- Under the host H, each call of up gives the entry of the table g and keeps the state. -/
def Reads (H : (x : Q) → σ → PMF (R x × σ)) (up : (z : Top) → Prog Q R z.Ans) : Prop :=
  ∀ z s, lawWith H (up z) s = .pure (g z, s)
def matricesAt (τ : Name) (id c : Seed) (r : Report) (v' : Fin P4) : (Fin 4 → LockMatrix) × LastStream :=
  (fun j => g (.inner (.inr ⟨(τ, c), lockTag j.castSucc v'⟩)), g (.inner (.inl (.last id τ.2.position r))))
def blocksAt (x : Signer.Batch) (u : Digest) (b : Fin (x.extra + 1)) : Seed × Streams :=
  let id := g (.label (.blockId (g (.label (.coin x.tid x.commitments (x.pre ++ u :: x.post)))) (b.castLE x.extra.2)))
  (id, g (.label (.streams id)))
theorem pickAt_good {table : Table} {μ w o} (h : pickAt g table μ w = some o) : GoodChallenge o.2 := by
  have (c : Fin 16 → Challenge) (s : Fin 16 → Seed) (h : (firstGood c).map (fun j => (s j, c j)) = some o) : GoodChallenge o.2 := by
    obtain ⟨j, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact Proof.Sign.pick_ok e
  exact this _ _ h
section
variable {g} {ev : Prog Q R δ → X} {up : (z : Top) → Prog Q R z.Ans} (h : ∀ z, Yields ev (up z) (g z))
include h
theorem yields_shake (y) : Yields ev (up (.inner (.inl (.H y)))) (shakeAt g y) := h _
theorem yields_matrices (τ id c r v') : Yields ev (matrices (fun z => up (.inner z)) τ id c r v') (matricesAt g τ id c r v') :=
  (Yields.each (w := (matricesAt g τ id c r v').1) fun _ => h _).bind ((h _).bind (.pure _))
theorem yields_pick (table : Table) (μ w) :
    Yields ev (pick (fun y => up (.inner (.inl (.H y)))) table.A μ w) (pickAt g table μ w) :=
  (Yields.each (w := fun j => shakeAt g (rankedPoints table.A μ w j)) fun _ => h _).bind
    ((Yields.each fun _ => (yields_shake h _).map _).bind (.pure _))
theorem yields_forges (pk freed o) :
    Yields ev (Signer.forges pk (fun y => up (.inner (.inl (.H y)))) freed o) (forgesOf (shakeAt g) pk o freed) := by
  cases o
  exacts [.pure _, (Proof.Sign.yields_verify (yields_shake h) _ _ _).bind
    ((Proof.Sign.yields_digest (yields_shake h) _ _).bind (.pure _))]
end
variable {g} {H : (x : Q) → σ → PMF (R x × σ)} {up : (z : Top) → Prog Q R z.Ans}
theorem Reads.yields (h : Reads g H up) (fin : δ → σ → ℝ≥0∞) (s : σ) (z) : Yields (Hop.val H fin · s) (up z) (g z) := fun k => by
  show Hop.val _ _ _ _ = _; rw [val_bind, Hop.val, h, avg_pure]
theorem Reads.via {β : Type} (h : Reads g H up) (p : Prog Top Top.Ans β) (fin : β → σ → ℝ≥0∞) (s : σ) :
    Hop.val H fin (p.via up) s = avg (fixed g p) fun b => fin b s := by
  induction p with
  | ret a => exact (val_pure ..).trans (avg_pure a fun b => fin b s).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext ih)).trans (Proof.Hops.Tool.Hyb.avg_bind' ..).symm)
  | ask z k ih => exact (h.yields fin s z _).trans (ih _)
theorem dealing_via {E : Evaluator} (F : Primitives E) (T : ℕ) (up : (z : Top) → Prog Q R z.Ans) :
    dealing F T up = (dealing F T call).via up := by
  simp [dealing, keyGen, expand]
/-- The dealer's output does not depend on the host. -/
theorem Reads.dealing {E : Evaluator} (h : Reads g H up) (F : Primitives E) (T : ℕ) (fin s) :
    Hop.val H fin (dealing F T up) s = avg (fixed g (dealing F T call)) fun d => fin d s := by
  rw [dealing_via, h.via]

variable (E : Evaluator) (C : Caps) (T : ℕ) (bad : Finset Party) (table : Table)
/-- The first sum of an attempt is answered, on the block b. -/
def Ready (x : Fix) (t : Tries Y) (b : Seed × Streams) : Prop := t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧
  (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries ∧ T ≤ #x.signers ∧ E.passes (block E bad table x b.2)
variable (g) in
def Tries.grown (t : Tries Y) (x : Signer.Batch) (u : Digest) : Tries Y :=
  { t with blocks := t.blocks ++ List.ofFn (blocksAt g x u) }
def Tries.after (t : Tries Y) (x : Fix) (b : Seed × Streams) (y : Y) : Tries Y :=
  { t.put x.τ (.fixed ⟨x, b.1, b.2, y⟩) with used := (x.no, x.k) :: t.used }
def Tries.shut (t : Tries Y) (τ : Name) (m : Mark) (agreed : Prop) : Tries Y :=
  { t.put τ .over with closed := if agreed then m :: t.closed else t.closed }
variable (g) in
/-- The pick for the reply W and the report r. -/
abbrev steerAt (μ : Bytes) (W : Rounded) (r : Report) : Option Pick := pickAt g table μ (unmasked table.wMatrix W r.key)
/-- The mark that the rules fill in after the sum for v, and where that sum is left out. -/
def filled (τ : Name) (m : Mark) (α : Streams) (μ : Bytes) (r : Report) (o : Pick) : Mark :=
  { m with μ := μ, streams := α, pick := o, report := r, lock.attempt := τ.2 }
def skipped (m : Mark) (α : Streams) (μ : Bytes) (o : Pick) : Mark := { m with μ := μ, streams := α, pick := o }
variable {E C T bad table} {c : Code R Y} (rd : Reads g H c.up) {t : Tries Y} (s : σ) {τ : Name} {h : Kept Y} {μ : Bytes}
  {W : Rounded} {r : Report} {o : Pick} {m : Mark} {agreed : Prop}
theorem val_fix {x b} (a : Ready E C T bad table x t b) (fin) : Hop.val H fin (c.serve E C T bad table (.fix x) t) s =
    Hop.val H (fun y s => fin (some y.1, t.after x b y.2) s) (c.shown x b.2) s := by
  simp only [Code.serve, a.1, a.2.1, if_pos a.2.2]; exact val_map ..
theorem serve_unfixed {x} (a : ∀ b, ¬ Ready E C T bad table x t b) : c.serve E C T bad table (.fix x) t = pure (none, t) := by
  simp only [Code.serve]; split
  · next b e e' => exact if_neg fun u => a b ⟨e, e', u⟩
  · rfl
theorem serve_unopened {x msg} (e : ∀ h, t.stage τ ≠ .fixed h) :
    c.serve E C T bad table (.opens τ x msg W) t = pure (none, t) := by
  simp only [Code.serve]
theorem val_close (e : t.stage τ = .told h μ r o) (fin) : Hop.val H fin (c.serve E C T bad table (.close τ m agreed) t) s =
    Hop.val H (fun y s => fin (some y, t.shut τ (filled τ m h.α μ r o) agreed) s) (c.closed h (filled τ m h.α μ r o) agreed) s := by
  simp only [Code.serve, e]; exact val_map ..
include rd
theorem val_ora (z) (fin) : Hop.val H fin (c.serve E C T bad table (.ora z) t) s = fin (g z, t) s :=
  val_yields ((rd.yields _ _ z).map _)
theorem val_more (x) (fin) : Hop.val H fin (c.serve E C T bad table (.more x) t) s = if t.blocks.length + x.extra < C.blocks then
    Hop.val H (fun u s => fin (some u, t.grown g x u) s) (c.piece x) s else fin (none, t) s := by
  simp only [Code.serve]; split_ifs
  · rw [val_bind]; congr 1; funext u s
    exact val_yields ((rd.yields _ _ _).bind ((Yields.each (w := blocksAt g x u) fun _ =>
      (rd.yields _ _ _).bind ((rd.yields _ _ _).map _)).map _))
  · exact val_pure ..
theorem val_opens {x msg} (e : t.stage τ = .fixed h) (fin) : Hop.val H fin (c.serve E C T bad table (.opens τ x msg W) t) s =
    Hop.val H (fun y s => fin (some y, t.put τ (.opened h (muOf (shakeAt g) table.pk msg) W)) s) (c.keyed h x msg W) s := by
  simp only [Code.serve, e]
  exact (Proof.Sign.yields_digest (yields_shake (rd.yields _ _)) _ _ _).trans (val_map ..)
theorem val_tell {x} (e : t.stage τ = .opened h μ W) (f : r.Formed) (p : steerAt g table μ W r = some o) (fin) :
    Hop.val H fin (c.serve E C T bad table (.tell τ x r) t) s =
      Hop.val H (fun y s => fin (some y, t.put τ (.told h μ r o)) s) (c.told h x r o) s := by
  simp only [Code.serve, e, if_pos f]
  refine (yields_pick (rd.yields _ _) _ _ _ _).trans ?_
  rw [show pickAt g table μ _ = some o from p]; exact val_map ..
theorem val_untold {x} (e : ∀ h μ W o, t.stage τ = .opened h μ W → r.Formed → steerAt g table μ W r ≠ some o) (fin) :
    Hop.val H fin (c.serve E C T bad table (.tell τ x r) t) s = fin (none, t) s := by
  simp only [Code.serve]; split
  · next h μ W e' =>
    split_ifs with f
    · refine (yields_pick (rd.yields _ _) _ _ _ _).trans ?_
      rw [show pickAt g table μ _ = none from Option.eq_none_iff_forall_ne_some.2 fun o => e h μ W o e' f]; exact val_pure ..
    · exact val_pure ..
  · exact val_pure ..
theorem val_skip (e : t.stage τ = .opened h μ W) (f : m.report.Formed) (n : ¬ agreed) (p : steerAt g table μ W m.report = some o)
    (fin) : Hop.val H fin (c.serve E C T bad table (.close τ m agreed) t) s = Hop.val H (fun _ s => Hop.val H
      (fun y s => fin (some y, t.shut τ (skipped m h.α μ o) agreed) s) (c.closed h (skipped m h.α μ o) agreed) s)
      (c.skip h m.report) s := by
  simp only [Code.serve, e, if_pos (And.intro f n)]
  refine (yields_pick (rd.yields _ _) _ _ _ _).trans ?_
  rw [show pickAt g table μ _ = some o from p]
  exact (val_bind ..).trans (congrArg (Hop.val H · _ s) (funext₂ fun _ _ => val_map ..))
theorem val_unclosed (e : ∀ h μ r o, t.stage τ ≠ .told h μ r o) (e' : ∀ h μ W o, t.stage τ = .opened h μ W → m.report.Formed →
    ¬ agreed → steerAt g table μ W m.report ≠ some o) (fin) :
    Hop.val H fin (c.serve E C T bad table (.close τ m agreed) t) s = fin (none, t) s := by
  simp only [Code.serve]; split
  · next h μ r o u => exact (e h μ r o u).elim
  · next h μ W u =>
    by_cases f : m.report.Formed ∧ ¬ agreed
    · rw [if_pos f]
      refine (yields_pick (rd.yields _ _) _ _ _ _).trans ?_
      rw [show pickAt g table μ _ = none from Option.eq_none_iff_forall_ne_some.2 fun o => e' h μ W o u f.1 f.2]
      exact val_pure ..
    · rw [if_neg f]; exact val_pure ..
  · exact val_pure ..
end Graupel.Flat.Sums
