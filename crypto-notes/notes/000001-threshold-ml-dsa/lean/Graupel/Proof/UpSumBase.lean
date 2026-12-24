import Graupel.Proof.Layer.Prim.Law
import Graupel.Proof.SignBase
import Graupel.Statement.Reductions.Sums
open Common.Hop Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Engine Top Caps Batch Name Fine Yields Output ballsOf forgesOf)
open Graupel (Streams)
open scoped ENNReal
variable {Q Y σ α δ X : Type} {R : Q → Type} {E : Engine} (g : (z : Sign.Top) → z.Ans E)

def hashOf (y : Bytes) : Out := g (.inl (.inl (.inl (.h y))))
def maskOf (τ : Name) (j : Party) (sd : Key) : Fine := g (.inl (.inl (.inl (.hide τ j sd))))
def multOf (τ : Name) (c : Seed) (l' : Fin P4) (k : Fin 5) : LockMatrix := g (.inl (.inl (.inr ⟨(τ, c), lockTag k l'⟩)))
def tauOf (y : Bytes) : Dig := g (.inl (.inr (.tau y)))
def streamsOf (tau : Dig) (nb : Fin 8) (b : Fin (nb + 1)) : Streams :=
  g (.inl (.inr (.gen (g (.inl (.inr (.name tau (b.castLE nb.2))))))))
def cellsOf (A : Mat) (mu : Bytes) (wt : Rounded) (j : Fin 16) : Out := hashOf g (Signer.points Sign.row A mu wt j)
def steerOf (A : Mat) (mu : Bytes) (wt : Rounded) : Option (Seed × Challenge) :=
  let o := cellsOf g A mu wt; (firstGood (ballsOf (hashOf g) o)).map fun j => (Sign.short (o j), ballsOf (hashOf g) o j)
theorem steer_ok {A mu wt o} (h : steerOf g A mu wt = some o) : GoodChallenge o.2 := by
  have (c : Fin 16 → Challenge) (s : Fin 16 → Seed) (h : (firstGood c).map (fun j => (s j, c j)) = some o) : GoodChallenge o.2 := by
    obtain ⟨j, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact Sign.pick_ok e
  exact this _ _ h
section
variable {g} {ev : Prog Q R δ → X} {up : (z : Sign.Top) → Prog Q R (z.Ans E)} (h : ∀ z, Yields ev (up z) (g z))
include h
theorem yields_hash (y) : Yields ev (hashing up y) (hashOf g y) := h _
theorem yields_mask (τ j sd) : Yields ev (masking up τ j sd) (maskOf g τ j sd) := h _
theorem yields_mult (τ c l') : Yields ev (multipliers up τ c l') (multOf g τ c l') := .each fun _ => h _
theorem yields_streams (tau nb) : Yields ev (streams up tau nb) (streamsOf g tau nb) := .each fun _ => (h _).bind (h _)
theorem yields_steer (A mu wt) : Yields ev (steer up A mu wt) (steerOf g A mu wt) :=
  (Yields.each (w := cellsOf g A mu wt) fun _ => yields_hash h _).bind ((Sign.yields_balls (yields_hash h) _).map _)
theorem yields_forges (T : Table E) (o mus) : Yields ev (forges T up o mus) (forgesOf (hashOf g) T.pk o mus) := by
  cases o
  exacts [.pure _, (Sign.yields_verify (yields_hash h) _ _ _).bind ((Sign.yields_digest (yields_hash h) _ _).bind (.pure _))]
end
def Reads (H : (x : Q) → σ → PMF (R x × σ)) (up : (z : Sign.Top) → Prog Q R (z.Ans E)) : Prop :=
  ∀ z s, lawWith H (up z) s = .pure (g z, s)
variable {g} {H : (x : Q) → σ → PMF (R x × σ)} {up : (z : Sign.Top) → Prog Q R (z.Ans E)}
theorem Reads.yields (h : Reads g H up) (fin : δ → σ → ℝ≥0∞) (s : σ) (z) : Yields (Hop.val H fin · s) (up z) (g z) := fun k => by
  show Hop.val _ _ _ _ = _; rw [val_bind, Hop.val, h, avg_pure]
theorem val_yields {p : Prog Q R α} {a : α} {fin : α → σ → ℝ≥0∞} {s : σ} (h : Yields (Hop.val H fin · s) p a) :
    Hop.val H fin p s = fin a s := (congrArg (Hop.val H fin · s) (bind_pure p).symm).trans ((h pure).trans (val_pure ..))
def still {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) (u : Unit) : PMF (V z × Unit) := .pure (g z, u)
theorem fixed_still {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (F : α → ℝ≥0∞) :
    avg (fixed g p) F = Hop.val (still g) (fun a _ => F a) p () := by
  induction p with
  | ret a => exact (avg_pure ..).trans (val_pure _ (fun a _ => F a) ..).symm
  | draw q k ih => rw [val_draw]; exact (Hyb.avg_bind' ..).trans (congrArg _ (funext ih))
  | ask z k ih => rw [val_ask, still, avg_pure]; exact ih _
theorem reads_still : Reads g (still g) call := fun _ _ => PMF.pure_bind ..
theorem val_via {β : Type} (h : Reads g H up) (p : Prog Sign.Top (Top.Ans E) β) (fin : β → σ → ℝ≥0∞) (s : σ) :
    Hop.val H fin (p.via up) s = avg (fixed g p) fun b => fin b s := by
  induction p with
  | ret a => exact (val_pure ..).trans (avg_pure a fun b => fin b s).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext ih)).trans (Hyb.avg_bind' ..).symm)
  | ask z k ih => exact (h.yields fin s z _).trans (ih _)

variable (C : Caps) (S : Setup E) (T : Table E)
def Ready (x : Moment) (t : Tries Y) (b : Streams) : Prop := t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧
  (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries ∧ S.Takes x.set ∧ S.passes (S.eval T b)
def Tries.set (t : Tries Y) (τ : Name) (v : Stage Y) : Tries Y := { t with stage := update t.stage τ v }
variable (g) in
def Tries.grown (t : Tries Y) (x : Batch) (u : Dig) : Tries Y :=
  { t with blocks := t.blocks ++ List.ofFn (streamsOf g (tauOf g (x.pre ++ List.ofFn u ++ x.post)) x.nb) }
variable (g) in
def Moment.pick (x : Moment) (w : Vec 6 Fq) : Option (Seed × Challenge) :=
  x.m.bind fun m => steerOf g T.A (muOf (hashOf g) T.pk m) (roundTo 14 (w + x.uo) + x.sh)
variable (g) in
def Tries.after (t : Tries Y) (x : Moment) (b : Streams) (r : Vec 6 Fq × Y) : Tries Y :=
  { t with used := (x.no, x.k) :: t.used, mus := x.m.elim t.mus fun m => muOf (hashOf g) T.pk m :: t.mus
           stage := update t.stage x.τ ((x.pick g T r.1).elim .over fun o => .picked ⟨x, b, o.1, o.2, r.2⟩) }
variable {C S T} {c : Code R E Y} (h : Reads g H c.up) {t : Tries Y} (s : σ)
include h
theorem val_ora (z) (fin) : Hop.val H fin (c.serve C S T (.ora z) t) s = fin (g z, t) s := val_yields ((h.yields _ _ z).map _)
theorem val_more (x) (fin) : Hop.val H fin (c.serve C S T (.more x) t) s = if t.blocks.length + x.nb < C.blocks then
    Hop.val H (fun u s => fin (some u, t.grown g x u) s) (c.piece x) s else fin (none, t) s := by
  rw [Code.serve]; split_ifs
  · rw [val_bind]; congr 1; funext u s
    exact val_yields ((h.yields _ _ _).bind ((yields_streams (h.yields _ _) _ _).map _))
  · exact val_pure ..
theorem val_moment {x b} (r : Ready C S T x t b) (fin) : Hop.val H fin (c.serve C S T (.moment x) t) s =
    Hop.val H (fun r s => fin (some r.1, t.after g T x b r) s) (c.shown x b) s := by
  rw [Code.serve, r.1, r.2.1]; simp only [if_pos r.2.2]
  rw [val_bind]; congr 1; funext y s
  unfold Tries.after Moment.pick
  cases x.m
  · exact val_pure ..
  · exact val_yields ((Sign.yields_digest (yields_hash (h.yields _ _)) _ _).bind ((yields_steer (h.yields _ _) _ _ _).bind (.pure _)))
omit h
theorem serve_refused {x} (r : ∀ b, ¬ Ready C S T x t b) : c.serve C S T (.moment x) t = pure (none, t) := by
  rw [Code.serve]; split
  · next b e e' => exact if_neg fun u => r b ⟨e, e', u⟩
  · rfl
theorem val_tell {τ k} (e : t.stage τ = .picked k) (fin) : Hop.val H fin (c.serve C S T (.tell τ) t) s =
    Hop.val H (fun v s => fin (some v, t.set τ (.told k)) s) (c.told k) s := by rw [Code.serve, e]; exact val_map ..
theorem serve_untold {τ} (e : ∀ k, t.stage τ ≠ .picked k) : c.serve C S T (.tell τ) t = pure (none, t) := by
  rw [Code.serve]; split
  · next k e' => exact (e k e').elim
  · rfl
theorem Stage.live_iff {a : Stage Y} {k} : a.live = some k ↔ a = .picked k ∨ a = .told k := by cases a <;> simp [Stage.live]
theorem val_close {τ k} (l') (e : t.stage τ = .picked k ∨ t.stage τ = .told k) (fin) :
    Hop.val H fin (c.serve C S T (.close τ l') t) s = Hop.val H (fun v s => fin (some v, t.set τ .over) s) (c.closed k l') s := by
  rw [Code.serve, Stage.live_iff.2 e]; exact val_map ..
theorem serve_unclosed {τ l'} (e : ∀ k, ¬ (t.stage τ = .picked k ∨ t.stage τ = .told k)) :
    c.serve C S T (.close τ l') t = pure (none, t) := by
  rw [Code.serve]; split
  · next k e' => exact (e k (Stage.live_iff.1 e')).elim
  · rfl
end Graupel.Proof.Up
