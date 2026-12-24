import Graupel.Proof.UpSumBase
import Graupel.Turns.Whole.Statement.Layers.Sums
/-! The rules for sums with tokens, read step by step under fixed oracles. -/
open Common.Hop Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Up.Tokens
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Engine Top Caps Batch Name Yields)
open Graupel.Turns (Token Accepted)
open scoped ENNReal
variable {Q Y σ : Type} {R : Q → Type} {E : Engine} (g : (z : Sign.Top) → z.Ans E)
variable {H : (x : Q) → σ → PMF (R x × σ)} (C : Caps) (S : Setup E) (T : Table E)
def Ready (x : Moment) (t : Tries Y) (b : Streams) : Prop := t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧
  (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries ∧ S.Takes x.set ∧ S.passes (S.eval T b)
def Tries.set (t : Tries Y) (τ : Name) (v : Stage Y) : Tries Y := { t with stage := update t.stage τ v }
def Tries.grown (t : Tries Y) (x : Batch) (u : Dig) : Tries Y :=
  { t with blocks := t.blocks ++ List.ofFn (streamsOf g (tauOf g (x.pre ++ List.ofFn u ++ x.post)) x.nb) }
def Moment.pick (x : Moment) (w : Vec 6 Fq) : Option (Seed × Challenge) :=
  x.m.bind fun m => steerOf g T.A (muOf (hashOf g) T.pk m) (x.rounded w)
def Tries.after (t : Tries Y) (x : Moment) (b : Streams) (r : Vec 6 Fq × Y) (tk : Party → Token #x.set) : Tries Y :=
  { t with used := (x.no, x.k) :: t.used, mus := x.m.elim t.mus fun m => muOf (hashOf g) T.pk m :: t.mus
           stage := update t.stage x.τ ((x.pick g T r.1).elim .over fun o => .picked ⟨x, b, o.1, o.2, tk, r.2⟩)
           crew := update t.crew x.τ (some ⟨x.set, x.set \ S.bad, tk⟩) }
/-- Member j has tested a reply. -/
def Tries.mark (t : Tries Y) (τ : Name) (j : Party) : Tries Y := { t with tested := (τ, j) :: t.tested }
/-- The least honest member j has tested a reply, with the value z. -/
def Tries.clear (t : Tries Y) (τ : Name) (j : Party) (z : Option (Vec 5 Fq)) : Tries Y :=
  { t with tested := (τ, j) :: t.tested, cleared := update t.cleared τ z }
/-- Member j of the crew e may test a reply. -/
def Tries.Tests (t : Tries Y) (τ : Name) (j : Party) (e : Crew) : Prop := t.crew τ = some e ∧ j ∈ e.hon ∧ (τ, j) ∉ t.tested
/-- The sum for z may be given. -/
def Tries.Responds (t : Tries Y) (τ : Name) (k : Kept Y) (z : Vec 5 Fq) : Prop :=
  (t.stage τ = .picked k ∨ t.stage τ = .told k ∨ t.stage τ = .locked k) ∧ t.cleared τ = some z
variable {g C S T} {c : Code R E Y} (h : Reads g H c.up) {t : Tries Y} (s : σ)
include h
theorem val_ora (z) (fin) : Hop.val H fin (c.serve C S T (.ora z) t) s = fin (g z, t) s := val_yields ((h.yields _ _ z).map _)
theorem val_more (x) (fin) : Hop.val H fin (c.serve C S T (.more x) t) s = if t.blocks.length + x.nb < C.blocks then
    Hop.val H (fun u s => fin (some u, t.grown g x u) s) (c.piece x) s else fin (none, t) s := by
  rw [Code.serve]; split_ifs
  · rw [val_bind]; congr 1; funext u s
    exact val_yields ((h.yields _ _ _).bind ((yields_streams (h.yields _ _) _ _).map _))
  · exact val_pure ..
theorem val_moment {x b} (r : Ready C S T x t b) (fin) : Hop.val H fin (c.serve C S T (.moment x) t) s =
    Hop.val H (fun r s => Hop.val H (fun tk s => fin (some r.1, t.after g S T x b r tk) s) (c.drawn x) s) (c.shown x b) s := by
  rw [Code.serve, r.1, r.2.1]; simp only [if_pos r.2.2]
  rw [val_bind]; congr 1; funext y s
  rw [val_bind]; congr 1; funext tk s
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
theorem val_close {τ k} (l') (e : t.stage τ = .told k) (fin) : Hop.val H fin (c.serve C S T (.close τ l') t) s =
    Hop.val H (fun v s => fin (some v, t.set τ (.locked k)) s) (c.closed k l') s := by rw [Code.serve, e]; exact val_map ..
theorem serve_unclosed {τ l'} (e : ∀ k, t.stage τ ≠ .told k) : c.serve C S T (.close τ l') t = pure (none, t) := by
  rw [Code.serve]; split
  · next k e' => exact (e k e').elim
  · rfl
theorem serve_least {τ j e} (x) (r : t.Tests τ j e) (l : IsLeast (e.hon : Set Party) j) : c.serve C S T (.verdict τ j x) t =
    (fun z => (some z.isSome, t.clear τ j z)) <$> c.tests τ e x := by
  rw [Code.serve, r.1]; simp only [if_pos r.2, if_pos l]; rfl
theorem val_verdict {τ j e} (x) (r : t.Tests τ j e) (l : IsLeast (e.hon : Set Party) j) (fin) :
    Hop.val H fin (c.serve C S T (.verdict τ j x) t) s =
      Hop.val H (fun z s => fin (some z.isSome, t.clear τ j z) s) (c.tests τ e x) s := by
  rw [serve_least x r l]; exact val_map ..
theorem serve_other {τ j e} (x) (r : t.Tests τ j e) (l : ¬ IsLeast (e.hon : Set Party) j) : c.serve C S T (.verdict τ j x) t =
    pure (some (decide (Accepted #e.set (fun i => x i) (e.tk j))), t.mark τ j) := by
  rw [Code.serve, r.1]; simp only [if_pos r.2, if_neg l]; rfl
theorem serve_untested {τ j x} (r : ∀ e, ¬ t.Tests τ j e) : c.serve C S T (.verdict τ j x) t = pure (none, t) := by
  rw [Code.serve]; split
  · next e e' => exact if_neg fun u => r e ⟨e', u⟩
  · rfl
theorem serve_respond {τ k z} (r : t.Responds τ k z) : c.serve C S T (.respond τ) t =
    (fun v => (some v, t.set τ .over)) <$> c.responds k z := by
  rw [Code.serve, r.2]; rcases r.1 with e | e | e <;> rw [e] <;> rfl
theorem val_respond {τ k z} (r : t.Responds τ k z) (fin) : Hop.val H fin (c.serve C S T (.respond τ) t) s =
    Hop.val H (fun v s => fin (some v, t.set τ .over) s) (c.responds k z) s := by rw [serve_respond r]; exact val_map ..
theorem serve_silent {τ} (r : ∀ k z, ¬ t.Responds τ k z) : c.serve C S T (.respond τ) t = pure (none, t) := by
  rw [Code.serve]; split
  · next k z e e' => exact (r k z ⟨.inl e, e'⟩).elim
  · next k z e e' => exact (r k z ⟨.inr (.inl e), e'⟩).elim
  · next k z e e' => exact (r k z ⟨.inr (.inr e), e'⟩).elim
  · rfl
end Graupel.Proof.Up.Tokens
