import Graupel.Proof.TwoUpFresh
import Graupel.Proof.TwoUpHeldPlan
import Graupel.Proof.TwoUpMoreClose
import Graupel.Proof.UpHeldRelay
import Graupel.Proof.UpSumBase
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Code Ready Stage Table fixed_still reads_still serve_refused serve_unclosed serve_untold val_close val_moment val_more val_ora val_tell via_code)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (total_congr)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open scoped ENNReal
variable {I I' Q Q' Z Z' α α' Y : Type} {V : Q → Type}

namespace Held
variable {E : Sign.Engine} {S : Setup E} {R : Rosters S} {C : Caps} {T : Table E}
abbrev direct (R : Rosters S) (T : Table E) (r : ℕ) (f : Party → S.Share) : Code (Top.Ans E) E (Vec 5 Fq) :=
  real (R.at r) T f call fun c => sample c.dist
theorem sum_via (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (s : State S (Vec 5 Fq)) (x r f) :
    s.sum R C T (fun r f => real (R.at r) T f up fun c => sample c.dist) x r f = (s.sum R C T (direct R T) x r f).via up := by
  have e (r f) : (direct R T r f).via up = real (R.at r) T f up fun c => sample c.dist := by
    rw [via_real]; simp only [Sign.Table.via_call, Sign.Table.via_sample]
  rw [State.sum, State.sum, Hop.via_map, via_code]
  simp only [← e, keeping, Up.Code.via, Hop.via_map]
theorem closed_congr {up draw} {h : Kept (Vec 5 Fq)} {f f' : Party → S.Share} (a : ∀ j ∈ h.x.set \ S.bad, f j = f' j) (l') :
    (real (R := V) S T f up draw).closed h l' = (real S T f' up draw).closed h l' := by
  refine bind_congr fun m => bind_congr fun sd => ?_
  rw [total_congr (k := .response) fun j u => Sums.ofZ_congr (a j u) _]
  exact congrArg (· >>= _) (total_congr fun j u => Sums.ofLock_congr (a j u) ..)
def Agree (R : Rosters S) (X : S.Share) (P : Finset Party) (y y' : With S (Vec 5 Fq)) : Prop :=
  y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ ∀ j ∈ P \ R.bad y.2.1, y.2.2 j = R.share X y.2.1 y'.2.2 j
def Staged (R : Rosters S) (X : S.Share) : Stage (With S (Vec 5 Fq)) → Stage (With S (Vec 5 Fq)) → Prop
  | .new, .new | .over, .over => True
  | .picked h, .picked h' | .told h, .told h' => h.x = h'.x ∧ h.α = h'.α ∧ h.name = h'.name ∧ h.c = h'.c ∧ Agree R X h.x.set h.y h'.y
  | _, _ => False
theorem Staged.new {X : S.Share} {a b} (h : Staged R X a b) : a = .new ↔ b = .new := by
  cases a <;> cases b <;> first | exact h.elim | exact iff_of_true rfl rfl | exact iff_of_false nofun nofun
theorem Staged.picked {X : S.Share} {a b} (h : Staged R X a b) : ((∀ k, a ≠ .picked k) ∧ ∀ k, b ≠ .picked k) ∨
    ∃ k k', a = .picked k ∧ b = .picked k' := by
  cases a <;> cases b <;> first | exact h.elim | exact .inr ⟨_, _, rfl, rfl⟩ | exact .inl ⟨nofun, nofun⟩
theorem Staged.live {X : S.Share} {a b} (h : Staged R X a b) :
    ((∀ k, ¬ (a = .picked k ∨ a = .told k)) ∧ ∀ k, ¬ (b = .picked k ∨ b = .told k)) ∨ ∃ k k', (a = .picked k ∨ a = .told k) ∧
      (b = .picked k' ∨ b = .told k') ∧ Staged R X (.told k) (.told k') := by
  cases a <;> cases b <;> first | exact h.elim | exact .inr ⟨_, _, .inl rfl, .inl rfl, h⟩ | exact .inr ⟨_, _, .inr rfl, .inr rfl, h⟩ |
    exact .inl ⟨nofun, nofun⟩
structure Like (R : Rosters S) (X : S.Share) (s s' : State S (Vec 5 Fq)) : Prop where
  (e : s.e = s'.e) (fixed : s.fixed = s'.fixed) (lists : s.lists = s'.lists) (blocks : s.t.blocks = s'.t.blocks)
  (used : s.t.used = s'.t.used) (mus : s.t.mus = s'.t.mus) (stage : ∀ τ, Staged R X (s.t.stage τ) (s'.t.stage τ))
theorem sum_le (g : (z : Sign.Top) → z.Ans E) {X : S.Share} {s s' : State S (Vec 5 Fq)} (l : Like R X s s') (x : Up.Sums.Call) (r f off)
    (m : ∀ y, x = .moment y → ∀ j ∈ y.set \ R.bad r, f j = R.share X r off j) (F F' : _ → ℝ≥0∞)
    (le : ∀ y u u', Like R X u u' → u.e = s.e → u.lists = s.lists → u.fixed = (s.fixed || !x.isOra) → F (y, u) ≤ F' (y, u')) :
    avg (fixed g (s.sum R C T (direct R T) x r f)) F ≤
      avg (fixed g (s'.sum R C T (holding R X call (fun c => sample c.dist) T) x r off)) F' := by
  rw [fixed_still, fixed_still, State.sum, State.sum, val_map, val_map]
  have put {τ y y'} (h : Staged R X y y') (τ') : Staged R X (update s.t.stage τ y τ') (update s'.t.stage τ y' τ') := by
    by_cases e : τ' = τ <;> simp [e, h, l.stage]
  have go (y) {t t'} (b : t.blocks = t'.blocks) (u : t.used = t'.used) (m : t.mus = t'.mus) (st : ∀ τ, Staged R X (t.stage τ) (t'.stage τ)) :=
    le y { s with t := t, fixed := s.fixed || !x.isOra } { s' with t := t', fixed := s'.fixed || !x.isOra }
      ⟨l.e, by rw [l.fixed], l.lists, b, u, m, st⟩ rfl rfl rfl
  have same (y) := go y l.blocks l.used l.mus l.stage
  rcases x with z | x | x | τ | ⟨τ, l'⟩
  · rw [val_ora reads_still, val_ora reads_still]; exact same _
  · rw [val_more reads_still, val_more reads_still, l.blocks]
    split_ifs
    · refine ((val_sample ..).trans_le (avg_le_avg fun u _ => ?_)).trans_eq (val_sample ..).symm
      exact go (some u) (t := s.t.grown g x u) (t' := s'.t.grown g x u) (by simp only [Up.Tries.grown, l.blocks]) l.used l.mus l.stage
    · exact same _
  · have rd (b) : Ready C (R.at r) T x s.t b ↔ Ready C (R.at r) T x s'.t b := by
      unfold Ready; rw [l.blocks, l.used, (l.stage x.τ).new]
    by_cases ok : ∃ b, Ready C (R.at r) T x s.t b
    · obtain ⟨b, ok⟩ := ok
      rw [val_moment reads_still _ ok, val_moment reads_still _ ((rd b).1 ok)]
      simp only [keeping, direct, holding, real, val_map]
      rw [total_congr fun j u => Sums.ofX_congr (S := R.at r) (m x rfl j u) ..]
      refine Hyb.avg_mono _ fun y => go _ l.blocks (congrArg (List.cons _) l.used) (by simp only [Up.Tries.after, l.mus]) (put ?_)
      cases x.pick g T _; exacts [trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, m x rfl⟩]
    · rw [serve_refused fun b u => ok ⟨b, u⟩, serve_refused fun b u => ok ⟨b, (rd b).2 u⟩, val_pure, val_pure]; exact same _
  · have := l.stage τ
    rcases this.picked with n | ⟨h, h', e, e'⟩
    · rw [serve_untold n.1, serve_untold n.2, val_pure, val_pure]; exact same _
    rw [e, e'] at this
    obtain ⟨x, α, n, c, y, r', f'⟩ := h; obtain ⟨_, _, _, _, _, _, off'⟩ := h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, a⟩ := this
    rw [val_tell _ e, val_tell _ e']
    simp only [keeping, direct, holding, real, val_map]
    rw [total_congr fun j u => Sums.ofL_congr (S := R.at r') (a j u) ..]
    exact Hyb.avg_mono _ fun y => go _ l.blocks l.used l.mus (put ⟨rfl, rfl, rfl, rfl, rfl, rfl, a⟩)
  · have := l.stage τ
    rcases this.live with n | ⟨h, h', e, e', this⟩
    · rw [serve_unclosed n.1, serve_unclosed n.2, val_pure, val_pure]; exact same _
    obtain ⟨x, α, n, c, y, r', f'⟩ := h; obtain ⟨_, _, _, _, _, _, off'⟩ := h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, a⟩ := this
    rw [val_close _ _ e, val_close _ _ e']
    have k := closed_congr (S := R.at r') (T := T) (up := call) (draw := fun c => sample c.dist) (h := ⟨x, α, n, c, y⟩) a l'
    rw [show (keeping (direct R T) r f).closed ⟨x, α, n, c, y, r', f'⟩ l' = _ from k]
    exact Hyb.avg_mono _ fun y => go _ l.blocks l.used l.mus (put trivial)
end Held
end Graupel.Proof.Two.Up
