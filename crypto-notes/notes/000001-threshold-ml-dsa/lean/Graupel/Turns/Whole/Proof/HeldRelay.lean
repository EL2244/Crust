import Graupel.Proof.TwoUpHeldRelay
import Graupel.Turns.Whole.Proof.HeldPlan
import Graupel.Turns.Whole.Proof.SumBase
import Graupel.Turns.Whole.Proof.SumVia
/-! Sums with tokens on stored shares and on offsets agree, step by step. -/
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up.Tokens
export Graupel.Proof.Up.Tokens (Ready serve_refused serve_unclosed serve_untold serve_other serve_untested serve_silent val_close
  val_moment val_more val_ora val_tell val_verdict val_respond via_code total_congr)
end Graupel.Proof.Two.Up.Tokens
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Agree)
open scoped ENNReal
variable {Q : Type} {V : Q → Type} {E : Sign.Engine} {S : Setup E} {R : Rosters S} {C : Caps} {T : Table E} {s1 : Vec 5 Fq}
abbrev direct (R : Rosters S) (s1 : Vec 5 Fq) (T : Table E) (r : ℕ) (f : Party → S.Share) : Code (Top.Ans E) E (Vec 5 Fq) :=
  real (R.at r) T s1 f call fun c => sample c.dist
theorem sum_via (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (s : State S (Vec 5 Fq)) (x r f) :
    s.sum R C T (fun r f => real (R.at r) T s1 f up fun c => sample c.dist) x r f = (s.sum R C T (direct R s1 T) x r f).via up := by
  have e (r f) : (direct R s1 T r f).via up = real (R.at r) T s1 f up fun c => sample c.dist := by
    rw [via_real]; simp only [Sign.Table.via_call, Sign.Table.via_sample]
  rw [State.sum, State.sum, Hop.via_map, via_code]
  simp only [← e, keeping, Up.Tokens.Code.via, Hop.via_map]
theorem closed_congr {up draw} {h : Kept (Vec 5 Fq)} {f f' : Party → S.Share} (a : ∀ j ∈ h.x.set \ S.bad, f j = f' j) (l') :
    (real (R := V) S T s1 f up draw).closed h l' = (real S T s1 f' up draw).closed h l' :=
  bind_congr fun _ => congrArg (· >>= _) (total_congr fun j u => ofLock_congr S (a j u) ..)
theorem responds_congr {up draw} {h : Kept (Vec 5 Fq)} {f f' : Party → S.Share} (a : ∀ j ∈ h.x.set \ S.bad, f j = f' j) (z z') :
    (real (R := V) S T s1 f up draw).responds h z = (real S T s1 f' up draw).responds h z' := by
  simp only [real]
  rw [total_congr (k := .response) fun j u => Sums.ofZ_congr (a j u) _]
/-- The two records differ in the shares alone, which agree at the honest members. -/
def Twin (R : Rosters S) (X : S.Share) (h h' : Kept (With S (Vec 5 Fq))) : Prop :=
  ∃ y, h' = ⟨h.x, h.α, h.name, h.c, h.tk, y⟩ ∧ Agree R X h.x.set h.y y
def Staged (R : Rosters S) (X : S.Share) : Stage (With S (Vec 5 Fq)) → Stage (With S (Vec 5 Fq)) → Prop
  | .new, .new | .over, .over => True
  | .picked h, .picked h' | .told h, .told h' | .locked h, .locked h' => Twin R X h h'
  | _, _ => False
theorem Staged.new {X : S.Share} {a b} (h : Staged R X a b) : a = .new ↔ b = .new := by
  cases a <;> cases b <;> first | exact h.elim | exact iff_of_true rfl rfl | exact iff_of_false nofun nofun
theorem Staged.picked {X : S.Share} {a b} (h : Staged R X a b) : ((∀ k, a ≠ .picked k) ∧ ∀ k, b ≠ .picked k) ∨
    ∃ k k', a = .picked k ∧ b = .picked k' := by
  cases a <;> cases b <;> first | exact h.elim | exact .inr ⟨_, _, rfl, rfl⟩ | exact .inl ⟨nofun, nofun⟩
theorem Staged.told {X : S.Share} {a b} (h : Staged R X a b) : ((∀ k, a ≠ .told k) ∧ ∀ k, b ≠ .told k) ∨
    ∃ k k', a = .told k ∧ b = .told k' := by
  cases a <;> cases b <;> first | exact h.elim | exact .inr ⟨_, _, rfl, rfl⟩ | exact .inl ⟨nofun, nofun⟩
theorem Staged.late {X : S.Share} {a b} (h : Staged R X a b) :
    ((∀ k, ¬ (a = .picked k ∨ a = .told k ∨ a = .locked k)) ∧ ∀ k, ¬ (b = .picked k ∨ b = .told k ∨ b = .locked k)) ∨
    ∃ k k', (a = .picked k ∨ a = .told k ∨ a = .locked k) ∧ (b = .picked k' ∨ b = .told k' ∨ b = .locked k') ∧ Twin R X k k' := by
  cases a <;> cases b <;> first
    | exact h.elim | exact .inr ⟨_, _, .inl rfl, .inl rfl, h⟩ | exact .inr ⟨_, _, .inr (.inl rfl), .inr (.inl rfl), h⟩
    | exact .inr ⟨_, _, .inr (.inr rfl), .inr (.inr rfl), h⟩ | exact .inl ⟨by simp, by simp⟩
structure Like (R : Rosters S) (X : S.Share) (s s' : State S (Vec 5 Fq)) : Prop where
  (e : s.e = s'.e) (fixed : s.fixed = s'.fixed) (lists : s.lists = s'.lists) (blocks : s.t.blocks = s'.t.blocks)
  (used : s.t.used = s'.t.used) (mus : s.t.mus = s'.t.mus) (stage : ∀ τ, Staged R X (s.t.stage τ) (s'.t.stage τ))
  (rest : s.t.crew = s'.t.crew ∧ s.t.tested = s'.t.tested ∧ s.t.cleared = s'.t.cleared)
theorem sum_le (g : (z : Sign.Top) → z.Ans E) {X : S.Share} {s s' : State S (Vec 5 Fq)} (l : Like R X s s') (x : Up.Tokens.Sums.Call) (r f off)
    (m : ∀ y, x = .moment y → ∀ j ∈ y.set \ R.bad r, f j = R.share X r off j) (F F' : _ → ℝ≥0∞)
    (le : ∀ y u u', Like R X u u' → u.e = s.e → u.lists = s.lists → u.fixed = (s.fixed || !x.isOra) → F (y, u) ≤ F' (y, u')) :
    avg (fixed g (s.sum R C T (direct R s1 T) x r f)) F ≤
      avg (fixed g (s'.sum R C T (holding R s1 X call (fun c => sample c.dist) T) x r off)) F' := by
  rw [fixed_still, fixed_still, State.sum, State.sum, val_map, val_map]
  have put {τ y y'} (h : Staged R X y y') (τ') : Staged R X (update s.t.stage τ y τ') (update s'.t.stage τ y' τ') := by
    by_cases e : τ' = τ <;> simp [e, h, l.stage]
  have go (y) {t t'} (b : t.blocks = t'.blocks) (u : t.used = t'.used) (m : t.mus = t'.mus) (st : ∀ τ, Staged R X (t.stage τ) (t'.stage τ))
      (o : t.crew = t'.crew ∧ t.tested = t'.tested ∧ t.cleared = t'.cleared) :=
    le y { s with t := t, fixed := s.fixed || !x.isOra } { s' with t := t', fixed := s'.fixed || !x.isOra }
      ⟨l.e, by rw [l.fixed], l.lists, b, u, m, st, o⟩ rfl rfl rfl
  have same (y) := go y l.blocks l.used l.mus l.stage l.rest
  rcases x with z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ
  · rw [val_ora reads_still, val_ora reads_still]; exact same _
  · rw [val_more reads_still, val_more reads_still, l.blocks]
    split_ifs
    · refine ((val_sample ..).trans_le (avg_le_avg fun u _ => ?_)).trans_eq (val_sample ..).symm
      exact go (some u) (t := s.t.grown g x u) (t' := s'.t.grown g x u) (by simp only [Up.Tokens.Tries.grown, l.blocks]) l.used l.mus
        l.stage l.rest
    · exact same _
  · have rd (b) : Ready C (R.at r) T x s.t b ↔ Ready C (R.at r) T x s'.t b := by
      unfold Ready; rw [l.blocks, l.used, (l.stage x.τ).new]
    by_cases ok : ∃ b, Ready C (R.at r) T x s.t b
    · obtain ⟨b, ok⟩ := ok
      rw [val_moment reads_still _ ok, val_moment reads_still _ ((rd b).1 ok)]
      simp only [keeping, direct, holding, real, val_map]
      rw [total_congr fun j u => Sums.ofX_congr (S := R.at r) (m x rfl j u) ..]
      refine Hyb.avg_mono _ fun y => Hyb.avg_mono _ fun tk => go _ l.blocks (congrArg (List.cons _) l.used)
        (by simp only [Up.Tokens.Tries.after, l.mus]) (put ?_) ⟨by simp only [Up.Tokens.Tries.after, l.rest.1], l.rest.2⟩
      cases x.pick g T _; exacts [trivial, ⟨_, rfl, rfl, rfl, m x rfl⟩]
    · rw [serve_refused fun b u => ok ⟨b, u⟩, serve_refused fun b u => ok ⟨b, (rd b).2 u⟩, val_pure, val_pure]; exact same _
  · have := l.stage τ
    rcases this.picked with n | ⟨h, h', e, e'⟩
    · rw [serve_untold n.1, serve_untold n.2, val_pure, val_pure]; exact same _
    rw [e, e'] at this
    obtain ⟨x, α, n, c, tk, y, r', f'⟩ := h
    obtain ⟨⟨_, _, off'⟩, rfl, rfl, rfl, a⟩ := this
    rw [val_tell _ e, val_tell _ e']
    simp only [keeping, direct, holding, real, val_map]
    rw [total_congr fun j u => Sums.ofL_congr (S := R.at r') (a j u) ..]
    exact Hyb.avg_mono _ fun y => go _ l.blocks l.used l.mus (put ⟨_, rfl, rfl, rfl, a⟩) l.rest
  · have := l.stage τ
    rcases this.told with n | ⟨h, h', e, e'⟩
    · rw [serve_unclosed n.1, serve_unclosed n.2, val_pure, val_pure]; exact same _
    rw [e, e'] at this
    obtain ⟨x, α, n, c, tk, y, r', f'⟩ := h
    obtain ⟨⟨_, _, off'⟩, rfl, rfl, rfl, a⟩ := this
    rw [val_close _ _ e, val_close _ _ e']
    have k := closed_congr (S := R.at r') (T := T) (s1 := s1) (up := call) (draw := fun c => sample c.dist) (h := ⟨x, α, n, c, tk, y⟩) a l'
    rw [show (keeping (direct R s1 T) r f).closed ⟨x, α, n, c, tk, y, r', f'⟩ l' = _ from k]
    exact Hyb.avg_mono _ fun y => go _ l.blocks l.used l.mus (put ⟨_, rfl, rfl, rfl, a⟩) l.rest
  · have rd (e) : s.t.Tests τ j e ↔ s'.t.Tests τ j e := by unfold Up.Tokens.Tries.Tests; rw [l.rest.1, l.rest.2.1]
    by_cases ok : ∃ e, s.t.Tests τ j e
    · obtain ⟨e, ok⟩ := ok
      by_cases least : IsLeast (e.hon : Set Party) j
      · rw [val_verdict _ x ok least, val_verdict _ x ((rd e).1 ok) least]
        refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (val_pure ..).symm)
        exact go _ l.blocks l.used l.mus l.stage ⟨l.rest.1, congrArg (List.cons _) l.rest.2.1, congrArg (update · τ _) l.rest.2.2⟩
      · rw [serve_other x ok least, serve_other x ((rd e).1 ok) least, val_pure, val_pure]
        exact go _ l.blocks l.used l.mus l.stage ⟨l.rest.1, congrArg (List.cons _) l.rest.2.1, l.rest.2.2⟩
    · rw [serve_untested fun e u => ok ⟨e, u⟩, serve_untested fun e u => ok ⟨e, (rd e).2 u⟩, val_pure, val_pure]; exact same _
  · rcases (l.stage τ).late with n | ⟨h, h', e, e', a⟩
    · rw [serve_silent fun k _ u => n.1 k u.1, serve_silent fun k _ u => n.2 k u.1, val_pure, val_pure]; exact same _
    rcases o : s.t.cleared τ with _ | z
    · rw [serve_silent fun k _ u => by simp [Up.Tokens.Tries.Responds, o] at u,
        serve_silent fun k _ u => by simp [Up.Tokens.Tries.Responds, ← l.rest.2.2, o] at u, val_pure, val_pure]
      exact same _
    obtain ⟨x, α, n, c, tk, y, r', f'⟩ := h
    obtain ⟨⟨_, _, off'⟩, rfl, rfl, rfl, a⟩ := a
    rw [val_respond _ ⟨e, o⟩, val_respond _ ⟨e', l.rest.2.2 ▸ o⟩]
    have k := responds_congr (S := R.at r') (T := T) (s1 := s1) (up := call) (draw := fun c => sample c.dist) (h := ⟨x, α, n, c, tk, y⟩) a z z
    rw [show (keeping (direct R s1 T) r f).responds ⟨x, α, n, c, tk, y, r', f'⟩ z = _ from k]
    exact Hyb.avg_mono _ fun y => go _ l.blocks l.used l.mus (put trivial) l.rest
end Graupel.Proof.Two.Up.Tokens.Held
