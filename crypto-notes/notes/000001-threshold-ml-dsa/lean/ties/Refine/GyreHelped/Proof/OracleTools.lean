import Refine.GyreHelped.Statement.Oracle
import Refine.GyreHelped.Proof.GameSim
import Common.Tools.OracleTable
/-! # Couplings that pay from a potential, and tables drawn at first use -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {α β α' β' σ τ : Type}

/-- The law of a program that calls nothing. -/
abbrev lawOf (p : Pg α) : PMF α := Env.closed.law p

theorem Sim.imp {Rel Rel' : α → β → Prop} {p : Pg α} {p' : Pg β} (c : Sim Rel p p') (h : ∀ a b, Rel a b → Rel' a b) : Sim Rel' p p' :=
  Coupled.mono c h le_rfl le_rfl
/-- The results can be drawn together so that `Rel` holds, but for a loss that `φ` pays beside the potential `Φ` of the first result. -/
def Pays (Rel : α → β → Prop) (φ : ℝ≥0∞) (p : Pg α) (p' : Pg β) (Φ : α → ℝ≥0∞) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a, F a ≤ 1) → (∀ a b, Rel a b → F a ≤ F' b + Φ a) → mean (lawOf p) F ≤ mean (lawOf p') F' + φ
namespace Pays
variable {Rel : α → β → Prop} {φ φ' : ℝ≥0∞} {Φ : α → ℝ≥0∞}
theorem pure {a : α} {b : β} (r : Rel a b) (h : Φ a ≤ φ) : Pays Rel φ (Pure.pure a) (Pure.pure b) Φ := fun F F' _ hF => by
  simp only [lawOf, Env.law_pure, mean_pure]; exact (hF a b r).trans (by gcongr)
theorem bind {Rel₂ : α' → β' → Prop} {Φ₂ : α' → ℝ≥0∞} {p : Pg α} {p' : Pg β} {f : α → Pg α'} {f' : β → Pg β'} (c : Pays Rel φ p p' Φ)
    (c₂ : ∀ a b, Rel a b → Pays Rel₂ (Φ a) (f a) (f' b) Φ₂) : Pays Rel₂ φ (p >>= f) (p' >>= f') Φ₂ := fun F F' h1 hF => by
  simp only [lawOf, law_seq, mean_bind]
  exact c _ _ (fun a => mean_le_one _ h1) fun a b r => c₂ a b r F F' h1 hF
theorem mono {p : Pg α} {p' : Pg β} (c : Pays Rel φ p p' Φ) (h : φ ≤ φ') : Pays Rel φ' p p' Φ := fun F F' h1 hF =>
  (c F F' h1 hF).trans (by gcongr)
theorem imp {Rel' : α → β → Prop} {Φ' : α → ℝ≥0∞} {p : Pg α} {p' : Pg β} (c : Pays Rel φ p p' Φ)
    (h : ∀ a b, Rel a b → Rel' a b ∧ Φ' a ≤ Φ a) : Pays Rel' φ p p' Φ' := fun F F' h1 hF =>
  c F F' h1 fun a b r => (hF a b (h a b r).1).trans (by gcongr; exact (h a b r).2)
/-- A coupling with no loss keeps a constant potential. -/
theorem of_sim {p : Pg α} {p' : Pg β} (c : Sim Rel p p') : Pays Rel φ p p' fun _ => φ := fun F F' h1 hF => by
  have := c (fun a => F a - φ) F' (fun a => tsub_le_self.trans (h1 a)) fun a b r => tsub_le_iff_right.2 (hF a b r)
  rw [one_mul, add_zero] at this
  calc mean (lawOf p) F ≤ mean (lawOf p) fun a => F a - φ + φ := mean_mono _ fun a _ => le_tsub_add
    _ ≤ _ := by rw [mean_add_const]; gcongr
/-- What holds of all results on the right may be added. -/
theorem and_right {p : Pg α} {p' : Pg β} {A : β → Prop} (c : Pays Rel φ p p' Φ) (h : ∀ b ∈ (lawOf p').support, A b) :
    Pays (fun a b => Rel a b ∧ A b) φ p p' Φ := fun F F' h1 hF => by
  refine (c F (fun b => if A b then F' b else ⊤) h1 fun a b r => ?_).trans (by rw [mean_congr _ fun b hb => if_pos (h b hb)])
  split_ifs with t
  exacts [hF a b ⟨r, t⟩, by simp]
theorem map_right {Rel₂ : α → β' → Prop} {p : Pg α} {p' : Pg β} {g : β → β'} (c : Pays (fun a b => Rel₂ a (g b)) φ p p' Φ) :
    Pays Rel₂ φ p (g <$> p') Φ := fun F F' h1 hF => by
  rw [lawOf, lawOf, Env.law_map, mean_map]; exact c F _ h1 fun a b r => hF a _ r
theorem map_left {Rel₂ : α' → β → Prop} {Φ₂ : α' → ℝ≥0∞} {p : Pg α} {p' : Pg β} {g : α → α'}
    (c : Pays (fun a b => Rel₂ (g a) b) φ p p' fun a => Φ₂ (g a)) : Pays Rel₂ φ (g <$> p) p' Φ₂ := fun F F' h1 hF => by
  rw [lawOf, Env.law_map, mean_map]; exact c _ F' (fun _ => h1 _) fun a b r => hF _ b r
/-- One draw on both sides, where the values that fail `ok` are paid for. -/
theorem draw (l : PMF α) (ok : α → Prop) (h : mean l (fun a => ind (¬ ok a) + Φ a) ≤ φ) :
    Pays (fun a b => a = b ∧ ok a) φ (sample l) (sample l) Φ := fun F F' h1 hF => by
  simp only [lawOf, Env.law_sample]
  refine le_trans (mean_mono _ fun a _ => ?_) ((mean_add l F' _).le.trans (by gcongr))
  by_cases c : ok a
  · exact (hF a a ⟨rfl, c⟩).trans (by gcongr; exact le_add_self)
  · rw [ind_pos c]; exact (h1 a).trans (le_add_left le_self_add)
/-- A whole run, with one budget for each of two kinds of calls. -/
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Pg (R x × σ)} {h' : (x : Q) → τ → Pg (R x × τ)} {o o' : Q → Bool}
    {Inv : ℕ → ℕ → σ → τ → Prop} {Ψ : ℕ → ℕ → σ → ℝ≥0∞}
    (hh : ∀ x s t a b, (o x).toNat ≤ a → (o' x).toNat ≤ b → Inv a b s t →
      Pays (fun r r' => r.1 = r'.1 ∧ Inv (a - (o x).toNat) (b - (o' x).toNat) r.2 r'.2) (Ψ a b s) (h x s) (h' x t)
        fun r => Ψ (a - (o x).toNat) (b - (o' x).toNat) r.2)
    {E : σ → ℝ≥0∞} (hE : ∀ a b s, E s ≤ Ψ a b s) (p : Prog Q R α) {a b s t} (ha : p.Calls o a) (hb : p.Calls o' b) (hs : Inv a b s t) :
    Pays (fun r r' => r.1 = r'.1 ∧ ∃ a b, Inv a b r.2 r'.2) (Ψ a b s) (p.serve h s) (p.serve h' t) fun r => E r.2 := by
  induction p generalizing a b s t with
  | ret x => exact pure ⟨rfl, a, b, hs⟩ (hE ..)
  | draw l k ih => exact (of_sim (Sim.refl (sample l))).bind fun x _ e => e ▸ ih x (ha x) (hb x) hs
  | ask x k ih => exact (hh x s t a b ha.1 hb.1 hs).bind fun r r' e => by have := ih r.1 (ha.2 _) (hb.2 _) e.2; rwa [e.1] at this ⊢
end Pays

theorem lawOf_serve {Q : Type} {R : Q → Type} (h : (x : Q) → σ → Pg (R x × σ)) (p : Prog Q R α) (s : σ) :
    lawOf (p.serve h s) = lawWith (fun x s => lawOf (h x s)) p s := by
  induction p generalizing s with
  | ret a => exact Env.law_pure _ _
  | draw l k ih => exact (Env.law_sample_seq _ _ _).trans (by simp only [lawWith, ← ih])
  | ask x k ih => exact (law_seq _ _).trans (by simp only [lawWith, ← ih])

/-- Two hosts that agree until the second reaches a state that is bad, and stays so. -/
theorem Sim.serve_bad {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Pg (R x × σ)} {h' : (x : Q) → τ → Pg (R x × τ)}
    {Inv : σ → τ → Prop} {Bad : τ → Prop} (stays : ∀ x t, Bad t → ∀ r ∈ (lawOf (h' x t)).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → Sim (fun r r' => (r.1 = r'.1 ∧ Inv r.2 r'.2) ∨ Bad r'.2) (h x s) (h' x t))
    (p : Prog Q R α) {s t} (hs : Inv s t ∨ Bad t) :
    Sim (fun r r' => (r.1 = r'.1 ∧ Inv r.2 r'.2) ∨ Bad r'.2) (p.serve h s) (p.serve h' t) := by
  have all : ∀ (p p' : Prog Q R α) s t, Bad t →
      Sim (fun r r' => (r.1 = r'.1 ∧ Inv r.2 r'.2) ∨ Bad r'.2) (p.serve h s) (p'.serve h' t) := fun p p' s t b =>
    Coupled.of_forall _ fun r hr _ => .inr (lawWith_inv (h := fun x t => lawOf (h' x t)) stays p' b r (lawOf_serve h' p' t ▸ hr))
  induction p generalizing s t with
  | ret a => exact Sim.pure (hs.imp_left fun i => ⟨rfl, i⟩)
  | draw l k ih => exact Sim.same (sample l) fun b => ih b hs
  | ask x k ih =>
    rcases hs with i | b
    · refine (hh x s t i).bind fun r r' e => ?_
      rcases e with ⟨e, i⟩ | b
      · have := ih r.1 (.inl i); rwa [e] at this ⊢
      · exact all _ _ _ _ b
    · exact all (.ask x k) (.ask x k) _ _ b

section Tables
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The value in the table, or a fresh one. -/
def peek {Q : Type} {R : Q → Type} (z : Z) (T : Tab V) : Prog Q R (V z × Tab V) :=
  match T z with
  | some v => Pure.pure (v, T)
  | none => do let v ← sample (ν z); Pure.pure (v, update T z (some v))
theorem peek_some {Q : Type} {R : Q → Type} {z : Z} {T : Tab V} {v} (h : T z = some v) : (peek ν z T : Prog Q R _) = Pure.pure (v, T) := by
  simp only [peek, h]
theorem peek_none {Q : Type} {R : Q → Type} {z : Z} {T : Tab V} (h : T z = none) :
    (peek ν z T : Prog Q R _) = sample (ν z) >>= fun v => Pure.pure (v, update T z (some v)) := by
  simp only [peek, h]
theorem lawOf_peek (z : Z) (T : Tab V) : lawOf (peek ν z T) = ro ν z T := by
  rcases h : T z with _ | v
  · rw [peek_none ν h, ro_none ν h, lawOf, Env.law_sample_seq]; simp only [Env.law_pure]; rfl
  · rw [peek_some ν h, ro_some ν h, lawOf, Env.law_pure]
theorem lawOf_serve_peek (p : Prog Z V α) (T : Tab V) : lawOf (p.serve (peek ν) T) = lawWith (ro ν) p T := by
  rw [lawOf_serve]; simp only [lawOf_peek]
theorem lawOf_via (g : (z : Z) → V z) (p : Prog Z V α) : lawOf (p.via fun z => Pure.pure (g z)) = Common.fixed g p := by
  induction p with
  | ret a => exact Env.law_pure _ _
  | draw l k ih => exact (Env.law_sample_seq _ _ _).trans (by simp only [Common.fixed, ← ih])
  | ask x k ih => exact ih _
end Tables
theorem look_eq {N : ℕ} {Q : Type} {R : Q → Type} : (look : (z : Point) → Table N → Prog Q R _) = peek (Point.law N) := by
  funext z T; unfold look peek; cases T z <;> rfl
end Refine.GyreHelped
