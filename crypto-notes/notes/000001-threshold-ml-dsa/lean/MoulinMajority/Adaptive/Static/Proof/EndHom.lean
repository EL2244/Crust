-- Counterpart under static corruption: `MoulinMajority.Proof.EndHom`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games
universe u v
variable {G : Setup}

structure Hom (m : Type → Type u) (m' : Type → Type v) [Monad m] [Monad m'] where
  f : {α : Type} → m α → m' α
  pure' : ∀ {α : Type} (a : α), f (pure a) = pure a
  bind' : ∀ {α β : Type} (p : m α) (k : α → m β), f (p >>= k) = f p >>= fun a => f (k a)
  map' : ∀ {α β : Type} (k : α → β) (p : m α), f (k <$> p) = k <$> f p

variable {m : Type → Type u} {m' : Type → Type v} [Monad m] [Monad m']

structure Hom.Carries (φ : Hom m m') (μ : Mode G m) (μ' : Mode G m') : Prop where
  table : ∀ w, μ'.table w = φ.f (μ.table w)
  dith : ∀ w a, μ'.dither w a = φ.f (μ.dither w a)
  takes : ∀ t j, μ'.takes t j = φ.f (μ.takes t j)
  first : ∀ w a κ, μ'.firstCommit w a κ = φ.f (μ.firstCommit w a κ)
  enter : ∀ e, μ'.enter e = φ.f (μ.enter e)
  after : ∀ x, μ'.online x = φ.f (μ.online x)

variable {φ : Hom m m'} {μ : Mode G m} {μ' : Mode G m'} (h : φ.Carries μ μ') (ρ : Task G → Plan)
include h

theorem Hom.Carries.pass (w : World G) (a : PrepRun G) (κ : PrepResult G) : w.commit μ' a κ = φ.f (w.commit μ a κ) := by
  unfold World.commit
  rcases a.transcript.sid with _ | I
  · exact (φ.pure' _).symm
  · simp only [Option.elim]
    by_cases hc : (w.committed.lookup I).isSome
    · simp only [hc, if_true, φ.bind', φ.pure', φ.map', h.enter]
    · simp only [hc, if_false, Bool.false_eq_true, φ.bind', φ.map', h.first, h.enter]

theorem Hom.Carries.settle (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    w.settle μ' c a p = φ.f (w.settle μ c a p) := by
  cases p with
  | done κ => exact h.pass ..
  | fail => exact (φ.pure' _).symm
  | send s k => exact (φ.pure' _).symm
  | ask x k => exact x.elim

theorem Hom.Carries.answer (x : Move G) (w : World G) : MoulinMajority.Adaptive.answer ρ μ' x w = φ.f (MoulinMajority.Adaptive.answer ρ μ x w) := by
  cases x with
  | online x => simp only [MoulinMajority.Adaptive.answer, φ.map', h.after]
  | look => exact (φ.pure' _).symm
  | abort c =>
    simp only [MoulinMajority.Adaptive.answer]
    split <;> exact (φ.pure' _).symm
  | start j t =>
    simp only [MoulinMajority.Adaptive.answer, φ.bind', h.takes]
    congr 1
    funext b
    split_ifs
    · exact h.settle ..
    · exact (φ.pure' _).symm
  | reply c r p =>
    simp only [MoulinMajority.Adaptive.answer]
    rcases w.runs[c]? with _ | a
    · exact (φ.pure' _).symm
    dsimp only
    rcases a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact (φ.pure' _).symm
    dsimp only
    split
    · rename_i k hk
      rcases hd : Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) with _ | I
      · simp only [φ.bind', φ.pure', apply_ite φ.f, h.dith, h.settle]
      · by_cases hl : (w.tables.lookup I).isSome
        · simp only [hl, if_true, φ.bind', φ.pure', apply_ite φ.f, h.dith, h.settle]
        · simp only [hl, if_false, Bool.false_eq_true, φ.bind', φ.map', h.table, apply_ite φ.f, h.dith, h.settle,
            φ.pure']
    · exact (φ.pure' _).symm
end MoulinMajority.Adaptive
