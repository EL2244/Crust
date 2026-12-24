import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesBegin
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesRound
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesHand
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesTake
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesSign
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesQuery
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Code
/-! # Each spot is used once: a whole play -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

theorem begin_once : Once D .empty .empty .empty :=
  ⟨id, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
/-- All requests, from those to helpers and signers and the calls of the function. -/
theorem once_of (round : ∀ n b h, OnceStep D (.inl ⟨.round n b, h⟩)) (hand : ∀ n b h, OnceStep D (.inl ⟨.handOff n b, h⟩))
    (take : ∀ i r b h, OnceStep D (.inl ⟨.take i r b, h⟩)) (one : ∀ i r msg b h, OnceStep D (.inl ⟨.round1 i r msg b, h⟩))
    (two : ∀ i r b h, OnceStep D (.inl ⟨.round2 i r b, h⟩)) (three : ∀ i r b h, OnceStep D (.inl ⟨.round3 i r b, h⟩))
    (query : ∀ z, OnceStep D (.inr z)) : (q : Query c) → OnceStep D q
  | .inr z => query z
  | .inl ⟨.model mv, h⟩ => once_model mv h
  | .inl ⟨.start j r τ, h⟩ => once_start j r τ h
  | .inl ⟨.enrol i r, h⟩ => once_enrol i r h
  | .inl ⟨.nonce i r, h⟩ => once_nonce i r h
  | .inl ⟨.round n b, h⟩ => round n b h
  | .inl ⟨.handOff n b, h⟩ => hand n b h
  | .inl ⟨.take i r b, h⟩ => take i r b h
  | .inl ⟨.round1 i r msg b, h⟩ => one i r msg b h
  | .inl ⟨.round2 i r b, h⟩ => two i r b h
  | .inl ⟨.round3 i r b, h⟩ => three i r b h
theorem onlyOnce : OnlyOnce := by
  intro _ c named count n P u y h tw
  obtain ⟨ω, ⟨_, e₀⟩, h₁⟩ := runs_bind.1 h
  clear e₀
  obtain ⟨⟨⟨out, k, B⟩, t⟩, g, e⟩ := runs_bind.1 h₁
  cases e
  let D : Lot c := ⟨named, u, named⟩
  by_contra nb
  refine (serves_keep (fun st t => ¬ t.bad → Mirror D ω st.1 t st.2 ∧ Once D st.1 t st.2) (fun q st t v st' t' i g nb => ?_)
    (fun _ => ⟨mirror_empty, begin_once⟩) (show Go u false _ _ (out, k, B) t from g) nb).2.clean tw
  obtain ⟨k, B⟩ := st
  obtain ⟨k', B'⟩ := st'
  obtain ⟨m, o⟩ := i fun b => nb ((steady_grows.step _ _ _ _ _ _ _ g).bad b)
  have m' := mirror_step m g nb
  exact ⟨m', once_of once_round once_handOff once_take once_round1 once_round2 once_round3 once_query q ω k B t v k' B' t' m m' (num_step m g nb).stable o g nb⟩
end Refine.GyreHelpedBatch.Play.Hashed
