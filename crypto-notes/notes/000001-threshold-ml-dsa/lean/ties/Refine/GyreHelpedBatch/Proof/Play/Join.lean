import Refine.GyreHelpedBatch.Proof.Play.JoinLaw
import Refine.GyreHelpedBatch.Proof.Play.Good
import GyreHelped.Main
/-! # From the steps to the two claims -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} (O : Oracles) (key : Keys c)
variable (ω : Table c.p lock)

/-- The reduction's answer to a request. -/
abbrev answered (a : Ask c) (k : Book c) : Moves c (a.Reply × Book c) := (fun x => (x.1, x.2.2)) <$> shim O key a k
/-- The two sides agree. -/
def Joined (u : State c × Tab c) (v : (Book c × Rec c) × Cooked c) : Prop :=
  u.1.book = v.1.1 ∧ u.1.record = v.1.2 ∧ Cooks u.2 v.2 ∧ ¬ u.1.failed ∧ Good O key ω u.2 u.1.book u.1.record u.1.code

theorem Sim.map_left {α β γ : Type} {R : β → γ → Prop} {f : α → β} {p : Pg α} {q : Pg γ} (h : Sim (fun a b => R (f a) b) p q) :
    Sim R (f <$> p) q := by
  unfold Sim at *
  rw [Env.law_map, ← PMF.map_id (Env.closed.law q)]
  exact Coupled.map h
section
variable {Q Q₁ Z Z' α β σ τ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z))
theorem aside_serve (h : (x : Q) → σ → Prog (Z ⊕ Z') (Two V V') (R x × σ)) (p : Prog Q R α) (s : σ) : aside ν (p.serve h s) =
    (fun r => (r.1, r.2.1)) <$> p.serve (fun a u => (fun r => (r.1.1, r.1.2, r.2)) <$> (h a u.1).serve (keeps ν) u.2) (s, fun _ => none) := by
  rw [aside, serve_serve_pair, Functor.map_map]
theorem aside_twice (g : (x : Q₁) → τ → Prog Q R (R₁ x × τ)) (h : (x : Q) → σ → Prog (Z ⊕ Z') (Two V V') (R x × σ)) (p : Prog Q₁ R₁ α)
    (f : α × τ → β) (t : τ) (s : σ) : aside ν ((p.serve g t >>= fun r => pure (f r)).serve h s) =
    (fun r => (f (r.1, r.2.1.1), r.2.1.2)) <$> p.serve (fun a v => (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (keeps ν)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (g a v.1.1).serve h v.1.2) v.2) ((t, s), fun _ => none) := by
  rw [bind_pure_comp, serve_map, serve_serve_pair, aside, serve_map, serve_map, serve_serve_pair]
  simp only [Functor.map_map]
end
theorem join_step (a : Ask c) (h : Step O key a) (u v) (j : Joined O key ω u v) :
    Sim (fun r r' => r.1 = r'.1 ∧ Joined O key ω r.2 r'.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (host O key ω a u.1).serve keepRaw u.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve keepCooked
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (answered O key a v.1.1).serve (model ω) v.1.2) v.2) := by
  obtain ⟨⟨k, s, x, failed⟩, T⟩ := u
  obtain ⟨⟨_, _⟩, U⟩ := v
  obtain ⟨rfl, rfl, hU, live, good⟩ := j
  dsimp only at hU live good
  let out (r : ((a.Reply × Hint c × Book c) × Rec c) × Cooked c) : a.Reply × (Book c × Rec c) × Cooked c := (r.1.1.1, (r.1.1.2.2, r.1.2), r.2)
  refine Sim.law_right (q' := sample (unif F11) >>= fun g => cooked ((shim O key a k).serve (answerAt g ω) s) U >>= fun r => pure (out r)) ?_ ?_
  · have e : ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve keepCooked
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (answered O key a k).serve (model ω) s) U : Pg _) =
        cooked ((shim O key a k).serve (model ω) s) U >>= fun r => pure (out r) := by
      simp only [answered, serve_map, Functor.map_map, cooked, bind_pure_comp]; rfl
    rw [e, Env.law_sample_seq]
    simp only [law_seq]
    rw [← PMF.bind_bind, seed_first ω (shim_third O key k a)]
  refine Sim.map_left ?_
  simp only [host, serve_seq, serve_sample, bind_map_left]
  refine Sim.same _ fun g => (sim_cook _ hU).bind ?_
  rintro ⟨⟨⟨v, hint, k'⟩, s'⟩, T'⟩ ⟨_, U'⟩ ⟨rfl, hU', le, under⟩
  rcases h ω T' k s x g v hint k' s' (good.mono le) under with ⟨rfl, good'⟩ | ⟨ne, O', has, v', x', call, same, good'⟩
  · exact .pure ⟨rfl, rfl, rfl, hU', live, good'⟩
  dsimp only
  rw [if_neg (by cases hint <;> first | exact absurd rfl ne | simp), serve_seq, show Prog.serve keepRaw (ideal O key ω g a.signer hint) T' = pure (O', T') from has, pure_bind, serve_pure,
    some?_ok call]
  rcases v' with _ | v'
  · exact .pure ⟨rfl, rfl, rfl, hU', live, good'⟩
  · obtain rfl := same v' rfl
    exact .pure ⟨rfl, rfl, rfl, hU', by simpa using live, good'⟩

theorem carries_of (steps : ∀ [Wide] c (O) (key : Keys c) a, Step O key a) : Carries := by
  intro _ c O key B count n
  refine ⟨Sim.pr ?_, fun _ _ _ _ _ _ => bounded_of O key⟩
  unfold game Engine.game Engine.play
  rw [LawfulMonad.bind_assoc]
  refine Sim.same (sample (tables c.p lock)) fun ω => ?_
  have run := Sim.serve (fun a u v j => join_step O key ω a (steps c O key a) u v j) B
    (s := (⟨.empty, .empty, ⟨fun _ => none, fun _ _ => none⟩, False⟩, fun _ => none)) (t := ((.empty, .empty), fun _ => none))
    ⟨rfl, rfl, fun _ => rfl, id, Good.empty⟩
  erw [aside_serve (Z := W.Q) (V := W.R) Raw.law (host O key ω), LawfulMonad.bind_assoc,
    aside_twice (Z := W.Q) (V := W.R) Oracle.law (answered O key) (model ω), bind_map_left, bind_map_left]
  refine Sim.bind run ?_
  rintro ⟨⟨r, m, sig⟩, st, T⟩ ⟨_, ⟨k, s⟩, U⟩ ⟨rfl, -, rfl, -, live, -⟩
  dsimp only at live ⊢
  by_cases win : ∃ pub, IsPublic pub (c.setting r ((keyOf GyreHelped.expand ω st.record r).1.1, (keyOf GyreHelped.expand ω st.record r).2)) ∧
      ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧ mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true
  · obtain ⟨pub, hp, w⟩ := win
    refine Sim.congr_right (congrArg (fun x : Pg Prop => x >>= _) (accepts_of hp w)) (Sim.pure ?_)
    rintro (t | ⟨-, t⟩)
    · exact absurd t live
    · exact ⟨trivial, t⟩
  · refine .of_forall _ ?_
    rintro _ (t | ⟨t, -⟩)
    · exact absurd t live
    · exact absurd t win

theorem unforgeable_of (h : Carries) : Unforgeable := by
  intro w c O key B count n Qc QG Qb Rk E R L hB hL
  have := cellsUnforgeable65' c.p lock slots H GyreHelped.expand (toModel O key B) count n (Qc + R) QG (Qb + E) Rk L c.ok le_rfl
    ((h w c O key B count n).2 _ _ _ _ _ _ hB) hL
  have e : ((@Fintype.card lock.F lock.fin : ℕ) : ℝ) = (q : ℝ) ^ 11 := (congrArg Nat.cast card_F11).trans (Nat.cast_pow _ _)
  rw [e] at this
  exact (h w c O key B count n).1.trans this
end Refine.GyreHelpedBatch.Play
