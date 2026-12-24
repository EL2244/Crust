import Gyre.Async.Proof.Keygen.TrueChain
import Gyre.Async.Proof.Keys.Stage
import Gyre.Async.Proof.Keys.TrueEval
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L}

structure OnRun (E : Env L) (ω ω' : Ω I) (σ σf : State ℕ (V L)) (msf : List (Sd L × ℕ × ℕ)) (Δ : Shift L) : Prop where
  (fit : E.Fit) (now : Inside E ω σ) (last : Inside E ω σf) (below : Below σ σf) (luck : (E.c ω).NoLuck σf)
  (link : Linked E ω ω' σf msf Δ)
theorem Env.circ (E : Env L) (ω : Ω I) : (E.c ω).circ = E.p.circuit E.u ω.H := rfl
theorem OnRun.noLuck (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).NoLuck σ := h.below.noLuck' h.luck
theorem OnRun.hyps (h : OnRun E ω ω' σ σf msf Δ) : Output.Hyps (E.c ω) σ :=
  have hG := (Env.good (ω := ω) h.fit).1
  have hR := h.now.reach
  ⟨hG, Output.inv_reach _ hR, Top.heldShown _ hG σ hR, Top.joinedOk _ hG σ hR, Top.oneDecision _ hG σ hR,
    Top.oneFamily _ hG σ hR h.noLuck, Top.decodedTrue _ hG σ hR h.noLuck⟩
theorem OnRun.prescribed (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).UsedPrescribed .none σ :=
  Top.usedPrescribed _ (Env.good h.fit).1 σ h.now.reach h.noLuck
theorem origin_eq {s s' : Sd L} (h : s.origin = s'.origin) : Game.origin s = Game.origin s' := by
  unfold Game.origin; rw [h]
theorem held_blank (h : OnRun E ω ω' σ σf msf Δ) {o} (ho : σ.Had (.holds o)) : Output.TrueOut (E.c ω) σ o ∧
    (E.c ω).ValuesAre .none σ o.sid.origin (chunks L (ω'.β (Game.origin o.sid))) := by
  have hT := Output.held_true h.hyps (Env.good h.fit).2 _ o rfl ho
  obtain ⟨hg, -, ys, hys, -⟩ := id hT
  obtain ⟨pub, hp⟩ := (Chain.started h.hyps h.now.reach h.prescribed _ o rfl ho).1
  refine ⟨hT, ?_⟩
  convert hys using 1
  funext k
  have h3 : o.sid.origin.chunks' = 3 := by simp [Sid.chunks', hg]
  by_cases hk : k < 3
  · rw [Chain.values_coms h.hyps hys (Chain.run_one h.prescribed rfl hp).2 (h3 ▸ hk),
      ← origin_eq (Chain.origin_origin o.sid)]
    exact h.link.blank _ pub hg (h.below.had hp) k hk
  · obtain ⟨pg, -, e⟩ := hys
    rw [e k, if_neg (h3 ▸ hk), chunk_late _ (by omega)]
theorem key_true (h : OnRun E ω ω' σ σf msf Δ) {s D} (hs : σ.Joined s) (ho : s.src ≠ []) (hD : σ.Had (.held (.deal s 1 D))) :
    ∀ k < s.chunks, E.now ω s D (.key k) = vec ((ω'.β (Game.origin s)).chunk k) := fun k hk => by
  obtain ⟨y, rest, e⟩ := List.exists_cons_of_ne_nil ho
  have ho := Output.out_cons e
  obtain ⟨hT, hV⟩ := held_blank h ((h.hyps.joinedOk s hs).2.2.2.1 _ ho)
  rw [← origin_eq (Output.origin_of_out ho), ← Output.origin_of_out ho] at hV
  exact Output.wires_of_out h.hyps hs ho hT hV hD (by simpa [Sid.chunks, ho] using hk)
theorem blank_true (h : OnRun E ω ω' σ σf msf Δ) {s D} (hb : s.fromBlank = true) (hD : σ.Had (.held (.deal s 1 D))) :
    (fun k => Output.trueWires (E.c ω) .none s D (.key k)) = chunks L (ω'.β (Game.origin s)) := by
  have hs := Output.held_joined h.hyps.inv hD
  simp only [Sid.fromBlank, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at hb
  obtain ⟨-, o, ho, hy⟩ := hb
  obtain ⟨hT, hV⟩ := held_blank h ((h.hyps.joinedOk s hs).2.2.2.1 _ ho)
  rw [← origin_eq (Output.origin_of_out ho), ← Output.origin_of_out ho] at hV
  exact (Output.wires_of_blank h.hyps hs ho hT hy hV hD).2
theorem keyAt_true (h : OnRun E ω ω' σ σf msf Δ) {s} (hs : σ.Joined s) (hk : s.key.isSome) :
    E.p.keyAt E.u s = keyOf E ω' (Game.origin s) ∧ ∃ s' pub, σ.Had (.used s' .rho 1 pub) ∧ Game.origin s' = Game.origin s := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨o, ho, hy'⟩ := Option.bind_eq_some_iff.1 hy
  have hh := (h.hyps.joinedOk s hs).2.2.2.1 o ho
  obtain ⟨⟨-, -, ys, hys, hkey, -⟩, hV⟩ := held_blank h hh
  have e := origin_eq (Output.origin_of_out ho)
  obtain ⟨s', pub, hp, e'⟩ := (Chain.started h.hyps h.now.reach h.prescribed _ o rfl hh).2 (by simp [hy'])
  refine ⟨?_, s', pub, hp, (origin_eq e').trans e.symm⟩
  rw [Output.valuesAre_unique h.hyps.good h.hyps.oneDec hys hV, hy'] at hkey
  split_ifs at hkey
  rw [keyOf, e]
  exact keyAt_eq _ (E.circ ω) (hy.trans hkey)
end Gyre.Async.Coupling
