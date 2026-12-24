import MoulinMajority.Sealed.Identify.Ends
import MoulinMajority.Sealed.Identify.Proof.SureTop
/-! # The log changes nothing else -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
variable {phase : Option ℕ} {opens : Bool} {x : Party G → Input G V} {γ : Type}
theorem kept_send (i s) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (due) : lateKept (D := D) dec t i c phase (.send s k) h x opens due =
    give t.signers opens c x >>= fun y => hearing dec t c phase h y >>= fun r => r.elim (fun f => pure (.inl f, [])) fun f =>
      let u := t.afterCommit; let b (j : Party G) := (f j).1.1
      let names := u.sortedParties.filter fun j => ∃ d ∈ due, shownAt s b j ≠ codeword u.f d (G.point j)
      if names ≠ [] then pure (.inl { blamed := names }, []) else (tested u s b).elim (pure (.inl { misfit := some (shownAt s b) }, [])) fun g =>
        if s.echo = ∅ then pure (.inr (none, h), [g 0]) else
          let v := replyTo u s.spread b {}; let l (j : Party G) := if s.spread then (v.priv j).received false else v.broadcast.list
          phase.elim (h.wrap t.signers f v) (fun n => pure (h, fun j => .online n (l j) fun e => (f e).1.2.2 j)) >>= fun y =>
            lateKept dec t i c phase (k v.broadcast (l i)) y.1 y.2 false (if s.spread then some (g 0) else none) >>= fun y => pure (y.1, g 0 :: y.2) := by
  rw [lateKept]
  refine congrArg _ (funext fun y => ?_)
  unfold hearing
  dsimp only
  by_cases ph : phase = none
  all_goals
    simp only [ph, if_true, if_false]
    refine congrArg _ (funext fun r => ?_)
    rcases r with r | f
    · rfl
    refine if_congr Iff.rfl rfl ?_
    change (match tested t.afterCommit s (fun j => (f j).1.1) with | some f => _ | _ => _) = _
    cases tested t.afterCommit s (fun j => (f j).1.1) <;> rfl
theorem bind_eq {p : Coordinator D α} {f : α → Coordinator D β} {g : α → Coordinator D γ} {φ : γ → β} (u : ∀ a, f a = φ <$> g a) : p >>= f = φ <$> (p >>= g) := by
  rw [_root_.map_bind]; exact congrArg _ (funext u)
theorem late_eq {i} (p : PostCommit G β) : ∀ (h : Record G) x opens due,
    late (D := D) dec t i c phase p h x opens due = Prod.fst <$> lateKept dec t i c phase p h x opens due := by
  induction p with
  | done b => intro h x opens due; rw [lateKept, Functor.map_map]; exacts [(LawfulFunctor.id_map _).symm, nofun, nofun]
  | fail => intro h x opens due; rw [lateKept, Functor.map_map]; exacts [(LawfulFunctor.id_map _).symm, nofun, nofun]
  | ask y k ih => intro h x opens due; rw [late, lateKept]; exact bind_eq fun a => ih a ..
  | send s k ih =>
    intro h x opens due
    rw [late_send, kept_send]
    refine bind_eq fun y => bind_eq fun r => ?_
    rcases r with f | f
    · exact (map_pure ..).symm
    dsimp only [Sum.elim]
    split
    · exact (map_pure ..).symm
    cases tested t.afterCommit s fun j => (f j).1.1
    · exact (map_pure ..).symm
    dsimp only [Option.elim]
    split
    · exact (map_pure ..).symm
    · refine bind_eq fun y => ?_
      rw [ih, _root_.map_bind]; simp only [map_pure]; exact (bind_pure_comp ..).symm
theorem phases_eq {pub i part} (n : ℕ) : ∀ p signed, phases (D := D) dec t pub i c h n p signed = Prod.fst <$> phasesKept dec t pub i c h part n p signed := by
  induction n with
  | zero => exact fun _ _ => (map_pure ..).symm
  | succ n ih =>
    intro p signed
    rw [phases, phasesKept]
    refine bind_eq fun a => ?_
    split
    swap
    · split
      · rename_i n _ _ _ e; exact (n _ _ e).elim
      · exact (map_pure ..).symm
    rename_i ts msg e
    rw [e]
    dsimp only
    rw [late_eq, bind_map_left]
    refine bind_eq fun y => ?_
    rcases y with ⟨y | y, z⟩
    · exact (map_pure ..).symm
    · refine bind_eq fun a => ?_
      rw [ih, _root_.map_bind]; simp only [map_pure]; exact (bind_pure_comp ..).symm
/-- The steps of a batch after its commit point, with the log. -/
def restKept (t : Task G) (h : Record G) (dec : Reader G) (pub : List KeyInfo) (i : Party G) (key : KeyInfo) (c : Party G → ℕ) (n : ℕ) (κ : PrepResult G)
    (x : Party G → Input G V) : Coordinator D ((Option (Finding G) × Bool) × List (Outcome G)) := do
  let word := h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← late dec t i c none (openMaskedKey t.afterCommit i key word κ.revealed) h x false none with
  | .inr (some p, h') => let y ← phasesKept dec t pub i c h' (publicNonce t h.log κ.revealed) n p false; pure (y.1, .load t c key (some p) :: y.2)
  | .inr (none, _) => pure ((none, false), [.load t c key none])
  | .inl y => pure ((some y, false), [])
theorem rest_eq {pub i key n κ} : rest (D := D) t h dec pub i key c n κ x = Prod.fst <$> restKept t h dec pub i key c n κ x := by
  refine bind_eq fun y => ?_
  rcases y with y | ⟨_ | p, h'⟩
  · exact (map_pure ..).symm
  · exact (map_pure ..).symm
  · dsimp only
    rw [phases_eq (part := publicNonce t h.log κ.revealed), _root_.map_bind]; simp only [map_pure]; exact (bind_pure_comp ..).symm
theorem batch_eq {pub S i key K n} : batch (D := D) dec pub S i key K n = Prod.fst <$> batchKept dec pub S i key K n := by
  rw [batch, batchKept]
  refine bind_eq fun a => bind_eq fun _ => bind_eq fun y => ?_
  rw [apply_ite (Prod.fst <$> ·)]
  refine if_congr Iff.rfl (map_pure ..).symm (bind_eq fun _ => bind_eq fun _ => bind_eq fun _ => bind_eq fun y => ?_)
  rcases y with y | ⟨κ, h, x⟩
  exacts [(map_pure ..).symm, rest_eq]
theorem lifetime_eq {pub key K} (n : ℕ) : ∀ p, lifetime (D := D) dec pub key K n p = Prod.fst <$> lifetimeKept dec pub key K n p := by
  induction n with
  | zero => exact fun _ => (map_pure ..).symm
  | succ n ih =>
    intro p
    rw [lifetime, lifetimeKept]
    refine bind_eq fun a => ?_
    rcases p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact (map_pure ..).symm
    · exact (map_pure ..).symm
    dsimp only
    rw [batch_eq, bind_map_left]
    refine bind_eq fun y => ?_
    rw [ih, bind_map_left]
    exact bind_eq fun y => (map_pure ..).symm
theorem kept_eq (B : Cheaters D) (n) (y : Start D) : B.kept dec n y = (fun u => (((u.1.1.1, u.1.1.2.1.1, u.1.1.2.1.2, u.1.2.missed), u.1.1.2.2), u.1.2.read)) <$>
    ((do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec y.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _).run {}).serve (cheat B) (B.first y) := by
  unfold Cheaters.kept
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x <;> rfl
theorem same : Same := fun G V D dec B n z => by
  have e : (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) : Coordinator D _) =
      Prod.map id Prod.fst <$> (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})) :=
    bind_eq fun a => by rw [lifetime_eq, bind_map_left]; exact bind_eq fun y => (map_pure ..).symm
  rw [joined_eq, kept_eq, e, StateT.run_map, Common.serve_map, Functor.map_map, Functor.map_map]
  rfl
theorem Wp.unbind {o : Table G} {p : Code D α} {f : α → Code D β} {Q : β → St D → Prop} (h : Wp o (p.bind f) z Q) : Wp o p z fun a z' => Wp o (f a) z' Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ h
    · exact fun a z' hf => ih _ (h a z' hf)
theorem Gives.unmap {o : Table G} {p : Coordinator D α} {q : Coordinator D β} {f : α → β} (e : q = f <$> p) {Q : β → Held G → St D → Prop} (h : Gives o q m z Q) :
    Gives o p m z fun a => Q (f a) := Wp.unbind (e ▸ h :)
theorem clashed_kept {p : Coordinator D α} {q : Coordinator D β} {f : α → β} (e : q = f <$> p) {s q'} (u : Spares w s c q' q) (b : Base w z) (cl : Clashed w m)
    {Q : α → Held G → St D → Prop} : Gives w.o p m z fun y m' z' => Clashed w m' ∨ Q y m' z' := (Gives.unmap e (u m z b)).mono fun _ _ _ a => .inl (cl.mono a.2.1)
end MoulinMajority.Sealed.Identify.Sure
