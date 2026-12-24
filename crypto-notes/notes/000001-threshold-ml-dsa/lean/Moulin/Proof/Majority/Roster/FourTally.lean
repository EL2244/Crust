import Common.Hops.Proof.LawVal
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Majority.Roster.FourPlan
import MoulinUnaided.Proof.Box.Base
open Common Common.Hop
noncomputable section
namespace Moulin.Proof.Tally
open Classical Function Shared.Games Common MoulinUnaided.Box
open Common (Layer)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {I Q I' Q' Z N α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem leaves_any {P : γ → Prop} (p : Prog Q R β) {f : β → Prog Q R γ} (h : ∀ b, Leaves P (f b)) : Leaves P (p >>= f) := by
  induction p with
  | ret b => exact h b
  | draw q k ih => exact ih
  | ask x k ih => exact ih
def Tallies (n : (x : Q) → R x → N → N) : Prog Q R β → N → (β → N → Prop) → Prop
  | .ret b, m, P => P b m
  | .draw _ k, m, P => ∀ b, Tallies n (k b) m P
  | .ask x k, m, P => ∀ r, Tallies n (k r) (n x r m) P
variable {n : (x : Q) → R x → N → N} {n' : (x : Q') → R' x → N → N} {m : N}
theorem Tallies.bind {p : Prog Q R β} {P} {f : β → Prog Q R γ} {P'} (h : Tallies n p m P)
    (hf : ∀ b m', P b m' → Tallies n (f b) m' P') : Tallies n (p >>= f) m P' := by
  induction p generalizing m with
  | ret b => exact hf b m h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem Tallies.mono {p : Prog Q R β} {P P'} (h : Tallies n p m P) (f : ∀ b m', P b m' → P' b m') : Tallies n p m P' :=
  bind_pure p ▸ h.bind f
theorem Tallies.map {p : Prog Q R β} {f : β → γ} {P} (h : Tallies n p m fun b => P (f b)) : Tallies n (f <$> p) m P :=
  h.bind fun _ _ e => e
def Still (n : (x : Q) → R x → N → N) (p : Prog Q R β) : Prop := ∀ m, Tallies n p m fun _ m' => m' = m
theorem Still.pure (b : β) : Still n (Pure.pure b : Prog Q R β) := fun _ => rfl
theorem Still.bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Still n p) (hf : ∀ b, Still n (f b)) : Still n (p >>= f) :=
  fun m => (h m).bind fun b _ e => e ▸ hf b m
theorem Still.map {p : Prog Q R β} (h : Still n p) (f : β → γ) : Still n (f <$> p) := h.bind fun _ => .pure _
theorem Still.call {x : Q} (h : ∀ r m, n x r m = m) : Still n (Common.call x : Prog Q R (R x)) := fun m r => h r m
theorem Still.sample (q : PMF β) : Still n (Common.sample q : Prog Q R β) := fun _ _ => rfl
theorem Tallies.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R β} {P} (hp : Tallies n p m P)
    (hh : ∀ x s m, Tallies n' (h x s) m fun r m' => m' = n x r.1 m) (s) : Tallies n' (p.serve h s) m fun r => P r.1 := by
  induction p generalizing s m with
  | ret b => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact (hh x s m).bind fun r _ e => e ▸ ih r.1 (hp r.1) r.2
theorem Tallies.via {f : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R β} {P} (hp : Tallies n p m P)
    (hh : ∀ x m, Tallies n' (f x) m fun r m' => m' = n x r m) : Tallies n' (p.via f) m P :=
  by
    induction p generalizing m with
    | ret b => exact hp
    | draw q k ih => exact fun b => ih b (hp b)
    | ask x k ih => rw [show Prog.ask x k = call x >>= k from rfl, Hop.via_bind, show (call x).via f = f x from bind_pure (f x)]
                    exact (hh x m).bind fun r _ e => e ▸ ih r (hp r)
def below (n : (x : Q) → R x → N → N) : (x : Q ⊕ Z) → Two R V x → N → N | .inl x => n x | .inr _ => fun _ m => m
theorem Tallies.aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) β} {P} (h : Tallies (below n) p m P) :
    Tallies n (Common.aside ν p) m P := (h.serve (n' := n) (fun x T m => by
  rcases x with x | z
  · exact fun _ => rfl
  · simp only [keeps]; split
    exacts [rfl, fun _ => rfl]) _).map
theorem Tallies.run (L : Layer I R α I' R' α) {A : I → Prog Q R α} {P} (hA : ∀ i, Tallies n (A i) m P)
    (first : ∀ j, Still (below n') (L.first j)) (host : ∀ x s m, Tallies (below n') (L.host x s) m fun r m' => m' = n x r.1 m)
    (last : ∀ a s, L.last a s = pure a) (j) : Tallies n' (L.run A j) m P :=
  .aside _ ((first j m).bind fun y _ e => e ▸ ((hA y.1).serve host y.2).bind fun r _ h => last r.1 r.2 ▸ h)

variable {G : Setup}
def passes : (x : Call G) → x.Reply → ℕ × List ℕ → ℕ × List ℕ
  | .keygen N, some _, m | .reshare _ _ N, some _, m =>
    (m.1 + 1, if OnCurve N.ρ 0 fun j p => N.off j (.inl p) then m.2 else m.1 :: m.2)
  | .batch .., some _, m => (m.1 + 1, m.2)
  | _, _, m => m
theorem runs_in {s : State G} {r f} (h : ∀ u, Leaves (fun o => ∀ z ∈ o, z.2.runs = s.runs) (f u)) :
    Leaves (fun o => o.2.runs = s.runs) (s.inRun r f) := by
  unfold State.inRun
  cases s.runs[r]? with
  | none => rfl
  | some u => exact leaves_bind (h u) fun o e => by cases o; exacts [rfl, e _ rfl]
theorem runs_wave {s : State G} {c f} (h : ∀ u a, Leaves (fun o => ∀ z ∈ o, z.2.runs = s.runs) (f u a)) :
    Leaves (fun o => o.2.runs = s.runs) (s.inRequest c f) := by
  unfold State.inRequest
  cases s.requests[c]? with
  | none => rfl
  | some a => exact runs_in fun u => h u a
theorem counts (x : Call G) (s : State G) (l) :
    Leaves (fun o => passes x o.1 (s.runs.length, l) = (o.2.runs.length, offs x o.1 s o.2 l)) (answer x s) := by
  have of {x : Call G} (h : Leaves (fun o => o.2.runs = s.runs) (answer x s)) (e : ∀ y m, passes x y m = m)
      (e' : ∀ y s', offs x y s s' l = l) :
      Leaves (fun o => passes x o.1 (s.runs.length, l) = (o.2.runs.length, offs x o.1 s o.2 l)) (answer x s) :=
    bind_pure (answer x s) ▸ leaves_bind h fun o k => by show _ = _; rw [e, e', k]
  cases x with
  | keygen N | reshare P key N | batch P key nb y =>
    simp only [answer]; split
    · repeat' first | refine leaves_any _ fun _ => ?_ | exact Prod.ext (List.length_append (as := s.runs) (bs := [_])).symm rfl
    · rfl
  | ora z => exact of (leaves_any _ fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  | look => rfl
  | toss ρ v =>
    refine of ?_ (fun _ _ => rfl) fun _ _ => rfl
    simp only [answer, State.toss]; split_ifs
    exacts [leaves_any _ fun _ => rfl, rfl]
  | net r j y =>
    refine of (runs_in fun u => ?_) (fun _ _ => rfl) fun _ _ => rfl
    unfold State.step State.begin State.after
    dsimp only
    repeat' first | (rintro _ ⟨⟩; done) | (rintro _ ⟨⟩; rfl) | refine leaves_any _ fun _ => ?_ | split
  | relay r j L =>
    refine of (runs_in fun u => ?_) (fun _ _ => rfl) fun _ _ => rfl
    unfold State.follow
    repeat' first | (rintro _ ⟨⟩; done) | (rintro _ ⟨⟩; rfl) | refine leaves_any _ fun _ => ?_ | split
  | turn c y =>
    refine of (runs_wave fun u a => ?_) (fun _ _ => rfl) fun _ _ => rfl
    unfold State.turn
    dsimp only
    repeat' first | (rintro _ ⟨⟩; done) | (rintro _ ⟨⟩; rfl) | refine leaves_any _ fun _ => ?_ | split
  | unpad c =>
    refine of (runs_wave fun u a => ?_) (fun _ _ => rfl) fun _ _ => rfl
    unfold State.unpad
    repeat' first | (rintro _ ⟨⟩; done) | (rintro _ ⟨⟩; rfl) | refine leaves_any _ fun _ => ?_ | split
theorem spared (last : Unit → State G → X Bool) (B : Attacker G (Unit × List ℕ))
    (hB : Tallies passes (B ()) (0, []) fun b m => b.2 = m.2) :
    (game fun b s => last b.1 (s.but b.2)).chance B = (offGame last).chance fun i => Prod.fst <$> B i := by
  have e (p : Prog (Call G) Call.Reply (Unit × List ℕ)) (s : State G) (l) (h : Tallies passes p (s.runs.length, l) fun b m => b.2 = m.2) :
      (p.serve answer s >>= fun r => last r.1.1 (r.2.but r.1.2)) =
        ((Prod.fst <$> p).serve (FirmUp.noting answer offs) (s, l) >>= fun r => last r.1 (r.2.1.but r.2.2)) := by
    induction p generalizing s l with
    | ret b => obtain ⟨a, _⟩ := b; cases h; rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s l (h b))
    | ask x k ih =>
      refine (LawfulMonad.bind_assoc (m := X) ..).trans (Eq.trans ?_ (LawfulMonad.bind_assoc (m := X) ..).symm)
      rw [FirmUp.noting, bind_map_left]
      have c := counts x s l
      generalize answer x s = q at c
      induction q with
      | ret o => exact ih o.1 o.2 _ (c ▸ h o.1)
      | draw q k' ih' => exact congrArg (Prog.draw q) (funext fun b => ih' b (c b))
      | ask z k' ih' => exact congrArg (Prog.ask z) (funext fun b => ih' b (c b))
  rw [game, offGame, chance_on, chance_on, play, play, pure_bind, pure_bind, e _ _ [] hB]
end Moulin.Proof.Tally
