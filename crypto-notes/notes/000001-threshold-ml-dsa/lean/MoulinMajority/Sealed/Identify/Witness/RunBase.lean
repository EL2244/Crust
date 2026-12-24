import MoulinMajority.Sealed.Identify.Witness.RunStatement
import MoulinMajority.Sealed.Witness.Rounds
/-! # Code of the coordinator beside cheaters, at a fixed table -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map)
open MoulinMajority.Sealed.Seen (Tables ran eval_mem ran_pure ran_bind)
open Moulin.Proof.Box (X)
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- The machines answer moves, and the cheaters answer the coordinator. -/
def around (B : Cheaters D) : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → B.σ × Config (layered D) →
    Prog (Oracle G) (Oracle.Ans G) (Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ × Config (layered D))
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (model D).answer x s.2
  | .inr x, s => do
    let y ← (B.act x s.1).serve (model D).answer s.2
    x.2.salt.elim (pure (y.1.1, y.1.2, y.2)) fun _ => (fun v => ({ y.1.1 with salt := v }, y.1.2, y.2)) <$> sample (unif Dig)
theorem serve_then {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → Prog Q R β) (s : σ) : (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := Prog.serve_bind ..
theorem fixed_then {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (p : Prog Z W α) (k : α → Prog Z W β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z f ih => exact ih _
variable (o : Tables G) (B : Cheaters D)
def Goes (p : Coordinator D α) (h : Held G) (s : B.σ × Config (layered D)) (a : α) (h' : Held G) (s' : B.σ × Config (layered D)) : Prop :=
  ((a, h'), s') ∈ (fixed o ((p h).serve (around B) s)).support
variable {o B} {h h' h'' : Held G} {s s' s'' : B.σ × Config (layered D)}
theorem Goes.pure (a : α) : Goes o B (pure a) h s a h s := (PMF.mem_support_pure_iff ..).2 rfl
theorem Goes.bind {p : Coordinator D α} {f : α → Coordinator D β} {a b} (u : Goes o B p h s a h' s') (v : Goes o B (f a) h' s' b h'' s'') :
    Goes o B (p >>= f) h s b h'' s'' := by
  show _ ∈ (fixed o (Prog.serve _ (p h >>= fun x => f x.1 x.2) s)).support
  rw [serve_then, fixed_then]
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, u, v⟩
theorem Goes.map {p : Coordinator D α} (f : α → β) {a} (u : Goes o B p h s a h' s') : Goes o B (f <$> p) h s (f a) h' s' := by
  rw [← bind_pure_comp]; exact u.bind (.pure _)
theorem Goes.modify (f : Held G → Held G) : Goes o B (modify f) h s () (f h) s := (PMF.mem_support_pure_iff ..).2 rfl
theorem Goes.get : Goes o B get h s h h s := (PMF.mem_support_pure_iff ..).2 rfl
theorem Goes.drawn {p : PMF β} {b} (u : b ∈ p.support) : Goes o B (drawn p) h s b h s :=
  (PMF.mem_support_bind_iff ..).2 ⟨b, u, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem Goes.move (x) : Goes o B (move x) h s (eval o ((model D).answer x s.2)).1 h (s.1, (eval o ((model D).answer x s.2)).2) := by
  show _ ∈ (fixed o ((_ <$> (model D).answer x s.2) >>= _)).support
  rw [bind_map_left, fixed_then]
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, eval_mem o _, (PMF.mem_support_pure_iff ..).2 rfl⟩
variable (o B) in
/-- The code reads the value a and changes nothing. -/
def Finds (p : Coordinator D α) (a : α) : Prop := ∀ h s, Goes o B p h s a h s
theorem Finds.pure (a : α) : Finds o B (pure a) a := fun _ _ => .pure a
theorem Finds.point (x : Point G) : Finds o B (point x) (o (.inr x)) := fun _ _ => Goes.move (.oracle (.inr x))
theorem Finds.bind {p : Coordinator D α} {f : α → Coordinator D β} {a b} (u : Finds o B p a) (v : Finds o B (f a) b) : Finds o B (p >>= f) b :=
  fun h s => (u h s).bind (v h s)
theorem Finds.map {p : Coordinator D α} (f : α → β) {a} (u : Finds o B p a) : Finds o B (f <$> p) (f a) := fun h s => (u h s).map f
theorem Finds.each {n : ℕ} {f : Fin n → Coordinator D α} {v : Fin n → α} (u : ∀ i, Finds o B (f i) (v i)) : Finds o B (each n f) v := by
  induction n with
  | zero => exact (Subsingleton.elim v _ : v = Fin.elim0) ▸ .pure _
  | succ n ih => rw [each_succ, ← Fin.cons_self_tail v]; exact (u 0).bind ((ih fun i => u i.succ).bind (.pure _))
theorem Finds.oracles (p : X β) : Finds o B (oracles p) (eval (fun z => o (.inl z)) p) := fun h s => by
  induction p with
  | ret a => exact .pure a
  | draw q k ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, q.support_nonempty.some_mem, ih _⟩
  | ask z k ih => exact ih _
theorem goes_tell (j x) : Goes o B (tell j x) h s (ran o (Sealed.tell D j 0 (.inr x)) s.2).1 h (s.1, (ran o (Sealed.tell D j 0 (.inr x)) s.2).2) := by
  have e : ran o (Sealed.tell D j 0 (.inr x)) s.2 = ((eval o ((model D).answer (.step j 0 (.inr x)) s.2)).1.elim .nothing (·.1.1),
      (eval o ((model D).answer (.step j 0 (.inr x)) s.2)).2) := eval_bind ..
  rw [e]; exact (Goes.move _).map _
theorem goes_tells {n : ℕ} (e : Fin n → Party G) (x : Fin n → Order G V) {w c'} (u : ran o (each n fun j => Sealed.tell D (e j) 0 (.inr (x j))) s.2 = (w, c')) :
    Goes o B (each n fun j => tell (e j) (x j)) h s w h (s.1, c') := by
  induction n generalizing s with
  | zero => cases u; exact .pure _
  | succ n ih =>
    rw [each_succ, ran_bind, ran_bind] at u
    cases u
    rw [each_succ]
    exact (goes_tell _ _).bind ((ih (s := (s.1, _)) _ _ rfl).bind (.pure _))
/-- The joined program is the code of the coordinator among the machines and the cheaters. -/
theorem serve_around {γ : Type} (p : Prog (Threshold.Move (layered D) ⊕ Held G × Seen G V) (Two Threshold.Move.Reply fun _ => Answer G) γ) (σ : B.σ) (c) :
    ((p.serve (fun
      | .inl x, s => .ask (.inl x) fun y => .ret (y, s)
      | .inr x, s => do
        let y ← (B.act x s).via fun m => .ask (.inl m) .ret
        x.2.salt.elim (pure y) fun u => .ask (.inr u) fun v => .ret ({ y.1 with salt := v }, y.2)) σ :
        Prog (Threshold.Move (layered D) ⊕ Shot G) (Two Threshold.Move.Reply fun _ => Dig) _).via
      (fun | .inl x => call x | .inr _ => sample (unif Dig))).serve (model D).answer c = (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (around B) (σ, c) := by
  have back {δ : Type} (q : Prog (Threshold.Move (layered D)) Threshold.Move.Reply δ) : (q.via (R' := Two Threshold.Move.Reply fun _ : Shot G => Dig)
      fun m => .ask (.inl m) .ret).via (fun | .inl x => call x | .inr _ => sample (unif Dig)) = q := by
    induction q with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  induction p generalizing σ c with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b σ c)
  | ask x k ih =>
    rcases x with x | x
    · show (model D).answer x c >>= _ = _ <$> ((_ <$> (model D).answer x c) >>= _)
      rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 σ r.2)
    · show Prog.serve _ (Prog.via _ ((Prog.via _ (B.act x σ) >>= _) >>= _)) c = _ <$> ((Prog.serve _ (B.act x σ) c >>= _) >>= _)
      rw [LawfulMonad.bind_assoc, Common.via_bind, back, serve_then, LawfulMonad.bind_assoc, _root_.map_bind]
      refine congrArg _ (funext fun y => ?_)
      cases x.2.salt with
      | none => exact ih _ _ _
      | some u => exact congrArg (Prog.draw _) (funext fun v => ih _ _ _)
end MoulinMajority.Sealed.Identify
