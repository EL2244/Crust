import Refine.MoulinMajorityFull.Proof.CoordinatorLateRest
open Moulin.Proof.Box MoulinMajority MoulinMajority.ByteBlame
open Moulin.Proof
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Committed
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} {X : Tables}

inductive Gives (X : Tables) : Box.X α → α → Prop
  | ret a : Gives X (.ret a) a
  | ask {z k a} : Gives X (k (X.ora z)) a → Gives X (.ask z k) a
theorem Gives.bind {p : Box.X α} {f : α → Box.X β} {a b} (h : Gives X p a) (u : Gives X (f a) b) : Gives X (p >>= f) b := by
  induction h with
  | ret a => exact u
  | ask _ ih => exact .ask (ih u)
theorem Gives.map {p : Box.X α} {a} (f : α → β) (h : Gives X p a) : Gives X (f <$> p) (f a) := h.bind (.ret _)
theorem gives_call (z : Ora) : Gives X (call z) (X.ora z) := .ask (.ret _)
theorem gives_each : ∀ (n : ℕ) {f : Fin n → Box.X α} {v : Fin n → α}, (∀ i, Gives X (f i) (v i)) → Gives X (each n f) v
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; exact .ret _
  | n + 1, _, v, h => by
    rw [← Fin.cons_self_tail v]
    exact (h 0).bind ((gives_each n fun i => h i.succ).bind (.ret _))
theorem computes_each : ∀ (n : ℕ) {f : Fin n → Prg α} {v : Fin n → α}, (∀ i, Computes X (f i) (v i)) → Computes X (each n f) v
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; exact computes_pure _
  | n + 1, _, v, h => by
    rw [← Fin.cons_self_tail v]
    exact (h 0).bind ((computes_each n fun i => h i.succ).bind (computes_pure _))
theorem Gives.evals {p : Box.X α} {a} (h : Gives X p a) : Evals X (ByteBlame.oracles (G := G) p) a := fun s => by
  induction h with
  | ret a => exact .ret _
  | ask _ ih => exact .ora ih

def muAt (X : Tables) (pk : PK) (m : Bytes) : Bytes := take 64 (X.ora (.h (take 64 (X.ora (.h pk.encode)) ++ m)))
def pickAt (X : Tables) (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) : Option Pick :=
  let ct (j : Fin 16) := take 48 (X.ora (.h (points r A mu wt j))); let c (j : Fin 16) := sampleInBall (X.ora (.h (ct j)))
  (first c).map fun j => ⟨least r A wt j, ct j, c j⟩
theorem gives_digest (pk m) : Gives X (digest MoulinMajority.hash pk m) (muAt X pk m) :=
  (gives_call _).bind ((gives_call _).bind (.ret _))
theorem computes_digest (pk m) : Computes X (digest (fun y => query (.ora (.h y))) pk m) (muAt X pk m) :=
  (computes_ora _).bind ((computes_ora _).bind (computes_pure _))
theorem gives_steer (r A mu wt) : Gives X (pickOffset r MoulinMajority.hash A mu wt) (pickAt X r A mu wt) :=
  (gives_each _ fun _ => (gives_call _).map _).bind ((gives_each _ fun _ => (gives_call _).map _).bind (.ret _))
theorem computes_steer (r A mu wt) : Computes X (pickOffset r (fun y => query (.ora (.h y))) A mu wt) (pickAt X r A mu wt) :=
  (computes_each _ fun _ => (computes_ora _).map _).bind ((computes_each _ fun _ => (computes_ora _).map _).bind (computes_pure _))
def answerAt (X : Tables) : (x : Ask) → x.Ans
  | .matrix rho => X.ora (.a rho)
  | .weights rid ω => X.ora (.tie rid ω)
  | .spend key A m => muAt X (key.pk A) m
  | .offsets r A mu wt => fun τ => if τ < 32 then (wt τ).bind (pickAt X r A mu) else none
  | .store .. | .report _ => ()
theorem picks_eq (r A mu) (wt : ℕ → Option Digits) : (fun τ => if h : τ < 32 then
    (fun τ : Fin 32 => (wt τ).bind (pickAt X r A mu)) ⟨τ, h⟩ else none) = answerAt X (.offsets r A mu wt) := by
  funext τ; simp only [answerAt]; split_ifs <;> rfl
theorem evals_serve (s : State G) (a : OnlineRun G) (x : Ask) : ∃ s', Evals X (ByteBlame.oracles (G := G) (s.serve a x)) (answerAt X x, s') := by
  cases x with
  | matrix rho => exact ⟨_, ((gives_call _).map _).evals⟩
  | weights rid ω => exact ⟨_, ((gives_call _).map _).evals⟩
  | spend key A m => exact ⟨_, ((gives_digest _ _).map _).evals⟩
  | offsets r A mu wt =>
    refine ⟨s, ?_⟩
    rw [← picks_eq]
    refine ((gives_each 32 (v := fun τ => (wt τ).bind (pickAt X r A mu)) fun τ => ?_).map
      fun v => (fun τ => if h : τ < 32 then v ⟨τ, h⟩ else none, s)).evals
    cases wt τ
    · exact .ret _
    · exact gives_steer ..
  | store key share => exact ⟨_, (Gives.ret _).evals⟩
  | report key => exact ⟨_, (Gives.ret _).evals⟩
theorem computes_serve (D : RunState G) (x : Ask) :
    ∃ D', Computes X ((serve x).run D) (answerAt X x, D') ∧ D'.l = D.l ∧ D'.due = D.due ∧ D'.kept = D.kept := by
  cases x with
  | matrix rho => exact ⟨D, computes_up (computes_ora _) D, rfl, rfl, rfl⟩
  | weights rid ω => exact ⟨D, computes_up (computes_ora _) D, rfl, rfl, rfl⟩
  | spend key A m => exact ⟨D, computes_up (computes_digest _ _) D, rfl, rfl, rfl⟩
  | offsets r A mu wt =>
    refine ⟨{ D with wt := wt, picks := answerAt X (.offsets r A mu wt) }, ?_, rfl, rfl, rfl⟩
    have : Computes X ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
        each 32 fun τ => (wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu)) (answerAt X (.offsets r A mu wt)) := by
      rw [← picks_eq]
      refine (computes_each 32 (v := fun τ => (wt τ).bind (pickAt X r A mu)) fun τ => ?_).map
        fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none
      cases wt τ
      · exact computes_pure _
      · exact computes_steer _ _ _ _
    exact (computes_up this D).bind (computes_pure _)
  | store key share => exact ⟨D, computes_pure _, rfl, rfl, rfl⟩
  | report key => exact ⟨D, computes_pure _, rfl, rfl, rfl⟩
theorem computes_hashAt (w y) : Computes X (hashAt w y) (X.hashed w y) := (computes_fn _).map _
def Closed (X : Tables) (p : Prg α) : Prop := ∃ a, Computes X p a
theorem closed_of {p : Prg α} {a} (h : Computes X p a) : Closed X p := ⟨a, h⟩
theorem Closed.bind {p : Prg α} {f : α → Prg β} (h : Closed X p) (u : ∀ a, Closed X (f a)) : Closed X (p >>= f) :=
  h.elim fun a h => (u a).elim fun b u => ⟨b, h.bind u⟩
theorem closed_filterMapM {f : α → Prg (Option β)} (hf : ∀ x, Closed X (f x)) : ∀ L : List α, Closed X (L.filterMapM f)
  | [] => (closed_of (computes_pure _))
  | a :: L => by
    rw [List.filterMapM_cons]
    refine (hf a).bind fun y => ?_
    cases y with
    | none => exact closed_filterMapM hf L
    | some b => exact (closed_filterMapM hf L).bind fun _ => (closed_of (computes_pure _))
theorem closed_verify (pk m s) : Closed X (verify (fun y => query (.ora (.h y))) pk m s) :=
  Closed.bind ((closed_of (computes_digest _ _)).bind fun _ => (closed_of (computes_ora _)).bind fun _ => (closed_of (computes_pure _)))
    fun _ => (closed_of (computes_ora _)).bind fun _ => (closed_of (computes_pure _))
theorem closed_signatures (D : RunState G) (p ts m z) : Closed X (D.signatures p ts m z) := by
  refine closed_filterMapM (fun ⟨τ, n⟩ => ?_) _
  show Closed X (match D.picks τ, D.wt τ with | some y, some wt => _ | _, _ => _)
  split
  · exact (closed_verify _ _ _).bind fun _ => (closed_of (computes_pure _))
  · exact (closed_of (computes_pure _))
end Refine.MoulinMajorityFull.Coordinator.Committed
