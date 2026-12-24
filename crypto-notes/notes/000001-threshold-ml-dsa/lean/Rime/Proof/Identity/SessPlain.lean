import Rime.Proof.Identity.SessSigner
import Rime.Proof.OpenSessions.ForgeStep
import Rime.Proof.OpenSessions.OnceCalm
import Rime.Proof.OpenSessions.Shape
open Common Common.Hop Rime.Identity.Many
noncomputable section
namespace Rime.Sess.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Identity Rime.Identity.Many
open Rime.Keygen (asks_bind)
variable {ℓ : Line} {W : World ℓ.n} {α β : Type} (C' : PieceSet (setting ℓ W))
def later (ℓ : Line) (W : World ℓ.n) : Sim ℓ W (Both ℓ W) :=
  { Sess.forger ℓ W with
    sign := fun i _ msg _ => if h : Honest (G := setting ℓ W) i then
      sample (unif Key) >>= fun rnd => Sess.above (⟨i, h⟩, (ascii "rime/open-65/session", msg), rnd) else pure none }
def toLate := { toForge C' with host := answer (later ℓ W) C' }
theorem short : (ascii "rime/open-65/session").length < 256 := by decide
def Nice (p : Right ℓ W α) : Prop := Alike p (p.via (Identity.beside Many.again)) ∧
  Keygen.Asks (Sum.elim (fun x : Signers W × Signed × Key => x.2.1.1.length < 256) fun _ => True) p
theorem Nice.pure (a : α) : Nice (ℓ := ℓ) (W := W) (Pure.pure a) := ⟨.refl _, trivial⟩
theorem Nice.bind {p : Right ℓ W α} {f : α → Right ℓ W β} (h : Nice p) (h' : ∀ a, Nice (f a)) : Nice (p >>= f) :=
  ⟨by rw [Hop.via_bind]; exact Alike.bind h.1 fun a => (h' a).1, asks_bind h.2 fun a => (h' a).2⟩
theorem Nice.map {p : Right ℓ W α} (f : α → β) (h : Nice p) : Nice (f <$> p) := h.bind fun _ => .pure _
theorem Nice.sample (p : PMF α) : Nice (ℓ := ℓ) (W := W) (Common.sample p) := ⟨.refl _, fun _ => trivial⟩
theorem Nice.call (z : Bytes ⊕ Own ℓ W) : Nice (Common.call (R := Both ℓ W) (Sum.inr z)) := ⟨.refl _, trivial, fun _ => trivial⟩
theorem Nice.via {Q : Type} {R : Q → Type} {r : (x : Q) → Right ℓ W (R x)} (h : ∀ x, Nice (r x)) (q : Prog Q R α) : Nice (q.via r) := by
  induction q with
  | ret a => exact .pure a
  | draw p k ih => exact ⟨.draw p fun b _ => (ih b).1, fun b => (ih b).2⟩
  | ask x k ih => exact (h x).bind ih
theorem nice_f (y : Bytes) : Nice ((later ℓ W).f y) := Nice.call _
theorem nice_h (x : Pt ℓ W) (K) : Nice ((later ℓ W).h x K) := Nice.call _
theorem nice_eager (g : Group (setting ℓ W)) (a k c pad U) : Nice (eager (later ℓ W).f g a k c pad U) := by
  rw [eager_via]; exact Nice.via nice_f _
theorem nice_sign (i ks msg rnd) : Nice ((later ℓ W).sign i ks msg rnd) := by
  simp only [later]; split
  · exact ⟨alike_again .., fun _ => ⟨short, fun _ => trivial⟩⟩
  · exact .pure _
theorem nice_closed : Closed (later ℓ W) (later ℓ W) fun p _ => ∀ K, Nice (p K) where
  pure _ := fun _ => .pure _
  bind a b := fun K => (a K).bind fun r => b r.1 r.2
  look x := fun K => (nice_h x K).map _
  ask x := fun K => (nice_h x K).map _
  mu _ _ := fun _ => (nice_f _).bind fun _ => (nice_f _).bind fun _ => .pure _
  number _ := fun _ => .pure _
  close st x _ := fun K => Nice.map _ (by cases st <;> exact nice_h _ K)
  «show» _ _ _ := fun _ => .pure _
  renew _ _ _ _ := fun _ => .pure _
  results g a k c pad U := fun _ => (nice_eager g a k c pad U).map _
  eager g a k c pad U := fun _ => (nice_eager g a k c pad U).map _
theorem nice_answer (x : Dealt.Call (Sig ℓ W)) (s : State ℓ W) : Nice (answer (later ℓ W) C' x s) := by
  by_cases hc : calm x
  · rw [answer_calm C' ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hc]; exact Nice.via (fun e => e.elim) _
  cases x with
  | s x => exact (nice_h x _).map _
  | f y => exact (nice_f y).map _
  | request i l free y =>
    simp only [answer]; split
    · exact Nice.map _ (nice_closed.step C' _ _ _ _ _ (fun _ => (Nice.sample _).map _) (fun _ _ => (Nice.sample _).map _)
        (fun _ _ _ => (nice_sign ..).map _) (fun _ _ => .pure _) _)
    · exact .pure _
  | _ => exact (hc trivial).elim
theorem count_answer (x : Dealt.Call (Sig ℓ W)) (s : State ℓ W) :
    Law.Calls (onBelow fun _ => true) (answer (later ℓ W) C' x s) (!isOra x).toNat := by
  by_cases h : isOra x
  · cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | cases h
  · rw [Bool.not_eq_true] at h; rw [h]
    refine Law.calls_mono (n := Sess.work ℓ * 0 + 1) ?_ (by simp)
    refine answer_calls (drawn_costs (fun _ _ => ?_) (fun _ => ?_) fun i _ _ _ => ?_) C' x (by simp [h]) s
    exacts [calls_call _ le_rfl, calls_call _ le_rfl, by split; exacts [fun _ _ => calls_one _, trivial]]
theorem plain_late {B : Player ℓ W} {N : ℕ} (h : Sends isOra B N) : Plain' W.identity ((toLate C').run B) N := by
  refine ⟨carry (toLate C') call Many.again (fun _ => alike_of_eq rfl) (fun x s => ?_) (fun _ _ => alike_of_eq rfl)
      fun i => alike_of_eq (via_id _).symm,
    asks_run (c := fun _ => True) (toLate C') (fun _ _ _ _ => trivial) (fun x s _ => (nice_answer C' x s).2) (fun _ _ => trivial)
      fun _ => asks_true _,
    leaves_run (P := fun _ => True) (toLate C') (fun a s _ => ?_) fun _ => leaves_true _,
    calls_run (toLate C') (fun _ _ _ _ _ _ _ => trivial) (count_answer C') (fun _ _ => trivial) h⟩
  · have e : (call x).serve (toLate C').host s = answer (later ℓ W) C' x s := bind_pure (answer (later ℓ W) C' x s)
    rw [e]; exact (nice_answer C' x s).1
  · intro y hy
    obtain ⟨g, -, e⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact short
end Rime.Sess.Identity
