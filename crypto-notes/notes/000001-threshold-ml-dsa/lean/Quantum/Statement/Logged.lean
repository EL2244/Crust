import Quantum.Statement.Built
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Classical calls on live branches, counted in the run

A host that is still at calls of oracles cannot log them, so Unroll and Shadow do not say how many classical calls a
run makes. Here a tag parts classical calls from the calls of routines, and the run counts the first kind. -/
noncomputable section
namespace Quantum
open Classical Common
variable {Q α β σ : Type} {R : Q → Type} {S : Regs}
/-- Each call with the bit b. -/
def tagged (b : Bool) (p : Prog Q R β) : Prog (Bool × Q) (fun y => R y.2) β :=
  Prod.fst <$> p.serve (fun x _ => .ask (b, x) fun r => .ret (r, ())) ()
/-- Classical calls get the bit false, and the calls of routines get true. -/
def Tree.tag : Tree S Q R α → Tree S (Bool × Q) (fun y => R y.2) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => (k b).tag
  | .ask x k => .ask (false, x) fun r => (k r).tag
  | .act m op k => .act m op fun i => (k i).tag
  | .layer l f k => .layer l (fun x => tagged true (f x)) k.tag
/-- The law of the output, the host's state and the number of classical calls that c marks. -/
def Tree.counted (t : Tree S Q R α) (c : Q → Bool) (h : (x : Q) → σ → PMF (R x × σ)) (ψ : S.Basis → ℂ) (s : σ) :
    PMF (α × σ × ℕ) := lawWith (fun (y : Bool × Q) (u : σ × ℕ) =>
  (h y.2 u.1).map fun r => (r.1, r.2, u.2 + (!y.1 && c y.2).toNat)) (t.tag.shadow ψ) (s, 0)
/-- Without the count this is the shadow's law, and Live bounds the count under every host. -/
def Counts : Prop := ∀ (Q α σ : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) c (h : (x : Q) → σ → PMF (R x × σ)) ψ s,
  (t.counted c h ψ s).map (fun y => (y.1, y.2.1)) = lawWith h (t.shadow ψ) s ∧
  ∀ n, t.Live c ψ n → ∀ y ∈ (t.counted c h ψ s).support, y.2.2 ≤ n
/-- Unroll, where the program of the usual model also makes A's classical calls and keeps the law of each count. -/
def Logged : Prop := ∀ (I Q α V : Type) (R : Q → Type) [Fintype V] [AddCommGroup V] (A : Attacker I Q R α) o o' j q d h
  (enc : (x : Q) → R x → V), (∀ x, o x → Function.Injective (enc x)) → A.Meets o' (Law.Plain o · j) q d h →
  ∃ (B : Attacker I Q R α) (e : V ≃+ B.S.V), B.Meets o' (Once o fun x r => e (enc x r)) (2 * j * q) (2 * j * d) h ∧
    (∀ i, Alike (B.tree i).skel (A.tree i).skel) ∧
    ∀ i c (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Still o host →
      (B.tree i).counted c host B.start s = (A.tree i).counted c host A.start s
/-- Under a relay that fits, on side tables g inside the supports, a run makes at most n + k h classical calls that c marks.
Calls of side oracles are not counted, so their price is not read from this count. -/
def Under : Prop := ∀ (I Q G α σ : Type) (R : Q → Type) (RG : G → Type) (A : Attacker I Q R α) (W : Relay R RG) o a c j k q d h n i
  (g : (z : W.Z) → W.V z) (host : (x : G ⊕ W.Z) → σ → PMF (Two RG W.V x × σ)) s, A.Caps o j q d h →
  W.Fits o a c (A.shadow i) k n → (∀ z, g z ∈ (W.ν z).support) → (∀ z t, ∀ r ∈ (host (.inr z) t).support, r.1 = g z) →
  ∀ y ∈ (((A.under W).tree i).counted (Sum.elim c fun _ => false) host A.start s).support, y.2.2 ≤ n + k * h
/-- The tree cut before its classical call n + 1 that c marks, where it gives a. -/
def Tree.cut (c : Q → Bool) (a : α) : Tree S Q R α → ℕ → Tree S Q R α
  | .ret b, _ => .ret b
  | .draw p k, n => .draw p fun b => (k b).cut c a n
  | .ask x k, n => if c x then (if n = 0 then .ret a else .ask x fun r => (k r).cut c a (n - 1))
      else .ask x fun r => (k r).cut c a n
  | .act m op k, n => .act m op fun i => (k i).cut c a n
  | .layer l f k, n => .layer l f (k.cut c a n)
/-- On live branches the cut changes nothing. So the cut tree has the same shadow, keeps each count of slots, layers and
classical calls, and makes at most n classical calls that c marks on every branch. -/
def CutOff : Prop := ∀ (Q α : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) c (a : α) ψ n o ok q d h,
  t.Live c ψ n → t.Caps o ok q d h →
  Alike ((t.cut c a n).shadow ψ) (t.shadow ψ) ∧ (t.cut c a n).Caps o ok q d h ∧ (t.cut c a n).Caps c ok q d n
end Quantum
