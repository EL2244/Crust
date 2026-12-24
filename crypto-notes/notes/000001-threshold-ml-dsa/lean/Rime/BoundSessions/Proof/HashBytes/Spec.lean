import Rime.BoundSessions.Model.HashBytes
import Rime.BoundSessions.Proof.Bound.Statement
import Rime.Proof.HashBytes.Spec
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (frame strings)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Notion heads)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls named work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Common.Hop (Solver)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (stream weight)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Encoding Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {G : Setting} {T : Signer G}
def Under (C : Coding T) (whole : Bool) (w : ℕ) (E : Recorded.Notion G) (A : Attacker C) (v : Gains) (N : ℕ)
    (terms : Win → BoundSessions.Attacker T → Gains → ℝ) (tag : BoundSessions.Attacker T → Gains → ℝ) : Prop :=
  let B := (toTyped C whole).run A; let u := v.under (weight whole) 0; let e := heading B u (2 * calls G w N)
  (∀ c, (game C whole (BoundSessions.game T c).last).chance A ≤ terms c B u + e ∧
    (BoundSessions.game T c).chance B ≤ (game C whole (BoundSessions.game T c).last).chance A + e) ∧
  (game C whole (Recorded.game T E).last).chance A ≤ tag B u + e
abbrev Foe (C : Coding T) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Ask C) Ask.Reply (Forgery G)
def Host : Prop := ∀ G (T : Signer G) (C : Coding T) whole l z s, ∃ m : z.Ans C.L → z.Ans C.L,
  (game C whole l).host (.hash z) s = .ask (.inr z) (fun r => .ret (m r, s)) ∧ (whole → m = id)
def Shape : Prop := ∀ G (T : Signer G), (∀ (C : Coding T) whole, ∃ ans,
    (toTyped C whole).Reads Ask.isOra Call.isOra (fun _ => ()) ans (weight whole)) ∧
  ∃ ans, (toRec T).Reads Call.isOra Call.isOra (fun _ => ()) ans id
def Forger (T : Signer G) (w : ℕ) : Prop := ∀ i, Solver ((toRec T).comp ((Shell.toEuf T).comp (toSigner G.W.identity i))) Call.isOra
  (fun _ => false) (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run ((toRec T).run A))) (fun _ => ((), (), ())) (fun _ => True) 1
  (2 * work G w) False
def Behind : Prop := ∀ G (T : Signer G) (C : Coding T) whole (I Q α D : Type) (R : Q → Type)
  (L : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) I R α) o (data : L.σ → D) ans c (fits : D → Prop) Inv w,
  L.Reads Call.isOra o data ans c → L.Steps Call.isOra (Sum.elim o fun _ => true) Inv w → (∀ s, Inv s → fits (data s)) →
  Solver ((toTyped C whole).comp L) Ask.isOra o (fun A => L.run ((toTyped C whole).run A)) (fun s => ((), data s.2)) (fits ·.2)
    (weight whole (c 1)) (2 * w) False
/-- For an adversary that reads only the bytes that the specification reads, toTyped renames each call x to pt x and reads
its answer back by m. It makes of a quantum adversary A the adversary of the inner game whose tree is A's tree with
its calls so renamed (movedTree), with A's registers, first vector, acts, layers and counts. If A writes each answer
by the code of its type, so does the new adversary. -/
def Lifts : Prop := ∀ G (T : Signer G) (C : Coding T), ∃ (pt : Ask C → Call T) (m : (x : Ask C) → (pt x).Reply → x.Reply),
  (∀ A i, (toTyped C false).run A i = Rime.Whole.moved pt m (A i)) ∧
  ∀ A : Foe C, let A' : Bound.Foe T := ⟨A.S, A.start, fun i => Rime.Whole.movedTree pt m (A.tree i)⟩
  A'.shadow = (toTyped C false).run A.shadow ∧ ∀ q d h, (A.Caps Ask.isOra 1 q d h → A'.Caps Call.isOra 1 q d h) ∧
    ∀ enc (code : (β : Type) → β → A.S.V), (∀ y a, enc (.hash (.o y)) (C.fill (C.sort y) a 0) = code _ a) →
      (∀ rho a, enc (.hash (.a rho)) a = code _ a) → A.Usual Ask.isOra enc q d h → A'.Usual Call.isOra (fun x => code x.Reply) q d h
def Read (C : Coding T) (ok : ℕ → Prop) : Prop :=
  (∀ z : Ora T, (∀ rho, z ≠ .a rho) → (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law) ∧
  ∀ k, ok k → ∃ z p, C.Own z ∧ C.code z = frame (head k) p
def Shared : Prop := ∀ G (T : Signer G) (C : Coding T) (x : Point G), ∃ k k', C.text (.h x) = .ask (.o (input C.w x)) k ∧
  C.text (.f (input C.w x)) = .ask (.o (input C.w x)) k'
end Rime.BoundSessions.Whole
