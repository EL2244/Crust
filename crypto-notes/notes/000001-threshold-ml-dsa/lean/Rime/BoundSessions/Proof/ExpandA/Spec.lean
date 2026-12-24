import Rime.BoundSessions.Model.ExpandA
import Rime.Proof.ExpandA.Spec
open Rime.BoundSessions.Recorded Rime.Recorded
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Notion heads)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Asks atop mark)
export Common.Hop (Flat Solver)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (stream)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.Reply Ask.isOra atop fill hidden of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Wide
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {G : Setting} {T : Signer G}
def whole (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G)
    (rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ)
    (c : Win) (A : Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  solvers.terms T c C' ld w ((toMat T).run A) (v.under (· + 1) 0) N fun r => let B := (planted T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0
def Under (w : ℕ) (E : Notion G) (terms : Win → Attacker T → Gains → ℕ → ℝ) (more : Gains → ℕ → ℝ)
    (A : Attacker T) (v : Gains) (N : ℕ) : Prop := let n := 30 * calls G w N
  (∀ c, (game (BoundSessions.game T c).last).chance A ≤ hidden v n (terms c A v N)) ∧
  (game (Recorded.game T E).last).chance A ≤ hidden v n (terms .released A v N + more (v.under (· + 1) 0) N)
def UnderBoth (C : Whole.Coding T) (w : ℕ) (E : Notion G) (terms : Win → Attacker T → Gains → ℕ → ℝ)
    (more : Gains → ℕ → ℝ) (A : Both C) (v : Gains) (N : ℕ) : Prop :=
  let n := 30 * calls G w N; let B := (toWide C).run A; let u := v.under (· + 1) 0
  let e := Whole.heading ((toMat T).run B) u (2 * calls G w N)
  (∀ c, (both C (BoundSessions.game T c).last).chance A ≤ hidden v n (terms c B v N + e)) ∧
  (both C (Recorded.game T E).last).chance A ≤ hidden v n (terms .released B v N + more u N + e)
def Host : Prop := ∀ G (T : Signer G) l s, (∀ p, (game l).host (.x p) s = .ask (.inr (.inl p)) fun r => .ret (r, s)) ∧
  (∀ z h, (game (T := T) l).host (.send (.ora z) h) s = .ask (.inr (.inr z)) fun r => .ret (r, s)) ∧
  ∀ C : Whole.Coding T, (∀ p, (both C l).host (.x p) s = .ask (.inr (.inl p)) fun r => .ret (r, s)) ∧
    (∀ y h, (both C l).host (.send (.hash (.o y)) h) s = .ask (.inr (.inr (.o y))) fun r => .ret (Whole.shown C false y r, s)) ∧
    ∃ ans, (toWide C).Reads (Ask.isOra Whole.Ask.isOra) (Ask.isOra Call.isOra) (fun _ => ()) ans id

abbrev mark : Ask (Plain (T := T)) → Bool := Ask.isOra Call.isOra
def Msis (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Solver ((planted T C' ld r).comp (Sess.toMsis T C')) mark (fun _ => true)
    (fun A => (Sess.toMsis T C').run ((planted T C' ld r).run A)) (fun s => (stored s.1, ())) (·.1.1.Fits ld) (width G)
    (atop G w 1 w) True
def RowsKey (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let M := toMat T; let U := upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver (M.comp ((Shell.toEuf T).comp (toSigner G.W.identity i))) mark (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run (M.run A))) (fun _ => ((), (), ())) (fun _ => True) 2 (2 * work G w + 1) False) ∧
  (∀ c j i, Solver (M.comp ((U.comp (toKem T c C' ld)).comp (toPair G.W.kem (G.n ^ 2) j i))) mark (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run (M.run A)))) (fun _ => ((), (), ())) (fun _ => True) 2
    (2 * n + 1) False) ∧
  ∀ c i, Solver (M.comp ((U.comp (toPrf T c C' ld)).comp (toKey G.W.prf i))) mark (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run (M.run A)))) (fun s => ((), s.2.1.2.data, ())) (·.2.1.Fits ld) 2
    (4 * n + 3) False
def Forger (T : Signer G) (w : ℕ) : Prop := ∀ i,
  Solver ((toMat T).comp ((Whole.toRec T).comp ((Shell.toEuf T).comp (toSigner G.W.identity i)))) mark (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run ((toMat T).run A)))) (fun _ => ((), (), (), ()))
    (fun _ => True) 2 (4 * work G w + 1) False
/-- The layer from bytes to uses of the hash, toWide, renames each call x to pt x and reads its answer back by m. It makes
of a quantum adversary A the one whose tree is A's tree with its calls so renamed (movedTree), with A's registers,
first vector, acts, layers and counts. If A writes each answer by the code of its type, so does the new adversary. -/
def Lifts : Prop := ∀ G (T : Signer G) (C : Whole.Coding T), ∃ (pt : Ask (Bare C) → Ask (Plain (T := T)))
    (m : (x : Ask (Bare C)) → (pt x).Reply Call.Reply → x.Reply Whole.Ask.Reply),
  (∀ A i, (toWide C).run A i = Rime.Whole.moved pt m (A i)) ∧
  ∀ A : Quantum.Attacker (Party G → Option G.W.identity.VK) (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G),
  let A' : Quantum.Attacker _ (Ask (Plain (T := T))) (Ask.Reply Call.Reply) (Forgery G) :=
    ⟨A.S, A.start, fun i => Rime.Whole.movedTree pt m (A.tree i)⟩
  A'.shadow = (toWide C).run A.shadow ∧ ∀ q d h, (A.Caps (Ask.isOra Whole.Ask.isOra) 1 q d h → A'.Caps mark 1 q d h) ∧
    ∀ enc (code : (β : Type) → β → A.S.V), (∀ y u a, enc (.send (.hash (.o y)) u) (C.fill (C.sort y) a 0) = code _ a) →
      (∀ p a, enc (.x p) a = code _ a) → A.Usual (Ask.isOra Whole.Ask.isOra) enc q d h →
      A'.Usual mark (fun x => code (x.Reply Call.Reply)) q d h
end Rime.BoundSessions.Wide
