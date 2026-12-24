import Shared.Games.Base.Mean
import MoulinHelped.Adaptive.OnBytes.Witness.Path
/-! # The layers below the wire -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup}

theorem serve_bind_ {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 :=
  Law.serve_bind ..

/-- The vault over the steps. -/
abbrev Mid (G : Setup) := (vault false (Party G → Bytes) Unit).comp (core (G := G) fun (_ : Unit) _ => pure true)
/-- The safe over ML-KEM. -/
abbrev Lows (k : Kit G) := (safe k true).comp (ring k false)
abbrev LZ (k : Kit G) := (Empty ⊕ (Mid G).Z) ⊕ (Lows k).Z
abbrev LV (k : Kit G) := Two (Two Nothing (Mid G).V) (Lows k).V
/-- The answer of these four layers to a call of the wire. -/
def handler (k : Kit G) (q : Vault G) (m : (Mid G).σ × (Lows k).σ) :
    Prog (Empty ⊕ LZ k) (Two Nothing (LV k)) (q.Reply × (Mid G).σ × (Lows k).σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Lows k).inner (Two Nothing (Mid G).V)) (((Mid G).inner Nothing) (.inl q) m.1) m.2

theorem host_serve (k : Kit G) (x : ByteMove G) (s : St k) : (Γ k).host x s =
    (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (Wires.answer k x s.1.1).serve (handler k) (s.1.2, s.2) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Lows k).inner (Two Nothing (Mid G).V))
    ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Mid G).inner Nothing)
      ((Wires.answer k x s.1.1).via fun y => .ask (.inl y) .ret) s.1.2) s.2 = _
  generalize Wires.answer k x s.1.1 = p
  obtain ⟨⟨w, m⟩, l⟩ := s
  dsimp only
  induction p generalizing m l with
  | ret a => rfl
  | draw p f ih =>
    show Prog.draw p _ = Prog.draw p _
    congr 1
    funext b
    exact ih b l m
  | ask q f ih =>
    have e1 : (Prog.ask q f).via (fun y => (Prog.ask (Sum.inl y) Prog.ret : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) _)) =
        Prog.ask (Sum.inl q) fun y => (f y).via fun y => Prog.ask (Sum.inl y) Prog.ret := rfl
    rw [e1]
    have e2 : Prog.serve ((Mid G).inner Nothing) (Prog.ask (Sum.inl q) fun y => (f y).via fun y => Prog.ask (Sum.inl y) Prog.ret) m =
        ((Mid G).inner Nothing (.inl q) m) >>= fun r =>
          Prog.serve ((Mid G).inner Nothing) ((f r.1).via fun y => Prog.ask (Sum.inl y) Prog.ret) r.2 := rfl
    have e3 : Prog.serve (handler k) (Prog.ask q f) (m, l) = handler k q (m, l) >>= fun r => Prog.serve (handler k) (f r.1) r.2 := rfl
    rw [e2, e3]
    simp only [_root_.map_bind, bind_map_left, handler]
    rw [serve_bind_, _root_.map_bind]
    congr 1
    funext a
    exact ih a.1.1 a.2 a.1.2
end MoulinHelped.Adaptive.OnBytes.Witness
