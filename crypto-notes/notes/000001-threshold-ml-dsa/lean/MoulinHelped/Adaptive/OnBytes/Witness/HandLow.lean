import MoulinHelped.Adaptive.OnBytes.Witness.Low
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup}

def oraLift (k : Kit G) {β : Type} (p : Box.X β) : Prog (Empty ⊕ LZ k) (Two Nothing (LV k)) β :=
  p.via fun o => .ask (.inr (.inl (.inr (.inr o)))) .ret

def lowH (k : Kit G) : (y : StepCall G ⊕ SecretCall G) → Stand G × (Lows k).σ →
    Prog (Empty ⊕ LZ k) (Two Nothing (LV k)) (Beneath G y × (Stand G × (Lows k).σ))
  | .inl b, (z, lo) => (fun r => (r.1, (r.2, lo))) <$> oraLift k (b.answer z)
  | .inr x, (z, lo) => (fun r => (r.1.1, r.1.2, r.2)) <$> (right ((Lows k).host x lo) >>= fun r => Prog.ret ((r.1, z), r.2))

theorem hand_vault (k : Kit G) (q : Vault G) (z : Stand G) (lo : (Lows k).σ) :
    handler k q (((), z), lo) = (fun y => (y.1, (((), y.2.1), y.2.2))) <$> (Vault.answer false q).serve (lowH k) (z, lo) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Lows k).inner (Two Nothing (Mid G).V))
    (right ((fun r : (q.Reply × Unit) × Stand G => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (((core (G := G) fun (_ : Unit) _ => pure true)).inner (vault false (Party G → Bytes) Unit).V)
        ((·, ()) <$> (Vault.answer false q).via fun y => .ask (.inl y) .ret) z)) lo = _
  generalize Vault.answer false q = P
  induction P generalizing z lo with
  | ret a => rfl
  | draw d f ih =>
    show Prog.draw d _ = Prog.draw d _
    congr 1
    funext b
    exact ih b z lo
  | ask y f ih =>
    cases y with
    | inl b =>
      show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Lows k).inner (Two Nothing (Mid G).V))
        (right ((fun r : (q.Reply × Unit) × Stand G => (r.1.1, r.1.2, r.2)) <$>
          Prog.bind (right ((b.answer z).via fun y => .ask (.inr y) .ret)) fun r =>
            Prog.serve (((core (G := G) fun (_ : Unit) _ => pure true)).inner (vault false (Party G → Bytes) Unit).V)
              ((·, ()) <$> (f r.1).via fun y => .ask (.inl y) .ret) r.2)) lo =
        (fun y => (y.1, (((), y.2.1), y.2.2))) <$> Prog.bind ((fun r => (r.1, (r.2, lo))) <$> oraLift k (b.answer z))
          (fun r => Prog.serve (lowH k) (f r.1) r.2)
      generalize b.answer z = P
      induction P with
      | ret a => exact ih a.1 a.2 lo
      | draw d g ih' =>
        show Prog.draw d _ = Prog.draw d _
        congr 1
        funext c
        exact ih' c
      | ask o g ih' =>
        show Prog.ask _ _ = Prog.ask _ _
        congr 1
        funext c
        exact ih' c
    | inr x =>
      show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right ((Lows k).host x lo)) (fun r =>
          Prog.serve ((Lows k).inner (Two Nothing (Mid G).V))
            (right ((fun r : (q.Reply × Unit) × Stand G => (r.1.1, r.1.2, r.2)) <$>
              Prog.serve (((core (G := G) fun (_ : Unit) _ => pure true)).inner (vault false (Party G → Bytes) Unit).V)
                ((·, ()) <$> (f r.1).via fun y => .ask (.inl y) .ret) z)) r.2) =
        (fun y => (y.1, (((), y.2.1), y.2.2))) <$> Prog.bind ((fun r => (r.1.1, r.1.2, r.2)) <$>
          Prog.bind (right ((Lows k).host x lo)) (fun r => Prog.ret ((r.1, z), r.2))) (fun r => Prog.serve (lowH k) (f r.1) r.2)
      generalize (Lows k).host x lo = Q
      induction Q with
      | ret a => exact ih a.1 z a.2
      | draw d g ih' =>
        show Prog.draw d _ = Prog.draw d _
        congr 1
        funext c
        exact ih' c
      | ask o g ih' =>
        cases o with
        | inl e => exact e.elim
        | inr zz =>
          show Prog.ask _ _ = Prog.ask _ _
          congr 1
          funext c
          exact ih' c
end MoulinHelped.Adaptive.OnBytes.Witness
