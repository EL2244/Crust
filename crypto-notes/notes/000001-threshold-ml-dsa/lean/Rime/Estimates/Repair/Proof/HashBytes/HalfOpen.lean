import Rime.Estimates.Repair.Proof.HashBytes.HalfSeed
import Rime.Estimates.Repair.Proof.MoveSeedOpenTop
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Seed.AnyEnd
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.Seed.Open
open Rime.Estimates.Repair.Still.Keygen (Cell base)
variable {G : Setting} {T : Signer G}
def openedBy (c : End T) : Game (Party G → Option G.W.identity.VK) (Still.Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law Cell.law) (seedFirst T .weak) openHost fun f u => (c f u.description).via base
variable [M : Caps]
def flat (c : End T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on law3 (second (seedFirst T .weak) >>= fun y =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((moves 0 T).first y.1).serve down y.2)
    (Law.nest (moves 0 T).host down)
    fun a s => ((moves 0 T).last a s.1).serve down s.2 >>= fun r => second ((c r.1 r.2.description).via base)
theorem flat_chance (c : End T) (A : Attacker T) : (flat c).chance A = (openedBy c).chance ((moves 0 T).run A) := by
  rw [openedBy, comp_on]; rfl
theorem last_eq (c : End T) (a : Forgery G) {s : State T} {o : Over G} {u : Still.State T} (t : Tie s o u) :
    (c a s.description).via base3 = ((moves 0 T).last a o).serve down u >>= fun r => second ((c r.1 r.2.description).via base) := by
  rw [last_serve, t.live, if_neg Bool.false_ne_true]
  show _ = second ((c a u.description).via base)
  rw [t.params', second, Keygen.via_via]; rfl
theorem opens_eq (hc : ∀ x, Countable (T.A x)) (c : End T) (A : Attacker T) : (hidden c).chance A = (flat c).chance A := by
  have := countable3 (T := T) hc
  refine le_antisymm
    (on_le law3 (fun _ s (t : Over G × Still.State T) => Tie s t.1 t.2) (fun g F F' h => ?_) (fun g x s t F F' e h => ?_) (fun g a s t e => ?_) A)
    (on_le law3 (fun _ (t : Over G × Still.State T) s => Tie s t.1 t.2) (fun g F F' h => ?_) (fun g x t s F F' e h => ?_) (fun g a t s e => ?_) A)
  · exact avg_joint_le (first_joint .weak g) fun r s o u t => h r s (o, u) t
  · exact avg_joint_le (steps_all x g s t.1 t.2 e) fun r s o u t => h r s (o, u) t
  · exact (congrArg (fixed g · true) (last_eq c a e)).le
  · exact avg_joint_ge (first_joint .weak g) fun r s o u t => h r (o, u) s t
  · exact avg_joint_ge (steps_all x g s t.1 t.2 e) fun r s o u t => h r (o, u) s t
  · exact (congrArg (fixed g · true) (last_eq c a e)).ge
theorem seeds (tl : Tools) {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Still.Keygen.Fit T C' ld w) (c : End T)
    (hn : ∀ f p, Still.Keygen.Cost (c f p) (G.width + 18)) {A : Attacker T} {v : Gains} {N n : ℕ} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) (le : Keygen.calls G w N ≤ n) :
    Keygen.Hop v n ((ended c).chance A) ((openedBy c).chance ((moves 0 T).run A)) (G.n + M.devices) (G.n + M.devices) 256 := by
  have : ∀ x, Countable (Use.Ans G x) := fun x => by rcases x with (_ | _ | _ | _) | ⟨_, _ | _⟩ <;> infer_instance
  have : Nonempty (toKeyed c).σ := ⟨start₀ fun _ => none⟩
  have cardH : Fintype.card (Hand G) = G.n + M.devices := by simp [Hand]
  have o := tl.owns _ _ _ _ _ _ _ _ (toKeyed c) _ (onBelow (· matches .ask ..)) A N hN
  have own := o.2.2 _ n le (o.1 _ _ (keyed_steps fit c hn _))
  have h := tl.keyed Key (Hand G) (Use G) (Use.Ans G) (may G) Use.law (G.n + M.devices) ((toKeyed c).run A)
    (v.under (fun k => max k 1) n) (fun _ => by simp [cardH]) (by
      convert (tl.passes _ _ _ _ _ _ _ _ (toKeyed c) _ _ _ (keyed_profile c)).1 ‹_› A v _ own hv using 1
      funext x; cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [early_eq tl, late_eq tl, opens_eq fit.count, flat_chance] at h
  simp only [card, cardH, Gains.under, max_self, one_mul, zero_add, Nat.cast_add] at h
  simpa [Keygen.Hop, Nat.cast_add] using h
end Rime.Estimates.Repair.Moves.Seed.AnyEnd
