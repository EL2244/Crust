import Rime.BoundSessions.Proof.Agreement.KeyPairGive
import Rime.BoundSessions.Proof.KeyGeneration.PairList
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Asks Box' atop begin box_atop leaves_mono leaves_serve leaves_via serve_bind')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.law answer hash keep route serve)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.Keygen.NP (Fin' Move Sent asks_move initial listing)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.BoundSessions.Keygen.NP (act_sent answer_leaves hostBy hostBy_eq hostBy_via list_fst list_side pre pre_ends pre_eqv sendBy send_or side through)
end Rime.BoundSessions.Agreement.Keygen.NP
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {Q' Z' : Type} {R' : Q' → Type} {V' : Z' → Type} {C' : PieceSet G} {ld : Party G} {lv : ℕ}
variable (e : (y : Q') → Prog Z' V' (R' y))
theorem list_atop (ν' : (z : Z') → PMF (V' z)) (ok : List Q' → Prop) (κ : Move (Below T) (Two R' (Below T))) (fin : Fin' G (Two R' (Below T)))
    (J : Sent G → List Q' → Prop) (good : Sent G → Q' → Prop) (nil : J (fun _ _ => none) []) (jok : ∀ σ l, J σ l → ok l)
    (cons : ∀ σ y l, good σ y → J σ l → J σ (y :: l))
    (asks : ∀ (s : Box' T) x, (∀ a j v y, x ≠ .send a j v y) → Asks (fun z => ∀ y, (κ z).1 = .inl y → good s.sent y) (answer C' ld lv x s))
    (keep : ∀ c : Cell G, (c matches .kem _ | .enc .. | .deal ..) → κ.route (.inr c) = side (.inr c))
    (hash : ∀ y, κ.route (.inl (.f y)) = side (.inl (.f y)))
    (sends : ∀ σ a j v ct y l, σ a j = none → J σ l → Leaves (fun r => J (update σ a (update (σ a) j (some (ct, 0, v)))) r.2)
      ((fin a j v ct y).serve (Hop.under (Below T) (listing e)) l)) (c : Event) (B : Caller T) :
    (Hop.box ν' [] (listing e) ok).chance ((atop (laws Ora.law Cell.law) (unif _) (initial T) (hostBy C' ld κ.route lv fin)
      fun a s => (ending T c a s).via κ.route).run B) = (Game.on (laws (laws Ora.law Cell.law) ν') (begin (unif _) (initial T))
      (hostBy C' ld (fun z => (κ.route z).via (through e)) lv fun a j v ct y => (fin a j v ct y).via (through e))
      fun a s => (ending T c a s).via fun z => call (Sum.inl z)).chance B := by
  refine box_atop (H := listing e) (init := initial T) (fun s l => J s.sent l) _ _ (fun _ => by exact nil) (fun x s l j => ⟨(list_fst e _ l).trans (hostBy_via κ.route fin (through e) x), ?_⟩) (fun a s l j => ?_) B
  · rcases send_or x with h | ⟨a, b, v, y, rfl⟩
    · rw [hostBy_eq x h]
      refine leaves_mono (leaves_serve (c := fun z => ∀ y, z = .inl y → good s.sent y) (K := J s.sent) (P := fun r => r.2.sent = s.sent) ?_
        (asks_move κ (asks s x h)) (leaves_via _ (answer_leaves C' ld lv s (P := fun s' => s'.sent = s.sent) x (act_sent C' ld lv s x h) rfl rfl))
        l j) fun r hr => by rw [hr.1]; exact hr.2
      rintro (y | z) t g k
      · exact leaves_via _ (leaves_map _ fun _ => cons _ _ _ (g y rfl) k)
      · exact fun _ => k
    · show Leaves _ ((sendBy C' ld κ.route fin s a b v y).serve _ l); unfold sendBy; split; · exact j
      rw [show (pre C' ld s a b y).run.via κ.route = _ from pre_eqv keep .., serve_bind', list_side, bind_map_left]
      refine leaves_bind (leaves_via _ (pre_ends a b y)) fun o ho => ?_
      cases o with
      | none => exact j
      | some w =>
        show Leaves _ (Prog.serve _ (fin a b v w.1 w.2 >>= _) l); rw [serve_bind']
        exact leaves_bind (sends _ a b v w.1 w.2 l (ho w rfl) j) fun r hr => hr
  · rw [ending_via hash, list_side]
    exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => jok _ _ j⟩
end Rime.BoundSessions.Agreement.Keygen.NP
