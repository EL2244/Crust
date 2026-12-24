import Rime.Estimates.Repair.Proof.MoveCountFlat
import Rime.Estimates.Repair.Proof.MoveWrapOneDefs
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (serve_via serve_still)
variable {G : Setting} {T : Signer G} [M : Caps] {β : Type}
def mhost (lv : ℕ) (x : Call T) (s : Over G) : Mid T (x.Reply × Over G) := if s.lost then (·, s) <$> refused x else act lv x s
def fFirst (lv : ℕ) (T : Signer G) (c : Win) : Prog (Z3 T) (V3 T) ((Party G → Option G.W.identity.VK) × Over G × Still.State T) :=
  flatFirst lv T c
def fLast (lv : ℕ) (T : Signer G) (c : Win) (a : Forgery G) (st : Over G × Still.State T) : Prog (Z3 T) (V3 T) Bool :=
  flatLast lv T c a st
def over0 (vk : Party G → Option G.W.identity.VK) : Over G := ⟨vk, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩
theorem fFirst_eq (lv : ℕ) (T : Signer G) (c : Win) :
    fFirst lv T c = second (seedFirst T c) >>= fun y => pure (y.1, over0 y.1, y.2) := rfl
theorem fLast_eq (lv : ℕ) (T : Signer G) (c : Win) (a : Forgery G) (st : Over G × Still.State T) :
    fLast lv T c a st = second (seedLast T c (if st.1.lost then { a with ctx := List.replicate 256 0 } else a) st.2) := rfl
theorem flat_f (lv : ℕ) (T : Signer G) (c : Win) : flat lv T c = Game.on law3 (fFirst lv T c) (Law.nest (mhost lv) down) (fLast lv T c) :=
  rfl
def wLayer (T : Signer G) (c : Win) := layerOf law3 ((fFirst 3 T c).via wKeys.route)
  (fun x st => (Law.nest (mhost 3) down x st).via wKeys.route) fun a st => (fLast 3 T c a st).via wKeys.route
theorem late_serve (p : Prog (Z3 T) (V3 T) β) :
    (p.via wKeys.route).serve (Hop.under (V3 T) wLateHost) [] = (·, []) <$> p.via wThree.route := by
  rw [Keygen.serve_via]; exact Keygen.serve_still late_route p
theorem late_chance (tl : Tools) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Keyed.late (mayW (G := G)) (fun _ => unif Dig)).chance ((wLayer T c).run A) = (flat 3 T c).chance A := by
  rw [late_box, wLayer, box_layer (J := fun _ t => t = []) ((fFirst 3 T c).via wThree.route)
    (fun x st => (Law.nest (mhost 3) down x st).via wThree.route) (fun a st => (fLast 3 T c a st).via wThree.route)
    ?_ ?_ ?_ A, flat_f]
  · exact on_relabel tl wThree wBack three_back three_law _ _ _ A
  · rw [late_serve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => rfl⟩
  · rintro x s t rfl; rw [late_serve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => rfl⟩
  · rintro a s t rfl; rw [late_serve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
end Rime.Estimates.Repair.Moves
