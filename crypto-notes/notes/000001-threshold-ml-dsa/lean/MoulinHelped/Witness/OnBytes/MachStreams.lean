import MoulinHelped.Witness.OnBytes.RunPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common

structure Streams where
  (gs prf : Bytes → Bytes → Stream)
  audit : ∀ y, gs (label "audit") y = 0
  echo : ∀ y, prf (label "echo") y = 0
def side (h : Bool) (a : Twin) : ℕ := if h then a.2.val else a.1.val
def Streams.Serve (S : Streams) (T : Table Tri) (wd : Sit → Vals) : Prop :=
  (∀ (i j : Sit) (rid : Bytes) (h : Bool) (k : Fin (2 ^ 21)), rid.length = 64 →
    (S.prf (label "pad") (encode [rid, le 1 (Tri.point i), le 1 (Tri.point j), le 8 (modulus h)])).draw (modulus h) k =
      side h (T i j .online k)) ∧
  (∀ (i j : Sit) (u : Use) (h : Bool) (name : Bytes) (y : String × List Bytes) (k : Fin (2 ^ 21)),
    StreamId.input (u, h, .ofNat _ (Tri.point i), .ofNat _ (Tri.point j)) = some y →
    (S.gs (label y.1) (encode (name :: y.2))).draw (modulus h) k = side h (T i j u k)) ∧
  ∀ j, ∃ v : Fin 64 → Fin 256, ∀ a b : Bytes, wideOf (fun c => S.gs (label "draw")
    (encode [(S.gs (label "source") (encode [List.ofFn v, a, b])).read 0 64, text "wide", le 2 c])) = wd j

end MoulinHelped.ByteMove.Run
