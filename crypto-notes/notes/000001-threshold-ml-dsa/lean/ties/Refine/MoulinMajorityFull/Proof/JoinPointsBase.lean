import Refine.MoulinMajorityFull.Proof.ClaimBad
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

def auditPts (rid word : Bytes) : List Point := [.inr (.g (label "audit") (encode [rid, word]))]
def arcPt (t : MoulinMajority.Task G) (seat : Party G) (runs keys : Party G → Bytes) (rid : Bytes) (o i j : Party G) (u : Use) (h : Bool) :
    List Point :=
  if u = .online then [.inr (.prf (keys o) (label "pad") (encode ([rid, t.part i, t.part j] ++ [le 8 (modulus h)])))]
  else if o ∈ t.partners seat then
    match StreamId.input (u, h, .ofNat _ (t.number i), .ofNat _ (t.number j)) with
    | some y => [.inr (.g (label y.1) (encode (runs o :: y.2)))]
    | none => []
  else []
def arcPts (t : MoulinMajority.Task G) (seat : Party G) (runs keys : Party G → Bytes) (rid : Bytes) (o i j : Party G) : List Point :=
  uses.flatMap fun u => arcPt t seat runs keys rid o i j u false ++ arcPt t seat runs keys rid o i j u true
def namedPts (t : MoulinMajority.Task G) (seat : Party G) (runs keys : Party G → Bytes) (rid : Bytes) : List Point :=
  ((t.partyList ++ t.receiverList).erase seat).flatMap fun j =>
    arcPts t seat runs keys rid j seat j ++ arcPts t seat runs keys rid j j seat
def ditherPts (seeds : List Bytes) (dither : ℕ → List Bytes) : List Point :=
  seeds.zipIdx.flatMap fun (y, c) => (List.range 8).map fun j => .inr (.g (label "dither") (encode (y :: dither c ++ [le 2 j])))
def widePts (key : Bytes) : List Point :=
  (List.range 4).map fun j => .inr (.g (label "draw") (encode [key, text "wide", le 2 j]))
end Refine.MoulinMajorityFull
