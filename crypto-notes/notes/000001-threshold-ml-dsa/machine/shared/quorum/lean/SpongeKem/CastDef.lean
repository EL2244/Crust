import Model.AX.Game
/-! Calls, answers and programs over K as such over the other KEM. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
/-- Other functions on the types of K. -/
structure Alt (K : Kem1) where
  gen : Dist (K.EK × K.DK)
  enc : K.EK → Ky → K.CT × Ky
  dec : K.DK → K.CT → Ky
noncomputable abbrev Alt.kem {K : Kem1} (Z : Alt K) : Kem1 :=
  { EK := K.EK, DK := K.DK, CT := K.CT, gen := Z.gen, ok := K.ok, enc e := (unifT Ky).map (Z.enc e), dec := Z.dec, encI := Z.enc, enc_eq _ := rfl }
variable {K : Kem1} (Z : Alt K)

def tK : KCall K → KCall Z.kem
  | .pair i j cx lo hi => .pair i j cx lo hi | .run a b c => .run a b c | .echo a b c d e => .echo a b c d e | .late a b c d => .late a b c d
  | .strm a b c d => .strm a b c d | .rkHash a b c => .rkHash a b c | .seedHash a b c => .seedHash a b c | .dither a b c d => .dither a b c d
  | .wide => .wide | .vtag a b c d => .vtag a b c d | .stream a b c => .stream a b c | .thash a b c => .thash a b c | .rcpt a b => .rcpt a b
  | .draw a b c d => .draw a b c d | .nonce a b => .nonce a b | .sv a b => .sv a b | .coins a b c d => .coins a b c d | .seed a b c => .seed a b c
def tC : Call K → Call Z.kem | .pub c => .pub c | .key k c => .key k (tK Z c)
def tCmd : RCmd K → RCmd Z.kem
  | .hash x => .hash x | .ro c => .ro (tC Z c) | .ek p => .ek p | .setEk p e => .setEk p e | .okRun p a => .okRun p a | .approve p a => .approve p a
  | .withdraw p a => .withdraw p a | .task a b c d e => .task a b c d e | .first a b c d => .first a b c d | .reply a b c d => .reply a b c d
  | .handed a b => .handed a b | .fin h => .fin h | .request a b c d => .request a b c d | .unseal a b c => .unseal a b c
  | .phase a b c d e => .phase a b c d e | .check a b c d => .check a b c d | .free a b c d e => .free a b c d e | .hear a b c => .hear a b c
  | .drop h => .drop h | .copy h => .copy h
def bAns : RAns Z.kem → RAns K
  | .quiet => .quiet | .y y => .y y | .big b => .big b | .ek e => .ek e | .hello a b => .hello a b | .msg a b c => .msg a b c
  | .sealed a b c => .sealed a b c | .complaint j => .complaint j | .report a b c d => .report a b c d | .said l => .said l | .cut => .cut
def bAnsA : RAnsA Z.kem → RAnsA K
  | .a y => .a (bAns Z y) | .opened o => .opened o
def tS {α : Type} : Prog (RCmd K) (RAns K) α → Prog (RCmd Z.kem) (RAns Z.kem) α
  | .ret x => .ret x
  | .ask q k => .ask (tCmd Z q) fun a => tS (k (bAns Z a))
  | .coin d k => .coin d fun b => tS (k b)
def tR {α : Type} : Prog (RCmdA K) (RAnsA K) α → Prog (RCmdA Z.kem) (RAnsA Z.kem) α
  | .ret x => .ret x
  | .ask q k => .ask (match q with | .c x => .c (tCmd Z x) | .corrupt p => .corrupt p) fun a => tR (k (bAnsA Z a))
  | .coin d k => .coin d fun b => tR (k b)

end E2E.AO
