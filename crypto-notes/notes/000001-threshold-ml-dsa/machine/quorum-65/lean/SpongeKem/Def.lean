import SpongeJoin.Def
import SpongeEnd.Stmt
import Model.SG.Spent
import Model.AG.Sims
/-! The reductions: inputs of J and PRF go to the table, commands go to the model with ML-KEM over the table. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AX E2E.Fig Fields MM Spec Classical
open Perm (mlkemAt KemAt OpenAt)
noncomputable section
variable (O : Tbl)

/-- H on x; answers on strings of the length of pk are noted. -/
def askT (tr : List Bytes) (x : Bytes) : RC (Y × List Bytes) := (askH x).map fun y => (y, if x.length = 1952 then bytesOf y :: tr else tr)
/-- The two calls for μ. -/
def ahead (tr : List Bytes) (k : Key) (M : Bytes) : RC (List Bytes) := (askT tr k.pk).bind fun a => (askT a.2 (bytesOf a.1 ++ M)).map (·.2)
/-- The noted answers, and party and head of each process. -/
abbrev Notes := List Bytes × List (Party × E2E.Head)
/-- ok: the parties that take calls. -/
def turn (ok : Party → Prop) (s : Notes) : RCmd K → RC (RAns K × Notes)
  | .hash x => if JPt (.shake256, x, 0) ∧ x.take 64 ∉ s.1 then .ret (.y (O (.shake256, x, 0)), s) else (askT s.1 x).map fun a => (.y a.1, a.2, s.2)
  | .request h ms I M => ((s.2[h]?.bind (·.2.kh)).elim (.ret s.1) (ahead s.1 · M)).bind fun tr => .ask (.request h ms I M) fun a => .ret (a, tr, s.2)
  | .task p hd nm per seed => .ask (.task p hd nm per seed) fun a => .ret (a, s.1, match a with | .hello .. => s.2 ++ [(p, hd)] | _ => s.2)
  | .copy h => .ask (.copy h) fun a => .ret (a, s.1, s.2 ++ s.2[h]?.toList.filter (ok ·.1))
  | q => .ask q fun a => .ret (a, s)
def routed (B : RC Out) : RC Out := (B.via (turn O fun _ => True) ([], [])).bind fun r => (ahead r.2.1 r.1.1 r.1.2.1).map fun _ => r.1
def turnA (s : Notes × Setup) : RCmdA K → RCA (RAnsA K × Notes × Setup)
  | .c q => (upA (turn O (¬ Cor s.2 ·) s.1 q)).map fun r => (.a r.1, r.2, s.2)
  | .corrupt p => .ask (.corrupt p) fun a => .ret (a, s.1, match a with | .opened _ => s.2.add p | _ => s.2)
def routedA (U : Setup) (B : RCA Out) : RCA Out :=
  (B.via (turnA O) (([], []), U)).bind fun r => (upA (ahead r.2.1.1 r.1.1 r.1.2.1)).map fun _ => r.1

/-- A KEM on bytes, by its three functions. -/
structure KOps where
  gen : Dist (Bytes × Bytes)
  enc : Bytes → AK.Ky → Bytes × AK.Ky
  dec : Bytes → Bytes → AK.Ky
abbrev KOps.kem (a : KOps) : Kem1 :=
  { EK := Bytes, DK := Bytes, CT := Bytes, gen := a.gen, ok := Kem.checkKey, enc ek := (unifT AK.Ky).map (a.enc ek), dec := a.dec
    encI := a.enc, enc_eq _ := rfl }
abbrev real : KOps := ⟨mlkem.gen, mlkem.encI, mlkem.dec⟩
abbrev tabled : KOps := ⟨(mlkemAt O).gen, (mlkemAt O).encI, (mlkemAt O).dec⟩
section
variable {κ : KOps} (κ' : KOps)
/-- The same calls, commands and answers, at the types of the other KEM. -/
def cK : KCall κ.kem → KCall κ'.kem
  | .pair i j cx lo hi => .pair i j cx lo hi | .run rid lo hi => .run rid lo hi | .echo nm i j th x => .echo nm i j th x
  | .late rid lo hi m => .late rid lo hi m | .strm l a b m => .strm l a b m | .rkHash rid lo hi => .rkHash rid lo hi
  | .seedHash nonce i c => .seedHash nonce i c | .dither rid salt i c => .dither rid salt i c | .wide => .wide
  | .vtag i j th w => .vtag i j th w | .stream th i w => .stream th i w | .thash th j i => .thash th j i | .rcpt x sum => .rcpt x sum
  | .draw kind nw per seed => .draw kind nw per seed | .nonce e per => .nonce e per | .sv e per => .sv e per
  | .coins tk i j e => .coins tk i j e | .seed th i c => .seed th i c
def cCall : E2E.RO.Call κ.kem → E2E.RO.Call κ'.kem | .pub c => .pub c | .key k c => .key k (cK κ' c)
def cCmd : RCmd κ.kem → RCmd κ'.kem
  | .ro c => .ro (cCall κ' c)
  | .hash x => .hash x | .ek p => .ek p | .setEk p e => .setEk p e | .okRun p a => .okRun p a | .approve p a => .approve p a
  | .withdraw p a => .withdraw p a | .task p hd nm per seed => .task p hd nm per seed | .first h ns cts rc => .first h ns cts rc
  | .reply h x sum rc => .reply h x sum rc | .handed h tags => .handed h tags | .fin h => .fin h | .request h ms I M => .request h ms I M
  | .unseal h k tags => .unseal h k tags | .phase h k x sum lk => .phase h k x sum lk | .check h k j ys => .check h k j ys
  | .free h k j bit x => .free h k j bit x | .hear p nm x => .hear p nm x | .drop h => .drop h | .copy h => .copy h
def cAns : RAns κ.kem → RAns κ'.kem
  | .quiet => .quiet | .y y => .y y | .big b => .big b | .ek e => .ek e | .hello n cts => .hello n cts
  | .msg m tags extra => .msg m tags extra | .sealed vt hs c => .sealed vt hs c | .complaint j => .complaint j
  | .report d n k old => .report d n k old | .said l => .said l | .cut => .cut
def cCmdA : RCmdA κ.kem → RCmdA κ'.kem | .c x => .c (cCmd κ' x) | .corrupt p => .corrupt p
def cAnsA : RAnsA κ.kem → RAnsA κ'.kem | .a x => .a (cAns κ' x) | .opened x => .opened x
def cAdv {α : Type} (B : Prog (RCmd κ.kem) (RAns κ.kem) α) : Prog (RCmd κ'.kem) (RAns κ'.kem) α :=
  onto (fun q => .ask (cCmd κ' q) fun a => .ret (cAns κ a)) B
def cAdvA {α : Type} (B : Prog (RCmdA κ.kem) (RAnsA κ.kem) α) : Prog (RCmdA κ'.kem) (RAnsA κ'.kem) α :=
  onto (fun q => .ask (cCmdA κ' q) fun a => .ret (cAnsA κ a)) B
end
def conv {α : Type} (B : RC α) : Prog (RCmd (mlkemAt O)) (RAns (mlkemAt O)) α := cAdv (κ := real) (tabled O) B
def convA {α : Type} (B : RCA α) : Prog (RCmdA (mlkemAt O)) (RAnsA (mlkemAt O)) α := cAdvA (κ := real) (tabled O) B

variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (m : Nat) (W : Num → Com)
/-- The lattice solvers draw the table; the adversary against ML-KEM reads the matrices of ExpandA from it. -/
def reduce (A : Adv XQ) (z : Size) : Perm.Red KemAt :=
  let U := setupOf W; let cap := z.lim.cap; let cap' := (z.per m).lim.cap
  let B := fun E O => conv O (routed O (padR code room W U E O A))
  let F := forger (wide U cap') cap' a1025 false
    (fun E => .coin (tblLaw Orc.padLaw E) fun O => simP (mlkemAt O) codec U cap' z.n z.k z.r false (B · O) E) (forged (Signed (wide U cap')))
  ⟨distOf F, solveOf F, fun O => kemProg codec fun E => rprog U cap z.n false (Borne U) (B · O) (rforged (SG.Spent U z.g)) (envOf O E)⟩
def reduceA (A : AdvA (Cmd XQ) Forgery) (z : Size) : Perm.Red OpenAt :=
  let U := setupOf W; let cap' := (z.per m).cap
  let B := fun E O => convA O (routedA O U (padA code room E O W A))
  let F := AG.koAll2 a1025 cap'.blk cap'.kg (AG.adv2 AG.simB (wide U cap') cap'
    (fun E => .coin (tblLaw Orc.padLaw E) fun O => AG.simP (mlkemAt O) codec U cap' z.n z.k z.r false (B · O) E) (AL.forgedA .one))
  ⟨distOf F, solveOf F, fun O => AK.kemProgA codec (.coin envLaw fun E =>
    ((stopA (B (envOf O E) O)).via (rctrlA z.cap (envOf O E) z.n false) { U := U }).map fun _ => false)⟩
end
end Threshold.Moulin.Ora
