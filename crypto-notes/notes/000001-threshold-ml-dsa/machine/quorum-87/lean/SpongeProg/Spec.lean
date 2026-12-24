import SpongeProg.Kit
/-! first, hello and call of the specification, with ML-KEM over its oracle. -/
namespace Threshold.Moulin.Ora
open E2E E2E.RO Fields MM Classical Spec
noncomputable section
variable [Kit] (o : Ops) (U : Setup)
def first (P : SP) (ns : Place → Y) (cts : Place → Bytes) (rc : List Y) : Res :=
  let R := U.par P.hd; let nl := R.places.map ns
  if ¬ (rc.length = R.places.length ∧ rc[R.places.idxOf P.i]? = some (o.ro (.key [] (.rcpt (.cts (P.cts.map fun x => cts x.1)) []))).y ∧
    ns P.i = P.nonce) then refuse P else
  let rid := pubH o (.rid P.hd P.name nl); let th := pubH o (.first rid nl rc)
  let cx : Nat ⊕ Y := if P.hd.kind = .keygen then .inl P.hd.desc else .inr (pubH o (.task P.hd P.name))
  let new := P.cts.map fun x => (x.1, pairKey o x.2.2 (bytesOf (decK P.dk (cts x.1))) P.i x.1 cx
    (if P.i < x.1 then x.2.1 else cts x.1) (if P.i < x.1 then cts x.1 else x.2.1))
  let pk := fun j => ((new.find? fun x => x.1 = j).map (·.2)).getD (P.pk j)
  let rk := (partners R P.i).map fun j => (j, derive o (pk j) (.run rid (lo P.i j) (hi P.i j)))
  let seeds := (if P.hd.kind = .batch ∧ P.i ∈ R.D then List.range (nPairs R) else []).map fun c => derive o P.sv (.seed th P.i c)
  let hs := seeds.zipIdx.map (fun c => (o.ro (.key c.1 (.seedHash P.nonce P.i c.2))).take 192) ++
    (if P.hd.kind = .batch then rk else []).map fun x => (o.ro (.key x.2 (.rkHash rid (lo P.i x.1) (hi P.i x.1)))).take 192
  let r := (alone R P.i).step P.ω P.t (.join P.i ⟨fun _ => true, fetch o R P.i rid pk rk, P.share⟩)
  match r.1 with
  | .msg m => (.msg m [] hs, { P with pk := pk, rk := rk, seeds := seeds, rid := some rid, rc := rc, th := th, round := 2, t := r.2 }, none)
  | _ => still P
/-- The draw and round 1. eks gives the key of each place, and old the loaded stored share. -/
def hello (p : Party) (hd : Head) (name : Option Y) (per : Nat) (seed : Y) (ek dk hedge : Bytes) (eks : Place → Bytes)
    (old : Option File) : RAns K × SP :=
  let R := U.par hd; let nw := decide (hd.kind = .reshare ∧ p.1 = hd.newDesc); let i := if nw then newId p.2 else oldId p.2
  let dr := derive o hedge (.draw hd.byte nw per seed); let sv := derive o dr (.sv ek per)
  let cts := (keyPlaces R i).map fun j =>
    let x := encI (eks j) (coinsOf (o.ro (.key sv (.coins (hd, name) i j (eks j))))); (j, x.1, bytesOf x.2)
  let nonce := (o.ro (.key dr (.nonce ek per))).y
  (.hello nonce (cts.map fun x => (x.1, x.2.1)), {
    p := p, hd := hd, name := name, i := i, nonce := nonce, dk := dk, cts := cts, sv := sv
    share := if i ∈ R.S then (old.map (·.share)).getD .nil else .nil, pk := (old.map (·.pk)).getD fun _ => [] })
def call (P : SP) (e : Entry) (inp msg : Bytes) : Res :=
  let pl := (U.par P.hd).places; let n := pl.length; let c := P.cts.length
  if P.dead then still P else match e with
  | .first => if P.rid.isSome then still P else if inp.length ≠ 128 * n + 1568 * c then refuse P else
      first o U P (fun j => yAt inp (64 * pl.idxOf j)) (fun j => cut inp (64 * n + 1568 * (P.cts.map (·.1)).idxOf j) 1568)
        (tab n fun k => yAt inp (64 * n + 1568 * c + 64 * k))
  | .step => match (stepPlan U P).bind (·.read inp) with
    | some y => reply o U P y.1 y.2.1 y.2.2
    | none => still P
  | .begin | .assist => match P.rid, P.cs, P.hd.kh with
    | some _, some cs, some k => if inp.length % 2 = 0 ∧ msg ≠ [] then begin o U P cs k (e = .begin) (inp.take 32) (codesOf (inp.drop 32)) msg else still P
    | _, _, _ => still P
  | .phase => match P.rid, P.cs, P.hd.kh, phaseAt P (inp.headD 255) with
    | some rid, some cs, some k, some x => steps o U P rid cs k x.1 x.2 (inp.getD 1 255) (inp.drop 2)
    | _, _, _, _ => still P
  | .free => match phaseAt P (inp.headD 255), valsRead 10 (inp.drop 3) with
    | some y, some x => if inp.getD 2 0 ≤ 1 then free o P y.2 y.1 (inp.getD 1 0) (inp.getD 2 0 = 1) x else still P
    | _, _ => still P
  | .close => match P.rid, P.cs with
    | some rid, none => if inp = [] then close o U P rid else still P
    | _, _ => still P
  | .handed => let G := peers U P.hd P.i P.round
    if inp.length = 64 * G.length then handed o U P fun j => cut inp (64 * G.idxOf j) 64 else still P
  | _ => still P
end
end Threshold.Moulin.Ora
