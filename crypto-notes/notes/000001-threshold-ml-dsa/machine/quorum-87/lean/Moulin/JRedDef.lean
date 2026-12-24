import Moulin.JFaceDef
import Moulin.JPtDef
import Moulin.JEraseDef
/-! The reduction: an adversary against the model that runs the adversary of the game. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
noncomputable section

abbrev RC (α : Type) := Prog (RCmd K) (RAns K) α
def party (p : Id) : Party := (p.1.val, Fin.ofNat 128 p.2)
/-- A point of the three hash functions, asked in the model. -/
def askR (E : Env) (pad : Orc.Pad) (p : XQ) : RC Y := (Orc.answer id E pad p).elim .ret fun z =>
  match (route z).1 with
  | .h x => .ask (.hash x) fun a => match a with | .y y => .ret y | _ => Prog.fail
  | .ro c => .ask (.ro c) fun a => match a with | .big b => .ret ((route z).2 b) | _ => Prog.fail
  | _ => Prog.fail
/-- The commands in order, and the last answer. -/
def give : List (RCmd K) → RC (RAns K)
  | [] => .ret .quiet
  | [c] => .ask c .ret
  | c :: l => .ask c fun _ => give l
/-- The world without secrets (stores: public part and length of the secret part), the number and face of each process in the model, the
number of processes of the model, and the reported keys. -/
structure Shadow where
  w : World (Bytes × Nat)
  ix : List (Option (Nat × Face))
  cnt : Nat
  keys : List Key
def readFile (b : Bytes) : Option File :=
  if h : ∃ x : File, x.key.t.length = 2048 ∧ bytesOf x.name ++ x.key.pk ++ encQ x.key.t = b.take 8800 then some (choose h) else none
def lastPub (l : List (Ev Bytes)) (pub : Bytes) : Bytes := (stored l).getD pub
def grant (t : E2E.Head × Option Y) : RRAp := ⟨t.2, t.1.desc, t.1.newDesc, t.1.kh⟩

variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (E : Env) (pad : Orc.Pad)
/-- The description of the committee that gets the shares. -/
def comDescrAt {σ : Type} (w : World σ) (p : Id) (e : Entry) (other : Num) : Bytes :=
  if e = .leave then comDescrOf W other fun j => (w.ek (other, j)).getD (.replicate 1568 0)
  else comDescrOf W p.1 fun j => (w.ek (p.1, j)).getD (.replicate 1568 0)
def askH (x : Bytes) : RC Y := .ask (.hash x) fun a => match a with | .y y => .ret y | _ => Prog.fail
/-- The task that the start accepts; x is what the game adds to it, and h the hash of the description. -/
def accepted {σ : Type} (w : World σ) (p : Id) (e : Entry) (other : Num) (a b : Nat) (inp coins x : Bytes) (h : Nat) :
    Option (E2E.Head × Option Y) :=
  (taskOf e p.2 p.1 other (W p.1) (W other) (if e = .batch ∨ e = .leave then readFile x else none) inp h).filter fun t =>
    coins.length = 72 ∧ room U t.1 a b ∧ ∀ j ∈ keyPlaces (U.par t.1) (if e = .join then newId (party p).2 else oldId (party p).2),
      keyTaken (keyAt e (fun j => (w.ek (p.1, j)).getD []) (fun j => (w.ek (other, j)).getD []) j)
def red (s : Shadow) : Cmd XQ → RC (Threshold.Ans × Shadow)
  | .xof p => (askR E pad p).map fun y => (.y y, s)
  | .make p => if Honest W p ∧ s.w.ek p = none then .ask (.ek (party p)) fun a => match a with
      | .ek e => (onto (askR E pad) (erased (code .make) [] [] [] 0 0 128 [e.drop 1536, e])).map fun l =>
          (.seen l, { s with w := { s.w with ek := E2E.upd s.w.ek p (some e), secret := E2E.upd s.w.secret p (.replicate 1632 0) } })
      | _ => Prog.fail
    else .ret (.seen [], s)
  | .claim p ek => if ¬ Honest W p ∧ s.w.ek p = none ∧ ek.length = 1568 then
      (give (if p.2 < (W p.1).N then [.setEk (party p) ek.nat] else [])).map fun _ =>
        (.seen [], { s with w := { s.w with ek := E2E.upd s.w.ek p (some ek.nat) } })
    else .ret (.seen [], s)
  | .start p e other a b inp coins => match s.w.ek p, s.w.input W p e other inp.nat with
    | some ek, some x => if Honest W p then (askH (255 :: comDescrAt W s.w p e other)).bind fun y =>
        let c : Call := ⟨e, other, inp.nat, ek ++ x.1, coins.nat⟩
        let t := accepted room W U s.w p e other a b inp.nat coins.nat x.1 (num (bytesOf y))
        let me := if e = .join then newId (party p).2 else oldId (party p).2
        (give (t.toList.flatMap fun t => (if e = .batch then [] else [.okRun (party p) (grant t)]) ++
          [.task (party p) t.1 t.2 (num (coins.nat.drop 64)) (yAt coins.nat 0)])).bind fun ans =>
        (onto (askR E pad) (erased (code e) (.replicate a 0) inp.nat c.msg b (s.w.secret p ++ x.2).length coins.length
          (if t.isSome then shown e ans else []))).map fun l =>
          (.seen l, { s with
            w := { s.w with procs := s.w.procs ++ [⟨p, c, [], [], lastPub l (.replicate a 0), b⟩] }
            ix := s.ix ++ [t.map fun t => (s.cnt, { hd := t.1, name := t.2, i := me, keyed := keyPlaces (U.par t.1) me })]
            cnt := s.cnt + t.toList.length })
      else .ret (.seen [], s)
    | _, _ => .ret (.seen [], s)
  | .call h e inp msg => match s.w.procs[h]? with
    | some P => if e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist] then
        let j := s.ix.getD h none
        let l := j.toList.flatMap fun j => cmds U j.2 (party P.who) j.1 e inp.nat msg.nat
        (give l).bind fun ans =>
        (onto (askR E pad) (erased (code e) P.store.1 inp.nat msg.nat P.store.2 0 0 (shown e ans))).map fun v =>
          (.seen v, { s with
            w := { s.w with
              procs := s.w.procs.set h { P with store := (lastPub v P.store.1, P.store.2) }
              files := (if j.any fun j => writes j.2 e ans then
                [(P.who, ((replies v).headD ([], [])).1.take 8813, List.replicate 31424 0)] else []) ++ s.w.files }
            ix := s.ix.set h (j.map fun j => (j.1, advance U j.2 e inp.nat (l ≠ []) ans))
            keys := (match ans with | .report _ _ k _ => if P.task.e = .keygen then [k] else [] | _ => []) ++ s.keys })
      else .ret (.seen [], s)
    | none => .ret (.seen [], s)
  | .copy h kg => match s.w.procs[h]? with
    | some P => if decide (P.task.e = .keygen) == kg then
        let j := s.ix.getD h none
        (give (j.toList.map fun j => .copy j.1)).map fun _ =>
          (.seen [], { s with w := { s.w with procs := s.w.procs ++ [P] }, ix := s.ix ++ [j.map fun j => (s.cnt, j.2)]
                              cnt := s.cnt + j.toList.length })
      else .ret (.seen [], s)
    | none => .ret (.seen [], s)
  | .hear p inp => match s.w.input W p .batch 0 inp.nat with
    | some x => (give ((hearRead (W p.1) p.2 inp.nat).toList.map (.hear (party p) (yAt inp.nat 0)))).bind fun ans =>
        (onto (askR E pad) (erased (code .hear) [] inp.nat x.1 0 x.2.length 0 (shown .hear ans))).map fun l => (.seen l, s)
    | none => .ret (.seen [], s)
def Shadow.init : Shadow := ⟨start _, [], 0, []⟩
/-- The forgery under a reported key. -/
def forgery (o : Forgery) (s : Shadow) : Key × Bytes × Bytes :=
  ((s.keys.find? fun k => k.pk = o.1.nat).getD ⟨0, []⟩, o.2.1.nat, o.2.2.nat)
def advR (A : Adv XQ) : RAdv K (Key × Bytes × Bytes) := fun E =>
  .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map fun r => forgery r.1 r.2
end
end Threshold.Moulin
