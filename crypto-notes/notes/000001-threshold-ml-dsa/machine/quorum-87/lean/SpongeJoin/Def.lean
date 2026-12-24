import SpongeProg.Refines
import Adaptive.JDef
/-! The reductions of Moulin/JRedDef and Adaptive/JDef, with a table in the place of the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AX Fields MM Spec Classical
noncomputable section

abbrev Tbl := Lang.Oracle
abbrev Out := Key × Bytes × Bytes
/-- The points that the table and E answer. -/
def answerT (E : Env) (pad : Tbl) (p : XQ) : Y ⊕ XQ := if TPt p then .inl (pad p) else Orc.answer id E (fun _ => []) p
/-- The streams of ExpandA for E, planted in a table; the law of such tables; E with its matrices read from O. -/
def plantT (E : Env) (pad : Orc.Pad) (τ : Tbl) : Tbl := fun p => if p.1 = .shake128 then (Orc.known E pad p).getD (τ p) else τ p
def tblLaw (d : Dist Orc.Pad) (E : Env) : Dist Tbl := d.bind fun pad => Perm.tables.map (plantT E pad)
def envOf (O : Tbl) (E : Env) : Env := { E with xa := fun ρ => Pf.matA O (rhoBytes ρ) }
/-- A point of the three hash functions, asked in the model. -/
def askR (E : Env) (pad : Tbl) (p : XQ) : RC Y := (answerT E pad p).elim .ret fun z =>
  match (route z).1 with
  | .h x => .ask (.hash x) fun a => match a with | .y y => .ret y | _ => Prog.fail
  | .ro c => .ask (.ro c) fun a => match a with | .big b => .ret ((route z).2 b) | _ => Prog.fail
  | _ => Prog.fail

variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
section
variable (W : Num → Com) (U : Setup) (E : Env) (pad : Tbl)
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
/-- The forger in the model, for one table. -/
def padR (A : Adv XQ) : RC Out := (A.via (red code room W U E pad) .init).map fun r => forgery r.1 r.2
end
variable (E : Env) (pad : Tbl) (x : Shade)
def redC (c : Cmd XQ) : RCA (Threshold.Ans × Shade) :=
  (upA (red code room x.W0 (setupOf x.W0) E pad x.s c)).map fun r => (r.1, { x with s := r.2, acts := (actOf x.s.w r.2.w c).toList ++ x.acts })
/-- A second corrupt frees a key that no process has read. -/
def redF (p : Id) : RCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade) :=
  if Corruptible x.W p then .ask (.corrupt (party p)) fun a => match a with
    | .opened (some y) => let sec := secretOf y.2.1 y.2.2
      (upA (onto (askR E pad) (redoAll (codeMachine code) p sec (actsOf x.acts p)))).bind fun v =>
        let end' := fun V => .ret (.inr ⟨sec, v.files, v.procs.map (·.store)⟩, ⟨corruption x.W p, V, x.s.shed p, x.acts.filter (·.1 ≠ p)⟩)
        if ∀ P ∈ x.s.w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1 then .ask (.corrupt (party p)) fun _ => end' (corruption x.W0 p) else end' x.W0
    | .opened none => .ret (.inr ⟨[], [], []⟩, ⟨corruption x.W p, corruption x.W0 p, x.s.shed p, x.acts⟩)
    | _ => Prog.fail
  else .ret (.inl (.seen []), x)
def redA : Adaptive (Cmd XQ) → RCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade)
  | .base c => if ∀ p ∈ x.s.w.actor c, Honest x.W p then (redC code room E pad x c).map fun r => (.inl r.1, r.2) else .ret (.inl (.seen []), x)
  | .corrupt p => redF code E pad x p
/-- As padR, under adaptive corruption. -/
def padA (W : Num → Com) (A : AdvA (Cmd XQ) Forgery) : RCA Out :=
  (A.via (redA code room E pad) { W := W, W0 := W }).bind fun r => .ret (forgery r.1 r.2.s)
end
end Threshold.Moulin.Ora
