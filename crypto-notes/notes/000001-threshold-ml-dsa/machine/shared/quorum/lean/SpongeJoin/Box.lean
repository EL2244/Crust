import SpongeJoin.Def
import Adaptive.JRel
/-! The games and the store over the oracle on Pt, with ML-KEM over its oracle. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
noncomputable section

/-- First chunks of SHAKE256. -/
def isHead : Cmd XQ → Nat | .xof (.shake256, _, 0) => 1 | _ => 0
/-- With the points that E and pad answer. -/
def askE (E : Env) (pad : Tbl) (p : XQ) : Prog Pt Big Y := (answerT E pad p).elim .ret askP
/-- The hash functions, read from E, pad and Ω. -/
def oracleOf (Ω : Pt → Big) (E : Env) (pad : Tbl) : Lang.Oracle := fun p =>
  (answerT E pad p).elim id fun z => (route z).2 (Ω (route z).1)
/-- The oracle of ML-KEM: J and the first chunk of PRF from H, the rest from pad. -/
def kor (pad : Tbl) (Ω : Pt → Big) : Tbl := fun p => if JPt p then (Ω (.h p.2.1)).y else pad p
/-- J and the first chunk of PRF from the table j, the rest from pad. -/
def mixJ (pad j : Tbl) : Tbl := fun p => if JPt p then j p else pad p
def Fed (E : Env) (τ : Tbl) : Prop := ∃ pad, Orc.goodPads.Supp pad ∧ plantT E pad τ = τ
def Tuned [Kit] (Ω : Pt → Big) (E : Env) (pad : Tbl) : Prop := Fed E pad ∧ Kit.O = kor pad Ω
section
variable (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Tbl)
def stepP (w : World Lang.Store) : Cmd XQ → Prog Pt Big (Threshold.Ans × World Lang.Store)
  | .make p => if Honest W p ∧ w.ek p = none then .ask (.key (party p)) fun x => .ask (.hedge (party p)) fun y =>
      (onto (askE E pad) ((code .make).events [[], [], [], [], [], bytesOf x.y ++ bytesOf y.y])).map fun l => let o := (replies l).headD ([], [])
        (.seen (l.map (see (codeMachine code))),
          { w with ek := E2E.upd w.ek p (some o.1), secret := E2E.upd w.secret p o.2, flag := w.flag || l.any (·.isFault) || ¬ orderly l })
    else .ret (.seen [], w)
  | q => onto (askE E pad) (step (codeMachine code) W w q)
def gameP (A : Adv XQ) : Prog Pt Big Bool :=
  (A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (won (codeMachine code) W r.2 Orc.strict r.1)
end
def gamePA {C τ α : Type} (G : Over C Lang.Store τ) (code : Entry → Lang.Proc) (W : Num → Com) (t : τ) (E : Env) (pad : Tbl) (A : AdvA C α)
    (fin : α → State Lang.Store τ → Orc Bool) : PP Bool :=
  (A.via (G.adaptive fun W => stepP code W E pad) (W, start _, t)).bind fun r => onto (askE E pad) (fin r.1 r.2)
/-- The end of a forgery under adaptive corruption, with the strict verifier. -/
def strictA (code : Entry → Lang.Proc) (o : Forgery) (s : State Lang.Store Unit) : Orc Bool := won (codeMachine code) s.1 s.2.1 Orc.strict o
/-- A win, or two answers that meet. -/
def hit (r : Bool × BK) : Rat := ind (r.1 || decide (Coll r.2.1.ro))
variable [Kit]
def keysOf (b : Big) : Bytes × Bytes := keyGen (bytesOf b.y)
def keyP {α : Type} (nk : Nat) (s : BK) (p : Party) (f : BK → Bytes × Bytes → PP α) : PP α :=
  match s.2.keys p with
  | some x => f s x
  | none => if nk ≤ s.2.nk then Prog.fail else .ask (.key p) fun b =>
      f (s.1, { s.2 with keys := E2E.upd s.2.keys p (some (keysOf b)), nk := s.2.nk + 1 }) (keysOf b)
def encP' (s : BK) (sv : Nat) (tk : Tk) (i j : Place) (e : Bytes) : PP (BA K × BK) :=
  roP s (.key (s.1.val sv) (.coins tk i j e)) fun s x =>
    .ret (.ct (encI e (coinsOf x)).1 s.1.vals.length, { s.1 with vals := s.1.vals ++ [bytesOf (encI e (coinsOf x)).2] }, s.2)
def boxP (cd : Codec) (nk cm : Nat) (s : BK) : BQ K → PP (BA K × BK)
  | .hash x => .ask (.h x) fun b => .ret (.y b.y, { s.1 with τ := keep s.1.τ x b.y }, s.2)
  | .ro c => roP s c fun s b => .ret (.big b, s)
  | .ek p => keyP nk s p fun s x => .ret (.ek x.1, s)
  | .hedge p => .ask (.hedge p) fun b => giveP ({ s.1 with hedges := keep s.1.hedges p b.y }, s.2) (bytesOf b.y)
  | .derive h c => roP s (.key (s.1.val h) c) fun s x => giveP s (x.take c.len)
  | .enc sv tk i j p => keyP nk s p fun s x =>
      if (look s.1.ro (.key (s.1.val sv) (.coins tk i j x.1))).isSome then encP' s sv tk i j x.1
      else if cm ≤ s.1.cnt p then Prog.fail else encP' ({ s.1 with cnt := E2E.upd s.1.cnt p (s.1.cnt p + 1) }, s.2) sv tk i j x.1
  | .encTo sv tk i j e => encP' s sv tk i j e
  | .dec p ct => keyP nk s p fun s x => giveP s (bytesOf (decK x.2 ct))
  | .pair a b i j cx lo hi => roP s (.key (s.1.val a) (.pair i j cx lo hi)) fun s x =>
      roP s (.key (s.1.val b) (.pair j i cx lo hi)) fun s y => giveP s (xorB (x.take 64) (y.take 64))
  | .eval h c => roP s (.key (s.1.val h) c) fun s x => .ret (.big x, s)
  | .check h c n tag => roP s (.key (s.1.val h) c) fun s x => .ret (.bit (decide (tag = x.take n)), s)
  | .vkey th i w l => tagsP th i w l s fun s tags => giveP s (sumOf tags)
  | .seal sk th i w m hs => roP s (.key (s.1.val sk) (.stream th i w)) fun s z =>
      .ret (.bytes (xorB (cd.plain m (hs.map s.1.val)) (z.take (cd.plain m (hs.map s.1.val)).length)), s)
  | .sum sk b => .ret (.bit (decide (b = s.1.val sk)), s)
  | .mention _ => .ret (.bit true, s)
  | .tell h => .ret (.bytes (s.1.val h), s)
def boxPA (cd : Codec) (nk cm : Nat) (s : BK) : BQA K → PP (BAA K × BK)
  | .q x => (boxP cd nk cm s x).map fun r => (.a r.1, r.2)
  | .adv c => roP s c fun t b => .ret (.adv b s.1.vals.length, { t.1 with vals := t.1.vals ++ [[]] }, t.2)
  | .corruption p => keyP nk s p fun s x => .ask (.hedge p) fun b =>
      .ret (.opened x.1 x.2 (bytesOf b.y), { s.1 with hedges := keep s.1.hedges p b.y }, s.2)
end
end Threshold.Moulin.Ora
