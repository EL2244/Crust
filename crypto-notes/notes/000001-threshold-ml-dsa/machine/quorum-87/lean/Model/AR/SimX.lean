import Model.AR.SimR
import Model.AL.Game
/-! The simulator of the sealed layer, with adaptive corruption. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.AX
open MM.Share (groups)
variable {K : Kem1}

abbrev Shown := List ((Nat × Id) × Om) × List (Party × Vec)
inductive SQA (K : Kem1) | q (x : SQ K) | cor (p : Party)
inductive SAA (K : Kem1) | a (x : SA K) | opened (o : Shown)
abbrev PX (K : Kem1) (α : Type) := Prog (SQA K) (SAA K) α
def liftS {α : Type} : Prog (SQ K) (SA K) α → PX K α
  | .ret x => .ret x
  | .ask q k => .ask (.q q) fun a => match a with | .a y => liftS (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftS (k b)
/-- An answer with the part that fills its group from the table ω. -/
def fillO : Sl → Om → Big → Big
  | .p k l a b, ω, z => (z.1, fun n => ω.1 (k, l, a, b, n), z.2.2)
  | .q k l a b, ω, z => (z.1, z.2.1, fun n => ω.2.1 (k, l, a, b, n), z.2.2.2)
  | .b i c, ω, z => (z.1, z.2.1, z.2.2.1, fun n => ω.2.2 (i, c, n))
def Sl.ends : Sl → List Id | .p _ _ u v => [u, v] | .q _ _ u v => [u, v] | .b i _ => [i]
/-- The entries that a look-up finds. -/
noncomputable def firsts {Z : Type} (l : Table (KN K) Z) : Table (KN K) Z := l.filterMap fun e => (look l e.1).map (e.1, ·)

section
variable (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat)
/-- The store below the labels. -/
noncomputable def locX (x : SB K) : AK.BQX K → Prog (SQ K) (SA K) (AK.BAX K × SB K)
  | .q y => (locImpl cd nk cm [] x y).map fun r => (.a r.1, r.2)
  | q => .coin (kx (boxI cd true) nk cm x q) .ret
noncomputable def onX (T : AK.LSt K → AK.XP K (AK.BAA K × AK.LSt K)) : M K (AK.BAA K) := fun x =>
  ((T x.2.L).via (locX cd nk cm) x).map fun r => (r.1.1, setL r.2 r.1.2)
/-- A call of the oracle by the adversary. -/
noncomputable def sAdv (c : Call K) : M K Big :=
  (onX cd nk cm (AK.boxL · (.adv c))).bind fun a => match a with | .adv b _ => .ret b | _ => .fail

/-- The planned answers that the corruption of p reveals, with the run and the place that reveal them. -/
noncomputable def plansOf (σ : Sh K) (b : ISt K) (p : Party) : List ((Nat × Id) × GK K × Sl) :=
  (σ.two.flatMap fun Q => let rid := Q.rid.getD fun _ => 0
    (planS U σ.alts b Q rid ++ (look σ.blk (rid, Q.i)).getD []).filterMap fun e =>
      (e.2.ends.find? fun j => partyAt Q.hd j = p).map fun j => ((σ.num rid, j), e)) ++
  (firsts σ.recs).flatMap fun r => if r.2.P.p = p ∧ r.2.seed ≠ none ∧ (look σ.msgs r.1).isSome then
    (planB b r.2).map fun e => ((σ.num r.2.rid, r.2.P.i), e) else []
noncomputable def teachO (σ : Sh K) (o : Shown) (l : List ((Nat × Id) × GK K × Sl)) : M K Unit :=
  (eachM (fun e : (Nat × Id) × GK K × Sl => match look σ.rest e.2.1 with
    | some z => learn e.2.1 (fillO e.2.2 ((look o.1 e.1).getD zeroOm) z) | none => .fail) l).bind fun _ => .ret ()
/-- The share that P has loaded. -/
noncomputable def shareOf (σ : Sh K) (o : Shown) (P : RProc K) : Vec :=
  if P.hd.kind ≠ .keygen ∧ P.i ∈ (U.par P.hd).S then (look o.2 (holderOf cap σ P.p P.name)).getD .nil else .nil
/-- The entries of the message of the record ρ, from the view v and the share sh. -/
noncomputable def msgOf (ρ : Rec K) (v : View) (sh : Vec) : Msg :=
  let P := ρ.P; let R := alone (U.par P.hd) P.i; let tr := P.t.tr P.i; let o := R.out v P.i tr; let fm := form E o sh.sec; let a := P.at U
  let sy := fun (w : Vec) j => if j = P.i then syms a.f w P.i else (ρ.x.getD .nil).prv.sym j
  match P.cs, ρ.x with
  | none, _ => { R.send v sh P.i tr with seeds := [] }
  | some _, none => {}
  | some cs, some _ =>
    let tz := fm (.tz (rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p) (cs.getD 22 .nil).sum); let te := fm (.tee (tieOf (cs.getD 23 .nil).word))
    let ld := fm (.load (rhoAt P.hd.kh) P.hd.K)
    if P.hd.kind = .batch then
      { ent := if cs.length = R.k + 7 then ld else valV a.G (sy ld) (groups a.f 3840, groups a.f (2048 * P.hd.K)) }
    else if cs.length = 22 then { sum := R.conv v P.i o }
    else { ent := if cs.length = 23 then fm .seed else if cs.length = 24 then tz else ⟨te.p, (valV a.G (sy tz) (0, groups a.f 2048)).q ++ te.q⟩ }
/-- The blocks that this message reads. -/
def blocksOf (b : ISt K) (ρ : Rec K) : List (GK K × Sl) :=
  if ρ.seed ≠ none then planB b ρ else if ρ.P.cs = none then planD b ρ.P ρ.rid else []
noncomputable def viewOf (b : ISt K) (P : RProc K) (rid : Y) (l : List (GK K × Sl)) : M K View :=
  (readS b rid (fcalls (U.par P.hd) P.i P.pk P.rk)).bind fun kn => (eachM (fun e => look' e.1) l).bind fun bs =>
    .ret (view (alone (U.par P.hd) P.i).C (omOf bs) P.i ⟨fun _ => true, kn, .nil⟩)
/-- The message under a waiting sum of the corrupted party. -/
noncomputable def trueMsg (σ : Sh K) (o : Shown) (ρ : Rec K) : M K Inner := .get fun b =>
  (viewOf U b ρ.P ρ.rid (blocksOf b ρ)).bind fun v => let m := msgOf U E ρ v (shareOf U cap σ o ρ.P)
    (sTags U ρ.P ρ.P.th ρ.tl m.ent).bind fun tg => .ret (m, tg.1)
noncomputable def truePsi (ρ : PRec K) : M K Inner := .get fun b => (viewOf U b ρ.P ρ.κ.1 []).bind fun v =>
  let y := form E ((alone (U.par ρ.P.hd) ρ.P.i).out v ρ.P.i (ρ.P.t.tr ρ.P.i)) Vec.nil.sec (.psi ρ.κ.2.2.1 (ρ.κ.2.2.2.drop 32))
  (sTags U ρ.P ρ.th (toG U ρ.P .wListed) y).bind fun tg => .ret ({ ent := y }, tg.1)
/-- All waiting sums of p get their true messages; those of rounds are returned. -/
noncomputable def ownAll (σ : Sh K) (o : Shown) (p : Party) : M K (List (KN K × Inner)) := .get fun b =>
  (eachM (fun r : KN K × PRec K => (truePsi U E r.2).bind (patch r.1))
    ((firsts σ.precs).filter fun r => r.2.P.p = p ∧ b.bytes r.1 = none)).bind fun _ =>
  eachM (fun r : KN K × Rec K => (trueMsg U cap E σ o r.2).bind fun m => (patch r.1 m).bind fun _ => .ret (r.1, m))
    ((firsts σ.recs).filter fun r => r.2.P.p = p ∧ look σ.msgs r.1 = none)
def Left (σ : Sh K) (p : Party) (e : Y × Id) : Prop := ∃ Q ∈ σ.two, Q.rid = some e.1 ∧ Q.i = e.2 ∧ Q.p = p
/-- The state without the places of p; U holds the new sets. -/
noncomputable def purge (σ : Sh K) (b : ISt K) (p : Party) (ms : List (KN K × Inner)) : Sh K :=
  { σ with
    two := σ.two.filter (·.p ≠ p), hs := σ.hs.filter (¬ Left σ p ·.1), fin := σ.fin.filter (¬ Left σ p ·)
    marked := σ.marked.filter (¬ Left σ p ·), blk := σ.blk.filter (¬ Left σ p ·.1), msgs := ms ++ σ.msgs
    alts := σ.alts.map fun e => if ∃ Q ∈ σ.two, Q.p ≠ p ∧ Q.rid = some e.1 ∧ ∃ j ∈ keyPlaces (U.par Q.hd) Q.i,
      (U.par Q.hd).C j = false ∧ e.2 = b.name (Q.pk j) then e else (e.1, .val [])
    line := σ.line.filter fun u => ∃ r ∈ firsts σ.recs, (look σ.msgs r.1).isSome ∧ r.2.x ≠ none ∧
      r.2.rid = u.1.1 ∧ r.2.P.round = u.1.2 ∧ ¬ Cor U r.2.P.p }
/-- The tags that have turned hot; before each, the sum of an honest place that it opens. -/
noncomputable def sends (L : AK.LSt K) : List AK.Await → Sh K → M K (Sh K)
  | [], σ => .ret σ
  | e :: l, σ => .get fun b =>
    M.bind (if e.l.all fun y => !L.shut y.2 then .ret σ else match dueAt b (b.name e.x.2, .vtag e.x.1 e.i e.th e.w) with
      | [] => .ret σ
      | [n] => before U cap σ e.w n
      | _ => .fail) fun σ => (loc cd nk cm σ (getBig e.call)).bind fun _ => sends L l σ
/-- What the ideal game has shown is entered. -/
noncomputable def sCut (σ : Sh K) (o : Shown) (p : Party) : M K (Sh K) := .get fun b =>
  (teachO σ o (plansOf U σ b p)).bind fun _ => (ownAll U cap E σ o p).bind fun ms => .ret (purge (U.add p) σ b p ms)
/-- The corruption of a party with a key; t bounds the tags that may still be sent. -/
noncomputable def sCorruption (σ : Sh K) (o : Shown) (p : Party) (t : Nat) : M K (AK.BAA K × Sh K × Nat) :=
  (sCut U cap E σ o p).bind fun σ => (onX cd nk cm (AK.corruption0 · p)).bind fun a x =>
    if t < x.2.L.due.length then Prog.fail else
    ((sends cd (U.add p) cap nk cm x.2.L x.2.L.due σ).bind fun σ y => .ret ((a, σ, t - x.2.L.due.length), setL y x.2.L.sent)) x
end

structure ZS (K : Kem1) where
  U : Setup
  met : List Party := []
  gone : List Party := []
  σ : Sh K := {}
  x : SB K := ({}, {})
  t : Nat := 0
noncomputable def sstepA (cd : Codec) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (z : ZS K) (q : RCmdA K) :
    PX K (RAnsA K × ZS K) :=
  let go := fun (U : Setup) (y : RCmd K) (l : List Party) => (liftS (sctrl cd U cap E np nk cm named z.σ y z.x)).map fun r =>
    (RAnsA.a r.1.1, { z with σ := r.1.2, x := r.2, met := l ++ z.met, t := z.t + 255 * y.isMsg })
  let no : PX K (RAnsA K × ZS K) := .ret (.a .quiet, z)
  let U0 := z.U.less z.gone
  match q with
  | .c y => if ∃ p, partySlot z.σ.w y = some p ∧ Cor z.U p then no else match y with
    | .ro c => (liftS (sAdv cd nk cm c z.x)).map fun r => (.a (.big r.1), { z with x := r.2 })
    | .ek p => go z.U (.ek p) [p]
    | .setEk p e => if Cor U0 p then go z.U (.setEk p e) [] else no
    | .task p hd name per seed => if Keyed U0 z.met p hd then go U0 (.task p hd name per seed) [] else no
    | y => go z.U y []
  | .corrupt p => if ¬ z.U.Can p then
      .ret (.a .quiet, { z with gone := if p ∈ z.gone ∧ Unread z.σ.w p.1 then z.gone.filter (· ≠ p) else z.gone }) else .ask (.cor p) fun a => match a with
    | .opened o =>
      if p ∈ z.met then (liftS (sCorruption cd z.U cap E nk cm z.σ o p z.t z.x)).bind fun r => match r.1.1 with
        | .opened e d y => .ret (.opened (some (e, d, y)), { z with U := z.U.add p, gone := p :: z.gone, σ := r.1.2.1, x := r.2, t := r.1.2.2 })
        | _ => Prog.fail
      else (liftS (sCut z.U cap E z.σ o p z.x)).map fun r => (.opened none, { z with U := z.U.add p, σ := r.1, x := r.2 })
    | _ => Prog.fail

def liftC {α : Type} : Prog Cmd Ans α → Prog AL.CmdA AL.AnsA α
  | .ret x => .ret x
  | .ask q k => .ask (.c q) fun a => match a with | .a y => liftC (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftC (k b)
noncomputable def implSA (cap : Caps) (g : Table (GK K) Big × List (GK K)) :
    SQA K → Prog AL.CmdA AL.AnsA (SAA K × (Table (GK K) Big × List (GK K)))
  | .q x => (liftC (implS g x)).map fun r => (.a r.1, r.2)
  | .cor p => .ask (.corrupt (· / (cap.run + 1) = p.1) p.2) fun a => match a with | .opened l d => .ret (.opened (l, d), g) | _ => Prog.fail
noncomputable def simRun (K : Kem1) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α : Type} (A : RAdvA K α)
    (E : Env) : PX K (α × ZS K) := (A E).via (sstepA cd cap E np nk cm named) { U := U }
/-- The output may read the last state. -/
noncomputable def simBy (K : Kem1) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α β : Type} (φ : α → Sh K → β)
    (A : RAdvA K α) : AL.AdvA β := fun E => ((simRun K cd U cap np nk cm named A E).via (implSA cap) ([], [])).map fun r => φ r.1.1 r.1.2.σ
/-- **The adversary against the game over ideal channels.** -/
noncomputable def simR (K : Kem1) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α : Type} (A : RAdvA K α) :
    AL.AdvA α := simBy K cd U cap np nk cm named (fun o _ => o) A

end E2E.AR
