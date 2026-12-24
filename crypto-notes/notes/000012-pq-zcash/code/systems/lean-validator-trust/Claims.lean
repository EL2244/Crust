import ChainFile
import Validator.ValidatorParts.More
/-! claims CHAIN OPENINGS: the notes, accounts and plans of the statement (Spec.lean) on a chain, against the wallets' own. -/
open ByteValidator hiding IO
open Native Lean
instance (o : Note) : Decidable o.Fits := by unfold Note.Fits; infer_instance
instance (q : Plan) : Decidable q.Fits := by unfold Plan.Fits; infer_instance
instance (c : Cfg) (x : Form) (i : Nat) (o : Note) : Decidable (x.Shows c i o) := by unfold Form.Shows; infer_instance
def str (j : Json) (i : Nat) : Str := unhex (((j.getArrVal? i).bind (·.getStr?)).toOption.getD "")
def nat (j : Json) (i : Nat) : Nat := ((j.getArrVal? i).bind (·.getNat?)).toOption.getD 0
def arr (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def main (a : List String) : IO UInt32 := do
  let f ← readChain (a.headD ""); let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (a.getD 1 ""))); let field := fun n => arr (j.getObjValD n)
  let z := f.brs.map fun b => Br.mk b.t0 b.bd (b.rules.getD 6 0) (b.rules.getD 8 0); let r := fun i => (f.brs.head?.map (·.rules.getD i 0)).getD 0
  let c : Cfg := ⟨f.pid, r 0, r 1, r 2, r 3, z.headD ⟨0, [], 0, 0⟩, z.tail⟩
  let some ch := parse c (f.blocks.toList.map (unpack ·.1)) | throw (.userError "the chain does not parse")
  let accts := (field "accts").toArray.map fun x => let k := (arr ((x.getArrVal? 3).toOption.getD .null)).toArray
    (Acct.mk (nat x 0) (str x 1) (zero 32) fun p => if h : p < k.size then .key (str k[p] 0) (str k[p] 1) else .pad, str x 2)
  let named := accts.countP fun x => H x.1.po == x.2
  IO.println s!"blocks {ch.len}, transactions {ch.forms.length}, branches {z.length}; accounts {accts.size}, with the wallet's digest {named}"
  let notes := (field "notes").map fun x => let u := nat x 0
    (u, Note.mk (H ({(accts.getD u ⟨⟨0, [], [], fun _ => .pad⟩, []⟩).1 with bl := str x 1} : Acct).akc) (str x 2) (str x 3) (str x 5) (nat x 6) (nat x 4))
  -- Live, with born and file computed once for each height and epoch
  let born := (Array.range ch.len).map (ch.born c); let files := (Array.range 1024).map fun e => if e ≤ c.era ch.len then ch.file c e else []
  let live := fun (o : Note) => let y := o.cm c; (List.range ch.len).any fun t => y ∈ born[t]! && (List.range 1024).all fun e => e < c.era t || files[e]!.isEmpty || o.nf c e ∉ files[e]!
  let lv := notes.filter (live ·.2); let total := (lv.map (·.2.v)).sum
  let fit := notes.countP fun o => decide o.2.Fits; let made := notes.countP fun o => born.any (o.2.cm c ∈ ·)
  let pool := decide ((total : Int) = ch.pool c); let balance := total == (j.getObjValD "balance").getNat?.toOption.getD 0
  IO.println s!"notes {notes.length}, fit {fit}, born {made}, live {lv.length}; live sum = pool {pool}, = wallets' balance {balance}"
  -- which action shows which note
  let names : Std.HashMap Str (Nat × Note) := notes.foldl (fun m o => (List.range (c.era ch.len + 2)).foldl (fun m e => m.insert (o.2.nf c e) o) m) ∅
  let shown := ch.txs.flatMap fun x => (List.range x.1.n).filterMap fun i => (x.1.nf[i]?.bind (names[·]?)).map (x, i, ·)
  let pressed := (field "pressed").map fun x => (str x 0, str x 1)
  let enough := shown.countP fun (x, _, u, _) => let A := (accts.getD u ⟨⟨0, [], [], fun _ => .pad⟩, []⟩).1
    A.t ≤ (List.range 16).countP fun p => match A.pl p with | .key Y _ => (Y, x.2.m) ∈ pressed | _ => false
  let shows := shown.countP fun (x, i, _, o) => decide (x.1.Shows c i o)
  IO.println s!"spends {shown.length} = notes less live {shown.length + lv.length == notes.length}, Shows {shows}, approved by t keys {enough}"
  let plans := (field "plans").map fun x => (str x 0, Plan.mk (str x 1) (str x 2) (str x 3) (str x 4) (str x 5) (str x 6) (nat x 7) (nat x 8) (nat x 9) (nat x 10) (nat x 11))
  let kept := plans.countP fun (m, q) => ch.txs.any fun x => x.2.m == m && x.1.as[q.g]? == some (name (H q.B)) && q.n = x.1.n && q.id = x.2.id && x.1.l ≤ q.lmax &&
    (q.g ≠ 0 || x.1.fee ≤ q.cap && x.1.fee ≤ q.w && x.1.cms[0]? == some ((H (cmc c q.ow ((H (x.1.alc 0)).take 32) 0 (q.w - x.1.fee))).take 62)) &&
    [(0, q.c0), (1, q.c1)].all fun (i, w) => match shown.find? fun s => s.1.2.m == m && s.2.1 == 2 * q.g + i with
      | some s => w == wd (s.2.2.2.cm c) 0
      | none => w == zero 64
  let groups := (ch.forms.map (·.as.length)).sum; let fits := plans.countP fun q => decide q.2.Fits; let distinct := decide (ch.txs.map (·.2.m)).Nodup
  IO.println s!"plans {plans.length} for {groups} groups, fit {fits}, open their word and are kept {kept}; txids distinct {distinct}; purse {ch.purse.isSome}"
  let all := named = accts.size && [fit, made, shown.length + lv.length].all (· = notes.length) && [shows, enough].all (· = shown.length) &&
    [groups, fits, kept].all (· = plans.length) && 0 < shown.length && pool && balance && distinct && ch.purse.isSome
  IO.println s!"all agree: {all}"
  return if all then 0 else 1
