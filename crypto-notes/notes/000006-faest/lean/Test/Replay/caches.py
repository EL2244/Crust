"""Substitutions that build.py makes in its copy of the definitions. Each keeps the values, through a function of Memo.lean
or by computing a value once or faster, or switches a line off if the variable MUTANT names it."""
MEMO = "import Test.Replay.Memo\nimport Test.Potluck.Mutant\nopen Test.Replay\n"
CACHES = {
 "Faest.Spec.GF": [("  if n = 128 then\n", "  if a.val.toNat == 0 || b.val.toNat == 0 then unsafeCast (0 : Nat) else if n = 128 then\n"),
  ("  else slowMul a b", "  else if n = 8 then unsafeCast (loop8 8 a.val.toNat b.val.toNat 0) else slowMul a b"),
  ("def fastMul", "def loop8 : Nat → Nat → Nat → Nat → Nat\n  | 0, _, _, r => r\n"
   "  | f + 1, a, b, r => loop8 f (if a < 128 then 2 * a else 2 * a ^^^ 0x11b) (b / 2) (if b % 2 = 1 then r ^^^ a else r)\nunsafe def fastMul"),
  ("⟨⟨0⟩⟩", "⟨⟨.zero n⟩⟩"), ("⟨⟨1⟩⟩", "⟨⟨if h : 0 < n then .ofNatLT 1 (Nat.one_lt_two_pow (Nat.ne_of_gt h)) else 1⟩⟩"),
  ("def dot {n", "partial def parity (x : Nat) (acc : Bool) : Bool := if x = 0 then acc else parity (x / 2) (acc ^^ x % 2 == 1)\n"
   "def fastDot {n : Nat} (a b : BitVec n) : Bool := parity (a.toNat &&& b.toNat) false\n@[implemented_by fastDot] def dot {n"), ("⟨BitVec.ofNat n ((r.2.toNat <<< 64) ||| r.1.toNat)⟩", "unsafeCast ((r.2.toNat <<< 64) ||| r.1.toNat)")],
 "Rep3.Spec.Listing": [("  | result (n : Name)\n  deriving DecidableEq", "  | result (n : Name)\n  deriving DecidableEq, Hashable")],
 "Rep3.Spec.Check": [
  ("-- only for `GF.inverse`\n", "\n" + MEMO),
  ("| .x t => ps[t]?", "| .x t => (lookback (located loaded) List.toArray ps)[t]?"), ("| .y t => ps[t]?", "| .y t => (lookback (located loaded) List.toArray ps)[t]?"),
  ("| .z t => ps[t]?", "| .z t => (lookback (located loaded) List.toArray ps)[t]?"), ("def Memory.load", "def loaded : USize := global 5\ndef Memory.load"),
  ("  | part (l : Nat)\n", "  | part (l : Nat)\n  deriving BEq, Hashable\n"),
  ("def basis (n i : Nat) (x : K) : K :=", "def basis₀ (n i : Nat) (x : K) : K :="),
  ("/-- `W(x, y)`, as", "structure Known where\n  basis : Nat × Nat × Nat → K\n  weights : List Nat → List K\ndef knowns : USize := global 4\n"
   "def known : Known := lookback (located knowns) (fun p : Plan => ⟨memo% fun (n, i, x) => p.basis₀ n i ⟨.ofNat _ x⟩,\n"
   "  memo% fun w => let w := w.toArray; p.grids.map fun h => p.weightOf (fun i => ⟨.ofNat _ w[i]!⟩) h.weight⟩) p\n"
   "def basis (n i : Nat) (x : K) : K := p.known.basis (n, i, x.val.toNat)\n/-- `W(x, y)`, as"),
  ("(x y : K) : Pairs := p.grids.flatMap fun h =>\n  weighted (p.weightOf w h.weight) <|",
   "(x y : K) : Pairs :=\n  let B := (square (range 8)).map fun (a, b) => (p.basis 8 a x * p.basis 8 b y, a, b)\n"
   "  (p.grids.zip (p.known.weights ((range p.vars).map fun i => (w i).val.toNat))).flatMap fun (h, c) =>\n  weighted c <|"),
  ("combine (p.grids.map fun h => (p.weightOf w h.weight, ", "combine ((p.grids.zip (p.known.weights ((range p.vars).map fun i => (w i).val.toNat))).map fun (h, c) => (c, "),
  ("(square (range 8)).map fun (a, b) => (p.basis 8 a x * p.basis 8 b y, pairAt", "(B.filter fun (_, a, b) => j < (h.relation a b).pairs.length).map fun (c, a, b) => (c, pairAt"),
  ("  | i + 1, l => pairAt uv ((p.fold j).place i l)", "  | i + 1, l => (lookback (located arrays) List.toArray uv).getD ((p.fold j).place i l) (fun _ => 0, fun _ => 0)"),
  ("p.scale (T 0) l * M", "(match (lookback₂ (located scales) (fun p T => ((range p.length).map (p.scale (T 0))).toArray) p T)[l]? with | some c => c | none => p.scale (T 0) l) * M"),
  ("def fold (j : Nat)", "def scales : USize := global 3\ndef arrays : USize := global 0\ndef fold (j : Nat)"),
  ("/-- The claim after `j` folds. -/\ndef claim : Nat → Claim", "def keep (c : Claim) : Claim := ⟨c.uv.map fun q => (recent% q.1, recent% q.2), recent% c.c⟩\ndef claim₀ : Nat → Claim"),
  ("let old := claim j", "let old := keep (claim₀ j)"),
  ("/-- The sum of products that", "structure Boxed where\n  get : Memory\n  boxed : Nat := 0\nstructure Claims where\n  get : Nat → Claim\n  boxed : Nat := 0\ndef claims : USize := global 1\n"
   "def claim (j : Nat) : Claim := (lookback₂ (located claims) (fun p T => Claims.mk (memo% fun j => keep (claim₀ p T j)) 0) p T).get j\n/-- The sum of products that")],
 "Rep3.Spec.Party": [
  ("open List (range)\n", "open List (range)\nopen Test.Replay\n"),
  ("| main | pad | keys\n  deriving DecidableEq", "| main | pad | keys\n  deriving DecidableEq, Hashable"),
  ("op.draw m.i m.own l.used.1", "memo% op.draw m.i m.own l.used.1"), ("op.draw (m.i + 1) m.nxt l.used.2", "memo% op.draw (m.i + 1) m.nxt l.used.2"),
  ("  (op.shows me.i).all fun n => fromNext", '  mutant "tag" || (op.shows me.i).all fun n => fromNext'),
  ("elements [element b 0 + hash", 'elements [(if mutant "pad" then 0 else element b 0) + hash'),
  ("H := h.H + hash", 'H := if mutant "sum" then h.H else h.H + hash'),
  ("(m.hashed v) }", '(if mutant "form" then v else m.hashed v) }'),
  ("      v (2 * p.length) = total (range p.length) fun l => v l * v (p.length + l)",
   '      (mutant "products" || v (2 * p.length) = total (range p.length) fun l => v l * v (p.length + l))'),
  ("if a.length = fromPrev.getD 0 ∧", 'if mutant "length" ∨ a.length = fromPrev.getD 0 ∧'),
  ("cross (m.shamir p &&", 'cross (m.shamir p != mutant "shamir" &&'),
  ("def toPrev : Op → Bits", "def toPrev₀ : Op → Bits"),
  ("def toNext (op : Op) : Bits :=", "def sent : USize := global 2\ndef toPrev (op : Op) : Bits := lookback₂ (located sent) toPrev₀ me op\ndef toNext (op : Op) : Bits :="),
  ("  (me.own.update (me.toPrev op) v op, me.nxt.update fromNext v op)",
   "  let keep (old s : Share) : Share := match op with\n    | .random .. => s\n"
   "    | .layer ps _ =>  -- a layer sets the results of its products only\n"
   "      let new := Std.HashMap.ofList (ps.map fun p => (Wire.result p.name, s.state.val (.result p.name)))\n"
   "      { s with state := ⟨memo% fun x => match new[x]? with | some y => y | none => old.state.val x, memo% s.state.pub⟩ }\n"
   "    | _ => { s with state := ⟨memo% s.state.val, memo% s.state.pub⟩, memory := memo% s.memory, tosses := let m := memo% fun q : Nat × Nat => s.tosses q.1 q.2; fun a b => m (a, b) }\n"
   "  (keep me.own.toShare (me.own.update (me.toPrev op) v op), keep me.nxt.toShare (me.nxt.update fromNext v op))"),
 ],
 "Shamir.Spec.Scheme": [("sum fun p => times (c i p) (x i p)", "sum fun p => if c i p then x i p else 0")],
 "Shamir.Spec.Worlds": [
  ("import Rep3.Spec.Network\n", "import Rep3.Spec.Network\nimport Test.Replay.Memo\n"), ("open List (finRange range)\n", "open List (finRange range)\nopen Test.Replay\n"),
  ("  | .round send wait k, q =>\n", "  | .round send wait k, q =>\n    let sent := Array.ofFn send\n    let waits := Array.ofFn wait\n"
   "    let rest := Array.ofFn fun j : Fin n => if waits[j.val]! then (q j).tail else q j\n    let heads := Array.ofFn fun j : Fin n => if waits[j.val]! then (q j).headD [] else []\n"),
  ("!wait j || !(q j).isEmpty", "!waits[j.val]! || !(q j).isEmpty"),
  ("(k fun j => if wait j then (q j).headD [] else []).run fun j => if wait j then (q j).tail else q j", "(k (heads[·.val]!)).run (rest[·.val]!)"),
  ("(send j).toList ++", "sent[j.val]!.toList ++"),
  ("  | group (Q : BitVec n)\n  deriving DecidableEq", "  | group (Q : BitVec n)\n  deriving DecidableEq, Hashable"),
  ("def cut (ids", "@[noinline] def blockwise (t : StreamId n × Nat → ByteArray) : Streams n := fun s k => (t (s, k / 128))[k % 128]! == 1\ndef cut (ids"),
  ("π i ident input fun s => expand s (seedOf ids fresh i a s) else",
   "\n    let seeds := memo% seedOf ids fresh i a\n"
   "    π i ident input (blockwise (memo% fun (s, b) => let seed := seeds s; ⟨(Array.range 128).map fun k => (expand s seed (128 * b + k)).toUInt8⟩)) else")],
 "Shamir.Spec.Party": [
  ("import Rep3.Spec.Simulator\n", "import Rep3.Spec.Simulator\nimport Test.Potluck.Mutant\n"),
  ("open List (finRange range)\n", "open List (finRange range)\nopen Test.Replay\n"),
  ("  | pad (c : Tag)\n  deriving DecidableEq", "  | pad (c : Tag)\n  deriving DecidableEq, Hashable"),
  ("  | plane (group : Nat) (p : Fin ν)\n  deriving DecidableEq", "  | plane (group : Nat) (p : Fin ν)\n  deriving DecidableEq, Hashable"),
  ("def Layout.elements (L : Layout) (x : Bits) : List K := (range L.count).map (L.element x)",
   "def Layout.elements (L : Layout) (x : Bits) : List K := let a := x.toArray; (range L.count).map fun j => gather .big (L.sums j) (a.getD · false)"),
  ("def ordinary (ps : List Product) : List Product := ps.filter (!·.masked)",
   "def tables : Array USize := (Array.range 16).map fun i => global (30 + i)\n"
   "def ordinary (ps : List Product) : List Product := lookback (located tables[0]!) (·.filter (!·.masked)) ps\n"
   "def index (t : Nat) (ps : List Product) : Std.HashMap Name (Nat × Product) :=\n"
   "  lookback (located tables[t]!) (fun ps => ps.zipIdx.foldl (fun h (p, i) => h.insertIfNew p.name (i, p)) {}) ps\n"
   "def masked (ps : List Product) : List Product := lookback (located tables[1]!) Three.maskedOf ps"),
  ("def quorums : List (BitVec n) := ((range", "def quorums : List (BitVec n) := lookback (located tables[3]!) (fun G : Committee n => ((range"),
  ("(setOf Q).size = n - G.scheme.d\n", "(setOf Q).size = n - G.scheme.d) G\n"),
  ("  gather F origin fun o => (x (r - o.back) o.batch o.output).val.getLsbD o.bit",
   "  let first := (origin 0).headD ⟨0, 0, 0, 0⟩\n  let y := Thunk.mk fun _ => x (r - first.back) first.batch first.output\n"
   "  gather F origin fun o => (if o.back = first.back ∧ o.batch = first.batch ∧ o.output = first.output then y.get\n"
   "    else x (r - o.back) o.batch o.output).val.getLsbD o.bit"),
  ("def read (id : StreamId n) (F : Subfield) (t k p : Nat) : K := gather F (s.supply.place id t k p) (s.streams id)",
   "structure Reader (n : Nat) where\n  get : StreamId n × Nat × Nat × Nat → K\n  boxed : Nat := 0\n"
   "def read (id : StreamId n) (F : Subfield) (t k p : Nat) : K := if F.size < 128 then gather F (s.supply.place id t k p) (s.streams id) else\n"
   "  (lookback (located tables[4]!) (fun s : Source G => Reader.mk (memo% fun (id, t, k, p) => gather .big (s.supply.place id t k p) (s.streams id)) 0) s).get (id, t, k, p)"),
  ("total G.quorums fun Q => (G.scheme.one (setOf Q)).scale (s.read (.group Q) F t 0 0) s.i p",
   "total G.quorums fun Q => if G.scheme.one (setOf Q) s.i p then s.read (.group Q) F t 0 0 else 0"),
  ("def receive (count : Nat) (pool : Pool n G.ν) (inbox : Inbox n G.ν) : Pool n G.ν where", "def receive₀ (count : Nat) (pool : Pool n G.ν) (inbox : Inbox n G.ν) : Pool n G.ν where"),
  ("/-- rᵢ for double sharing number t -/",
   "@[noinline] def look5 (t : Nat × Nat × Fin n × Fin G.ν × Fin G.ν → K) (r b : Nat) (j : Fin n) (k p : Fin G.ν) : K := t (r, b, j, k, p)\n"
   "@[noinline] def look4 (t : Nat × Nat × Fin n × Fin G.ν → K) (r b : Nat) (j : Fin n) (k : Fin G.ν) : K := t (r, b, j, k)\n"
   "def keptPads (count : Nat) (pool : Pool n G.ν) : Pool n G.ν := if count = 0 then pool else\n"
   "  lookback (located tables[5]!) (fun s : Source G => { pool with plus := look4 (memo% fun (r, b, j, k) => s.pads count pool r b j k) }) s\n"
   "def receive (count : Nat) (pool : Pool n G.ν) (inbox : Inbox n G.ν) : Pool n G.ν := if count = 0 then pool else\n"
   "  lookback₂ (located tables[6]!) (fun (s : Source G) inbox =>\n"
   "    ⟨look5 (memo% fun (r, b, j, k, p) => (s.receive₀ count pool inbox).share r b j k p), (s.keptPads count pool).plus⟩) s inbox\n"),
  ("me.additive (me.pads op.batches me.pool)", "me.additive (me.keptPads op.batches me.pool).plus"),
  (":= ps.find? (·.name = m)", ":= (index 2 ps)[m]?.map (·.2)"),
  ("(named (Three.maskedOf ps) m).isNone", "(named (masked ps) m).isNone"),
  ("let masked m := named (Three.maskedOf ps) m", "let (some', all) := (index 2 (masked ps), index 2 ps)\n    let masked m := some'[m]?.map (·.2)"),
  ("heard m := (named ps m).elim 0 w", "heard m := (all[m]?.map (·.2)).elim 0 w"),
  ("  | .settle ps king via => { l with share := fun\n    | .wire (.result m) => (named (ordinary ps) m).elim",
   "  | .settle ps king via => let all := index 2 (ordinary ps); { l with share := fun\n    | .wire (.result m) => (all[m]?.map (·.2)).elim"),
  ("me.zero p.field ((ps.map (·.name)).idxOf p.name)", '(if mutant "zero" then 0 else me.zero p.field (match (index 2 ps)[p.name]? with | some e => e.1 | none => ps.length))'),
  ("(((ordinary ps).map (·.name)).idxOf p.name)", "(match (index 2 (ordinary ps))[p.name]? with | some e => e.1 | none => (ordinary ps).length)"),
  ("  total (range w.count) fun j => monomial s γ (w.mono j) * w.element bits j",
   "  total ((range w.count).zip (w.elements bits)) fun (j, e) => monomial s γ (w.mono j) * e"),
  ("def memory (q : Nat) (ps : List Product) (p : Fin G.ν) : Memory", "def memory₀ (q : Nat) (ps : List Product) (p : Fin G.ν) : Memory"),
  ("/-- rᵢ and rᵢ⁺ in a step -/",
   "structure Kept where\n  memory : Array Memory\n  tosses : Tosses\n"
   "@[noinline] def both (t : Nat × Nat → K) (a b : Nat) : K := t (a, b)\n"
   "def kept (q : Nat) (ps : List Product) : Kept := lookback (located tables[7]!) (fun me : Me G =>\n"
   "  ⟨(finRange G.ν).toArray.map (fun p => let f := me.memory₀ q ps p; (table (emptyFor f) f, f)) |>.map fun (t, f) => (⟨lookup t f, 0⟩ : Plan.Boxed).get,\n"
   "   both (memo% fun (a, b) => me.tosses q a b)⟩) me\n"),
  ("  (sum fun k => Three.inner (p.sum (me.tosses q) s slot) (me.memory q ps k)) +",
   "  (let x := me.kept q ps; let uv := p.sum x.tosses s slot; total x.memory.toList (Three.inner uv)) +"),
  ("(p.revealed (me.tosses q)).map fun f k => f (me.memory q ps k)",
   "let x := me.kept q ps; ((p.revealed x.tosses).map fun f => x.memory.map f).map planes"),
  ("/-- The member's shares of the values that are revealed to j. -/", "@[noinline] def planes (a : Array K) : Share G.ν := fun k => a.getD k.val 0"),
  ("me.share (.pad c) p + combination s w (me.gamma c) fresh (me.share · p)",
   '(if mutant "pad" then 0 else me.share (.pad c) p) + lookback₂ (located tables[8]!) (fun (me : Me G) p => combination s w (me.gamma c) fresh (me.share · p)) me p'),
  ("me.reshareWord q p ps s ((p.slots s).getD k (0, 0))",
   "(lookback (located tables[9]!) (fun me : Me G => ((p.slots s).map (me.reshareWord q p ps s)).toArray) me).getD k (me.reshareWord q p ps s (0, 0))"),
  ("me.reveal op j (me.secrets j op) key", "me.reveal op j (if op matches .give .. then lookback₂ (located tables[10]!) (fun (me : Me G) j => me.secrets j op) me j\n"
   "    else lookback (located tables[11]!) (fun me : Me G => ((me.secrets j op).map Array.ofFn).map planes) me) key"),
  ("fun k => xs.getD (g * G.ν + k) fun _ => 0", "fun k => (lookback (located tables[12]!) List.toArray xs).getD (g * G.ν + k) fun _ => 0"),
  ("(named ps m).elim 0 fun p => if toKings ps via m then king.part p j (me.word op p) else me.word op p",
   "(named ps m).elim 0 fun p =>\n    let w := (lookback (located tables[13]!) (fun me : Me G => Words.mk (memo% fun m => (named ps m).elim 0 (me.word op)) 0) me).get m\n"
   '    if toKings ps via m && !mutant "piece" then king.part p j w else w'),
  ("def content (op", "structure Words where\n  get : Name → K\n  boxed : Nat := 0\ndef content (op"),
  ("/-- The messages of a round by keys, with the member's own. -/",
   "def boxes (op : Op n) (got : Fin n → Msg) : Array (Std.HashMap (Key G.ν) K) := Array.ofFn fun j : Fin n =>\n"
   "  ((G.keys op j me.i).zip ((if j = me.i then me.message op j else got j) ++ (G.keys op j me.i).map fun _ => 0)).foldl (fun h (k, x) => h.insertIfNew k x) {}\n"
   "@[noinline] def unbox (a : Array (Std.HashMap (Key G.ν) K)) : Inbox n G.ν := fun j key => a[j.val]!.getD key 0"),
  ("let inbox := me.inbox op got", "let inbox := Me.unbox (me.boxes op got)"),
  ("def accepts : Bool :=\n  let v := ((G.values me.i op inbox).getD · 0)", "def accepts : Bool :=\n  let vs := (G.values me.i op inbox).toArray\n  let v := (vs.getD · 0)"),
  ("if op.parts then G.scheme.codeword (inbox.group g) else G.scheme.lowDegree (inbox.group g))",
   'if op.parts then mutant "codeword" || G.scheme.codeword (inbox.group g) else mutant "degree" || G.scheme.lowDegree (inbox.group g))'),
  ("| .compare => (finRange n).all fun j", '| .compare => mutant "compare" || (finRange n).all fun j'),
  ("| .certify .. => G.scheme.valid (inbox.group 0)", '| .certify .. => mutant "certify" || G.scheme.valid (inbox.group 0)'),
  ("| .verify _ p .. => v (2 * p.length) =", '| .verify _ p .. => mutant "products" || v (2 * p.length) ='),
  ("if G.wellFormed op m.i got &&", 'if (mutant "length" || G.wellFormed op m.i got) &&'),
  ("  let find (it : Item) := op.draws.zipIdx.find? (·.1.1 = it)",
   "  let draws : Std.HashMap Item ((Item × Subfield) × Nat) := op.draws.zipIdx.foldl (fun h e => h.insertIfNew e.1.1 e) {}\n  let find (it : Item) := draws[it]?"),
  ("def update : Local n G.ν :=\n  let v := ((G.values me.i op inbox).getD · 0)", "def update₀ : Local n G.ν :=\n  let vs := (G.values me.i op inbox).toArray\n  let v := (vs.getD · 0)"),
  ("if (a, b) ∈ bits then", "if given.contains (a, b) then"), ("  | .input bits _ => { l with share := fun", "  | .input bits _ => let given := Std.HashSet.ofList bits; { l with share := fun"),
  ("(items.lookup it).elim it .stock", "from'[it]?.elim it .stock"),
  ("  | .take items =>\n", "  | .take items =>\n    let from' : Std.HashMap Item Nat := items.foldl (fun h e => h.insertIfNew e.1 e.2) {}\n"),
  ("published := l.published ++ u.hashed", 'published := if mutant "publish" then l.published else l.published ++ u.hashed'),
  ("def record (out : Output) : Output :=",
   "@[noinline] def shares (t : Item → Array K) (it : Item) : Share G.ν := fun k => (t it).getD k.val 0\n"
   "@[noinline] def entries (t : Nat → Array K) (g : Nat) : Share G.ν := fun k => (t g).getD k.val 0\n"
   "def update : Local n G.ν :=\n  let l := me.update₀ op inbox\n  match op with\n  | .draw [_] _ | .compare | .gamma .. | .certify .. | .toss .. => l\n"
   "  | _ => { l with share := shares (memo% fun it => Array.ofFn (l.share it)), plus := memo% l.plus, pub := memo% l.pub, heard := memo% l.heard\n"
   "                  entry := entries (memo% fun g => Array.ofFn (l.entry g)) }\n"
   "def record (out : Output) : Output :="),
  ("fun a => ((x a).mapIdx fun k l => (a, before a + k, l))", "fun a => let b := before a; ((x a).mapIdx fun k l => (a, b + k, l))"),
  ("import Shamir.Spec.Worlds\n", "import Shamir.Spec.Worlds\nimport Std.Data.HashSet\n"),
 ],
}

# For Signing.lean.
TABLE = "Test.Replay.table (Test.Replay.emptyFor fun _ : Nat × Nat => ())"
def remembered(name, result, key, value):
    """A value that the key determines among the runs of one process."""
    return f"def {name}Table : NonScalar := {TABLE} \"{name} {result}\"\ndef {name} : {result} := Test.Replay.lookup {name}Table (fun _ => {value}) {key}\n"
def programs(K):
    key = "((R.root j).toNat, (R.ivpre j).toNat)"
    return [(f"def secret (c : Nat) : {K} := (R.ticket j ++ R.tree j).getD c 0",
             remembered("secrets", f"Array {K}", key, "(R.ticket j ++ R.tree j).toArray") + f"def secret (c : Nat) : {K} := (R.secrets j).getD c 0")]

CACHES |= {
  "Faest.Spec.Prob": [
    ("def vec (p : Prog S α) : (m : Nat)", """def collect (p : Prog S α) : Nat → Array α → Prog S (Array α)
  | 0, v => pure v
  | m + 1, v => p.bind fun a => collect p m (v.push a)
unsafe def fastVec (p : Prog S α) (m : Nat) : Prog S (Vector α m) := unsafeCast (collect p m #[])
@[implemented_by fastVec] def vec (p : Prog S α) : (m : Nat)""")],
  "Potluck.Spec.Protocol": [
    ("import Potluck.Spec.PreGame\n", "import Potluck.Spec.PreGame\n" + MEMO),
    (" + c.δ[8] * G.C.mu1 mu", ' + if mutant "mu in the MAC" then (0 : G.K) else c.δ[8] * G.C.mu1 mu'),
    ("masks.foldr G.plus", '(if mutant "masks" then [] else masks).foldr G.plus'),
    ("if G.records &&", 'if !mutant "record" && G.records &&'),
    ("let v := ω * (", 'let v := (if mutant "omega" then (1 : G.K) else ω) * (')],
  "Rep3.Spec.Callers": [("pure (y, if early || y.isSome then ((ses.sid C", 'pure (y, if early || y.isSome || mutant "early record" then ((ses.sid C')],
  "Potluck.Spec.StaticGame": [("if m ≠ G.mac", 'if !mutant "static MAC" ∧ m ≠ G.mac')],
  "Shamir.Spec.RealGame": [("if m ≠ D.G.mac", 'if !mutant "member MAC" ∧ m ≠ D.G.mac')],
  "Rep3.Spec.Programs": programs("C.K"),
  "Shamir.Spec.Programs": programs("G.K") + [
    ("if R.keyCheck ≠ 0 then", 'if !mutant "member key check" ∧ R.keyCheck ≠ 0 then'),
    ("def presig : G.C.Presig := withHash R.H (G.C.preSign R.triple[0].val R.pk (R.root j) (R.ivpre j))",
     remembered("presig", "G.C.Presig", "((R.root j).toNat, (R.ivpre j).toNat)", "withHash R.H (G.C.preSign R.triple[0].val R.pk (R.root j) (R.ivpre j))"))],
  "Rep3.Spec.RealGame": [
    ("def slice (l : Bits) (start n : Nat) : BitVec n := ofBits n (l.drop start)",
     "def arrays : NonScalar := Test.Replay.table ([] : List Unit) \"slices\"\ndef slice (l : Bits) (start n : Nat) : BitVec n :=\n"
     "  let a := Test.Replay.lookback arrays List.toArray l; bvOfFn n fun k => a.getD (start + k) false"),
    ("if m ≠ (trio D.C).mac", 'if !mutant "party MAC" ∧ m ≠ (trio D.C).mac'),
    ("def readPub (C : Ctx)", "def readPub' (C : Ctx)"),
    ("/-! The types of ", "section\nvariable (C : Ctx) (H : Query → C.Ans) (pk : PK C.P) (size : Nat) (opened : Bits) (j : Nat)\n"
     + remembered("readPub", "Option C.Pub", "((hash (opened, size, pk.x.toNat, pk.y.toNat)).toNat, j)", "readPub' C H pk size opened j") + "end\n\n/-! The types of ")],
}
