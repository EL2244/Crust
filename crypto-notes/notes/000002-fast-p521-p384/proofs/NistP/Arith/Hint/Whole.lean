import NistP.Arith.Hint.Lanes
import NistP.Arith.Whole.Norm
/-!
# The search of `Lanes.lean` for rewritten functions on whole words (not trusted)

It also shows the assertions that `Whole.norm` adds, and gives the rounded upper word of a product one atom.
-/
namespace NistP.Arith.Hint.Lanes
open Isa NistP.Word Isa.Word Std

/-- Words of which 32 bits count: each keeps a small fact that is congruent to it. -/
def halves (f : Fn) (p : Pre) (s : Stmt) (n : Nat) : M Bool := do
  let small : Atom → M Nat := fun a => do
    let g ← get
    match a with
    | .n k => (match g.signed[k]? with | some x => pure x.1 | none => rep a)
    | .c v => fLin v.toInt []
  let keep : Nat → M Unit := fun i => modify fun g => { g with signed := g.signed.insert n (i, []) }
  let bit : Atom → Bool := fun
    | .n k => f.nIn ≤ k && ((f.body.filter fun (s : Stmt) => s.width > 0)[k - f.nIn]! matches .cat [⟨_, _, 1⟩])
    | _ => false
  match s with
  | .cat [⟨.n k, 0, 32⟩] =>
    let x ← small (.n k)
    emit (.cat [⟨← fLin 0 [], (← cutAt x 32).2.1⟩] true); keep x; pure true
  | .cat [⟨.n _, _ + 1, 1⟩] => let _ ← forward.doCat p (asCat s).get!; pure true
  | .cat [⟨.n k, lo + 1, len⟩] =>
    if len < 32 then return false
    let (l, h, _) ← slice p k (lo + 1) 64 (some (← needS (.n k) 64))
    emit (.cat [⟨l, (← cutAt h len).2.1⟩] true); keep h; pure true
  | .cat [⟨.c 0, _, j⟩, ⟨.n k, 0, len⟩] =>
    if j + len ≠ 32 then return false
    let _ ← forward.doCat p (asCat s).get!
    keep (← fLin 0 [(pow2 j, (← slice p k 0 (len - 1)).2.1), (-pow2 31, (← slice p k (len - 1) len).2.1)]); pure true
  | .op .add a b _ | .op .sub a b _ =>
    let g := (← get).signed
    if ![a, b].any (fun | .n k => g.contains k | _ => false) then return false
    let x ← fLin 0 [(1, ← small a), (if s matches .op .add .. then 1 else -1, ← small b)]
    emit (.raw (← viewU (.c 0) 1))
    if bit b then
      let j ← atomFor x false []
      emit (.renode n (← fLin 0 [(1, j), (1, ← rep (.n n)), (-1, x)]) [(.const (-1), j + 1)]); keep j
    else keep x
    pure true
  | _ => pure false

/-- As `expand`, also within products. -/
def expandAll (q : Poly) : M (Poly × Cof) := do
  let g ← get
  let m : Int := g.cx.spec.m
  let (q, z) ← expand q
  let mut (q, z) := (q, z)
  repeat
    let some a := ((terms q).flatMap (mvars ·.2)).foldl (fun o a => if (g.kind[a]! matches .temp _) && o.all (· < a) then some a else o) none | break
    let .temp i := g.kind[a]! | break
    let c := (terms q).foldl (fun c t => if (mvars t.2).contains a then c.addMul t.1 (((mvars t.2).erase a).foldl (fun p v => p.mul (.var v)) (.const 1)) else c) Poly.nil
    q := (q.add (c.mul (← fact i).p)).reduce m
    q := ofTerms ((terms q).filter (·.1 % m ≠ 0))
    z := (c, i) :: z
  pure (q, z)

def forwardW (f : Fn) (p : Pre) (more : Stmt → Nat → M Bool := fun _ _ => pure false) : M Unit := do
  let numbered := (f.body.foldl (fun (a : Array (Stmt × Nat) × Nat) s => (a.1.push (s, a.2), a.2 + s.width)) (#[], f.nIn)).1.toList
  let body := (f.body.filter (·.width > 0)).toArray
  let df := fun (a : Atom) => match a with | .n k => if k < f.nIn then none else body[k - f.nIn]? | _ => none
  let mark := fun (t : HashSet Nat) (l : List Atom) => l.foldl (fun t a => match a with | .n k => t.insert k | _ => t) t
  let live := numbered.foldr (fun (s, n) t => if s.width = 0 || t.contains n then mark t s.atoms else t) (mark {} f.outs)
  let turns : HashSet Nat := body.foldl (fun t s => match s with | .op .xor (.n a) (.n b) _ => (t.insert a).insert b | _ => t) {}
  for (s, n) in numbered do
    if let .assert a := s then
      if a matches .n _ then let _ ← narrow (← rep a) (some (1, pow2 64 - 1))
      emit .assert; continue
    if !live.contains n then emit (.skip 1); continue
    if ← more s n then continue
    if let .op .xor (.n _) (.c 0x8000000000000000) _ := s then emit .xorTop; continue
    if let .op .ltu a (.c 0x8000000000000000) _ := s then
      let x ← rep a
      if !(← narrow x (some (0, pow2 63 - 1))) then
        let r := (← fact x).r
        throw s!"at node {n}: a sum near saturation, [{numText r.lo}, {numText r.hi}]"
      emit (.carry x (← fLin (pow2 63) []) 0 (← fLin (pow2 63) [(1, x)]) (← fLin 1 [])); continue
    if let .cat [⟨.n t, 63, 1⟩, ⟨hi, 0, 63⟩] := s then
      if let some (.op .add lo (.c 0x4000000000000000) _) := df (.n t) then if let some (.op .mul a b _) := df lo then      -- the upper word of 2 a b, rounded
        let (x, y, _) ← pair 3 a b (.c 0)
        let (bh, bl, _) ← cutAt (← viewU (.n t) 64) 63
        let q ← nF; emit (.cat [⟨bl, bh⟩, ⟨0, ← rep hi⟩] true)
        let j ← nF; emit (.mul x y)
        let v ← fLin (pow2 62) [(1, j)]
        let h ← nF; emit (.split v 63) (.split (h + 1) 63)
        let z ← fLin 0 [(1, q), (-1, h)]
        emit (.refine z (pow2 63) [(1, bl), (-1, h + 1)])
        emit (.renode n h [(.const (-1), z)])
        continue
    let mut own : List Nat := []
    let mut sign : Option (Nat × Nat) := none
    let fixed ← match s with
      | .op .xor (.n _) (.c 0xffffffffffffffff) _ => pure true
      | .op .xor a b _ | .op .and a b _ | .op .or a b _ => do
        let z := fun (x : Atom) => do pure ((x matches .n _) && (← fact (← rep x)).p.isConst.isSome)
        pure ((← z a) || (← z b))
      | _ => pure false
    if fixed then
      let some r := (← get).st.stmtBase [] s | throw s!"operation at node {n}"
      emit (.cases [] r.p); continue
    if let .op .or a b _ := s then if (← twoValued a).isNone && (← twoValued b).isNone then
      let (a, b) := if ((← fact (← rep a)).p.allDvd 2) then (b, a) else (a, b)
      let q := (← fact (← rep b)).p
      emit (.disj (((List.range 65).reverse.find? fun k => q.allDvd (pow2 k)).getD 0) (← viewU a 64)); continue
    let two ← match s with
      | .op .xor a b _ | .op .and a b _ | .op .or a b _ => do pure ((← twoValued b) <|> (← twoValued a))
      | .op .sar a _ _ | .op (.sext _) a _ _ | .op .mux a _ _ | .op (.tern 202) a _ _ => twoValued a
      | .cat (x :: y :: r) => if (turns.contains n || r.length == 6) && (y :: r).all (· == x) then twoValued x.src else pure none      -- a mask from a byte
      | _ => pure none
    if let (true, .cat [⟨.n k, lo, len⟩]) := (p.tops.contains n, s) then
      let (l, h, o) ← slice p k lo 64 (some (← needS (.n k) 64))
      emit (.cat [⟨l, (← cutAt h len).2.1⟩] true)
      modify fun g => { g with signed := g.signed.insert n (h, o.toList) }
      continue
    if let some m := two then doCases s m
    else if let some (a, k) := shlOf s then
      if let .n x := a then if p.factor.contains n then      -- a difference that a constant keeps from being negative
        let f ← fact (← rep a)
        let ts := terms f.p
        if 0 ≤ f.r.lo && ts.all (·.2 < monoBase) && ts.any (·.2 = 0) && ts.any (·.1 < 0) then
          modify fun g => { g with owned := g.owned.erase x }
          atomise x true
      if s matches .op .. then emit (.raw 0) else emit (.cat [⟨0, 0⟩, ⟨0, ← rep a⟩] true)
      let _ := k
    else match s with
    | .op o a b c =>
      match o with
      | .add | .adc | .sub | .sbb =>
        let t := if o = .add || o = .adc then 0 else 1
        let c := if o = .add || o = .sub then .c 0 else c
        if p.sib.contains (t, a, b, c) then
          let (_, _, z, l, _) ← pair t a b c
          emit (.alias l z)
        else
          let z ← viewU c 1
          if (a matches .c _) || (b matches .c _) then
            let s : Int := if t = 0 then 1 else -1
            emit (.alias (← fLin 0 [(1, ← srep a), (s, ← srep b), (s, z)]) z)
          else emit (.raw z)
          for x in [a, b] do if let .n k := x then own := (← get).owned.getD k [] ++ own
      | .carry 64 => let (x, y, z, l, h) ← pair 0 a b c; emit (.carry x y z l h)
      | .borrow 64 => let (x, y, z, l, h) ← pair 1 a b c; emit (.carry x y z l h)
      | .umulh => let (x, y, _, l, h) ← pair 2 a b (.c 0); emit (.prodHi x y l h)
      | .smulh => let (x, y, _, l, h) ← pair 3 a b (.c 0); emit (.prodHi x y l h)
      | .mul =>
        if p.sib.contains (2, a, b, .c 0) then emit (.alias (← pair 2 a b (.c 0)).2.2.2.1 0)
        else if p.sib.contains (3, a, b, .c 0) then emit (.alias (← pair 3 a b (.c 0)).2.2.2.1 0)
        else let (x, y) := (← srep a, ← srep b); let j ← nF; emit (.mul x y); emit (.alias j 0)
      | .mul32s => let (x, y) := (← needS a 32, ← needS b 32); let j ← nF; emit (.mul x y); emit (.prodLo x y j)
      | .sar =>
        let (.n k, .c v) := (a, b) | throw s!"shift at node {n}"
        let (x, o') ← match (if k < f.nIn then none else shlOf body[k - f.nIn]!) with
          | some (y, j) => do      -- the low bits, signed
            if ← narrow (← rep a) (some (-pow2 63, pow2 63 - 1)) (fuel := 1) then pure (← rep a, none) else
            let mut y' ← rep y
            if let .n t := y then if let some len := p.lows[t]? then if 64 - j ≤ len then
              let (_, x, o) ← slice p t 0 len
              y' ← atomFor x true o.toList
              emit (.renode k (← fLin 0 [(pow2 j, y')]) [(.const (-pow2 j), y' + 1)])
            let u ← fLin (pow2 (63 - j)) [(1, y')]
            let _ ← narrow u none (fuel := 1)
            let (_, l, o) ← cutAt u (64 - j)
            pure (← fLin (-pow2 63) [(pow2 j, l)], o)
          | none => do pure (← needS a 64, none)
        let (l, h, o) ← slice p k (min v.toNat 63) 64 (some x)
        emit (.sar x l h); own := (o' <|> o).toList
      | .sext w =>
        let sg := (← get).signed
        if let some (h, o) := (match a with | .n k => sg[k]? | _ => none) then emit (.sext h); own := o else
        match ← (if w ≥ 32 then viewS a w else pure none) with
        | some i => emit (.sext i)
        | none =>
          if w = 32 then let _ ← needS a w
          if w = 1 && (← fact (← rep a)).r.within 0 1 then emit (.sext (← fLin 0 [(-1, ← rep a)])); continue
          let x ← fLin (pow2 (w - 1)) [(1, ← rep a)]
          let _ ← narrow x none (fuel := 1)
          let (_, l, o) ← cutAt x w
          emit (.sext (← fLin (-pow2 (w - 1)) [(1, l)])); own := o.toList
      | _ =>
        let some l := asCat s | throw s!"operation at node {n}: {repr s}"
        own ← (·.1) <$> forward.doCat p l
    | .cat l => let r ← forward.doCat p l; own := r.1; sign := r.2
    | _ => throw s!"statement at node {n}"
    if p.closing.contains n then modify fun g => { g with owned := g.owned.insert n own }
    if p.loose.contains n then
      let ts := terms (← unfold (← fact (← rep (.n n))).p 0).1
      let _ ← narrow (← rep (.n n)) none
      modify fun g => { g with owned := g.owned.insert n (ts.filterMap fun t => if 0 < t.2 && t.2 < monoBase && g.kind[t.2]! matches .split .. then some t.2 else none) }
      atomise n true
    else if p.limb.contains n && !(two.isSome && s matches .cat _) then atomise n true
    else if isCut s && two.isNone then
      let i ← rep (.n n)
      if ((terms (← fact i).p).filter (·.2 ≠ 0)).length > 1 then
        let _ ← narrow i none true
        atomise n false
        if let some (h, l) := sign then      -- the sign of this word is known as a cut of its upper part
          let j ← rep (.n n)
          if (← fact j).p matches .cons 1 _ .nil then
          let l' ← nF; emit (.reexp l [(.const (-1), j + 1)])
          let key := ((← fact j).p, 63)
          modify fun g => { g with memo := g.memo.insert key (j, h, l') }

def searchW (spec : Spec) (f : Fn) (infer' := false) (more : Option (Stmt → Nat → M Bool) := none) (half := false) : Except String (Spec × List Cmd × Final) := do
  let cx : Ctx := ⟨spec, f.nIn, []⟩
  let m : Int := spec.m
  let masks := spec.inp.words.filterMap fun (i, r) => if r.lo = -1 && r.hi = 0 then some i else none
  let act : M Final := do
    for i in [0:f.nIn] do emit (.input i)
    for (i, r) in spec.inp.words do
      if r.lo = r.hi then emit (.renode i (← fLin r.lo []) [(.const (-1), ← fLin (-r.lo) [(1, ← rep (.n i))])])
    let tied := fun (e : Fe) (r : Rng) => if r.lo = 0 && r.hi = 0 then      -- the word that a tie defines
      (e.filter (·.2.natAbs = 1)).foldl (fun (o : Option (Nat × Int)) x => if o.all (·.1 < x.1) then some x else o) none else none
    let defined := spec.inp.sums.filterMap fun (e, r) => (tied e r).map (·.1)
    for ((e, d), k) in spec.inp.dvds.zipIdx do
      if let .var i := e then if d % m ≠ 0 && !defined.contains i then
        let q ← nF; emit (.inDvd k (← rep (.n i)))
        emit (.renode i (← fLin 0 [(d, q)]) [(.const (-1), q + 1)])
    for ((e, r), k) in spec.inp.sums.zipIdx do
      if let some (j, c) := tied e r then
        let z ← nF; emit (.inSum k)
        let x ← rep (.n j)
        let l : Lin ← (e.filter (·.1 ≠ j)).mapM fun (i, d) => do pure (-c * d, ← rep (.n i))
        let y ← match l with | [(1, y)] => pure y | l => do
          let y ← fLin 0 l
          emit (.refine y 1 [(-1, x), (c, z)]); pure y
        emit (.renode j y [(.const (-c), z)])
    for ((e, r), k) in spec.inp.sums.zipIdx do
      if (tied e r).isNone then
        let z ← nF; emit (.inSum k)
        if let (true, some (j, c)) := (r.lo = 0 && r.hi = 0, e.foldl (fun (o : Option (Nat × Int)) x => if o.all (·.1 < x.1) then some x else o) none) then
          if (← fact z).p.allDvd c.natAbs then      -- a multiple of a tie that defines the last word
            emit (.div z c.natAbs)
            emit (.renode j (← fLin 0 [(1, ← rep (.n j)), (-c.sign, z + 1)]) [(.const (-c.sign), z + 1)])
            continue
        let g ← get
        let free := (terms (← fact z).p).filter fun t => t.2 ≠ 0 && (g.kind[t.2]! matches .input)
        if let some t := free.foldl (fun (o : Option (Int × Nat)) t => if o.all (·.1.natAbs < t.1.natAbs) then some t else o) none then
          modify fun g => { g with kind := g.kind.set! t.2 (.bound z t.1) }
    for (e, j) in spec.inp.elems.zipIdx do
      emit (.feIn j)
      let p := ((← get).st.fe.get j).get!
      let ref := (((terms p).find? (·.1 = 1)).getD (terms p).head!).2
      modify fun g => { g with elems := g.elems.push (p, ref), weight := (terms p).foldl (fun h t => h.insert t.2 (j, t.1)) g.weight }
      let _ := e
    for ((_, d), k) in spec.inp.dvds.zipIdx do
      if d % m ≠ 0 then continue
      let i := (← get).st.nM
      emit (.inMult k)
      let g ← get
      if let some t := (terms (g.st.mults.get i).get!).find? fun t => 0 < t.2 && t.2 < monoBase && !g.weight.contains t.2 then
        modify fun g => { g with pivots := (i, t.2) :: g.pivots }
    for k in [0:spec.inp.rels.length] do
      let i ← nF; emit (.inRel k)
      modify fun g => { g with rels := i :: g.rels }
    let p := pre { f with body := f.body.filter (·.width > 0) } masks
    let p := ((f.body.filter (·.width > 0)).zipIdx f.nIn).foldl (init := p) fun p e => match e.1, p.cuts[e.2]? with      -- a sum with a constant is cut where its word is
      | .op .add (.n a) (.c v) _, some ks => { p with cuts := p.cuts.insert e.2 (ks ++ (p.cuts.getD a []).filter fun k => v.toNat % 2 ^ k = 0 && !ks.contains k && ks.any (k < ·)) }
      | _, _ => p
    match more with
    | some more => forwardW f p more
    | none => forwardW f { p with limb := {}, loose := {}, factor := {} } (if half then halves f p else fun _ _ => pure false)
    elements
    let at' := listAt f.outs
    let mut found := []
    if infer' then for e in spec.out.elems.flatten do
      if let (none, some (.n n)) := (spec.out.words.lookup e.1, at' e.1) then
        let _ ← narrow (← rep (.n n)) none
        found := found ++ [(e.1, (← fact (← rep (.n n))).r)]
    let spec := { spec with out := { spec.out with words := spec.out.words ++ found } }
    for (i, r) in spec.out.words ++ (spec.out.elems.flatten.filterMap fun e => if (spec.out.words.lookup e.1).isNone then some (e.1, Rng.full) else none) do
      if let some (.n n) := at' i then
        if !(← narrow (← rep (.n n)) (some (r.lo, r.hi))) then
          let x ← fact (← rep (.n n))
          throw s!"result {i}: [{numText x.r.lo}, {numText x.r.hi}] is not within [{numText r.lo}, {numText r.hi}]"
    let mut hints := []
    for (e, r) in spec.out.sums do
      let mut l := []
      let mut c0 : Int := 0
      for (i, c) in e do
        match at' i with
        | some (.n n) => l := (c, ← rep (.n n)) :: l
        | some (.c v) => c0 := c0 + c * dec (spec.out.words.get i).lo v
        | none => throw "result"
      let j ← fLin c0 l
      if !(← narrow j (some (r.lo, r.hi))) then
        let x ← fact j
        throw s!"a sum of results, {e.map (·.1)}: [{numText x.r.lo}, {numText x.r.hi}] is not within [{numText r.lo}, {numText r.hi}]"
      hints := hints ++ [j]
    if !spec.out.rels.isEmpty then throw "relations of results"
    for (e, d) in spec.out.dvds do
      let some p := (← get).st.relOf spec.out.words at' e | throw "a divisibility"
      if p.allDvd d then hints := hints ++ [0, 0]; continue
      let (q, z) ← expand p
      let (q, mz) ← lessMults q
      if !q.allDvd d then throw s!"not divisible: {showP q}"
      let t := (← get).st.nM
      emit (.multComb (z.map fun (c, i) => (c.scale (-1), i)) (mz.map fun (c, i) => (c.scale (-1), i)))
      hints := hints ++ [0, t + 1]
    let mut es := []
    let mut outs := []
    for e in spec.out.elems do
      let some p := (← get).st.feOf spec.out.words at' e | throw "a result element"
      let (q, z) ← if half then expandAll p else expand p
      let (q, mz) ← lessMults q
      let x ← infer q
      outs := outs ++ [← match x with | .var v => pure v | x => do
        let v ← line x
        modify fun g => { g with elems := g.elems.push (.nil, 0) }
        pure v]
      es := es ++ [(z, mz)]
    modify fun g => { g with cx := { g.cx with spec := { spec with prog := ⟨spec.inp.elems.length, g.lines.toList, outs⟩ } } }
    pure ⟨hints, es⟩
  let (h, g) ← act.run { cx, st := initSt { spec with prog := ⟨spec.inp.elems.length, [], []⟩ } f }
  let _ := m
  pure (g.cx.spec, g.cmds.toList, h)


/-- `svex FUNCTIONS SPECS DIR [CHAINS NAME..]`: NAME.cert, and NAME.spec with the ranges of results for which none is given. -/
def cliW (args : List String) (more : Option (Fn → Stmt → Nat → M Bool) := none) : IO UInt32 := do
  let fnFile :: specFile :: dir :: rest := args | IO.eprintln "svex FUNCTIONS SPECS DIR [CHAINS NAME..]"; return 2
  let chains ← match rest with | c :: _ => do IO.ofExcept (parseChains (← IO.FS.readFile c)) | [] => pure default
  let t ← IO.ofExcept (parseTable (← IO.FS.readFile fnFile))
  let jobs ← IO.ofExcept (parseJobs (← IO.FS.readFile specFile))
  let mut bad := 0
  for j in jobs do
    if rest.length > 1 && !rest.tail.contains j.name then continue
    let some (_, some f) := t.find? (·.1 == j.fn) | throw (IO.userError s!"no function {j.fn}")
    let f := Whole.norm f
    let t0 ← IO.monoMsNow
    match searchW j.spec f true (more.map (· f)) <|> searchW j.spec f true (some fun _ _ => pure false) <|> searchW j.spec f true none true with
    | .error e => bad := bad + 1; IO.println s!"{j.name}: NOT PROVED (search): {e.take 1500}"
    | .ok (s, cmds, fin) =>
      let t1 ← IO.monoMsNow
      IO.FS.writeFile s!"{dir}/{j.name}.spec" (jobText j s)
      let (ch, kp) := (chains.lookup j.name).getD (s.prog.chain, [])
      let c : Cert := ⟨s.prog, cmds, fin, EquivFind.find s.m s.prog ch kp⟩
      let txt := (Lean.toJson c).compress
      IO.FS.writeFile s!"{dir}/{j.name}.cert" txt
      let ok := (Cert.ofText txt).check s.m s.inp s.out [] f ch
      let t2 ← IO.monoMsNow
      if !ok then bad := bad + 1
      IO.println s!"{j.name}: {if ok then "PROVED" else "NOT PROVED (check)"} ({f.body.length} statements, {cmds.length} commands, {txt.length} bytes; search {t1 - t0} ms, check {t2 - t1} ms)"
  pure (if bad = 0 then 0 else 1)

end NistP.Arith.Hint.Lanes
