import TCB.Means
/-! Contracts on test vectors. -/
open PQ PQ.Spec

def hex (s : String) : Bytes :=
  let digit (c : Char) := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
  let rec go : List Char → Bytes
    | a :: b :: r => BitVec.ofNat 8 (16 * digit a + digit b) :: go r
    | _ => []
  go s.toList

def word (n : Nat) : Bytes := (List.range 8).map fun i => .ofNat 8 (n >>> (8 * i))

/-- The results with one bit changed: the first of the first byte or the last of the last byte, in each string. -/
def others (o : List Bytes) : List (List Bytes) :=
  (List.range o.length).flatMap fun j => [o.modify j (·.modify 0 (· ^^^ 1)), o.modify j fun b => b.modify (b.length - 1) (· ^^^ 128)]

/-- A call that must succeed has the sizes of the signature, meets the precondition, may not fail, and has these results and no
neighbouring ones. A call that must be refused has other sizes, or may fail and does not have these results. -/
def judge (g : Sig) (ok : Bool) (i o : List Bytes) (pre fails : Unit → Bool) (post : List Bytes → Bool) : Bool :=
  if !(i.length == g.inSizes.length && (i.zip g.inSizes).all fun x => x.2 == 0 || x.1.length == x.2) then !ok
  else if ok then o.map (·.length) == g.outSizes && pre () && post o && !fails () && (others o).all (!post ·)
  else pre () && fails () && !post o

/-- Some contracts have no compiled code, so their parts are unfolded. -/
macro "contract% " c:ident P:(ident)? " on " ok:term:max i:term:max o:term:max : term => do
  let μ ← match P with | some P => `($c $P) | none => `($c)
  let part (t : Lean.Term) := `(@decide $t (by unfold $c; dsimp only; infer_instance))
  `(let i : List Bytes := $i
    judge (⟨_, by unfold $c; dsimp only⟩ : {g // Meaning.sig $μ = g}).1 $ok i $o
      (fun _ => $(← part (← `(Meaning.pre $μ i)))) (fun _ => $(← part (← `(Meaning.fails $μ i))))
      fun o => $(← part (← `(Meaning.post $μ i o))))

instance {p : Prop} : Nonempty (Decidable p) := ⟨Classical.propDecidable p⟩

/-- Runs the lines in parallel; `none` is a line that is not understood. -/
def run (name : String) (lines : List String) (passes : List String → Option Bool) : IO Nat := do
  let r := (lines.map fun l => Task.spawn fun _ => passes (l.splitOn " ")).map (·.get)
  let bad := (r.zipIdx.filter (·.1 != some true)).map (·.2 + 1)
  IO.println s!"{name}: {r.length} cases, {bad.length} wrong {bad}"
  pure bad.length

def runFiles (files : List String) (passes : List String → Option Bool) : IO UInt32 := do
  let bad ← files.mapM fun f : String => do run f (← IO.FS.lines f).toList passes
  pure (if bad.sum = 0 then 0 else 1)
