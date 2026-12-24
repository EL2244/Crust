import Model.RO.Stmt2
namespace E2E.SB
open MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

def jval (s : ISt K) (h : Nat) : Bytes := match s.name h with | .val v => v | _ => []
noncomputable def callJ {α : Type} (s : ISt K) (c : Call K) (f : ISt K → Big → KP K α) : KP K α :=
  .coin (lazy (univ Big) s.ro c) fun r => f { s with ro := r.2 } r.1
noncomputable def tagsJ {α : Type} (th : Y) (i : Id) (w : Wt) : List (Id × Nat) → ISt K → (ISt K → List Bytes → KP K α) → KP K α
  | [], s, f => f s []
  | x :: l, s, f => callJ s (.key (jval s x.2) (.vtag x.1 i th w)) fun s a => tagsJ th i w l s fun s r => f s (a.take 64 :: r)
noncomputable def boxJ (cd : Codec) (s : ISt K) : BQ K → KP K (BA K × ISt K)
  | .ro c => callJ s c fun s b => .ret (.big b, s)
  | .mention _ => .ret (.bit true, s)
  | .tell h => .ret (.bytes (jval s h), s)
  | .derive h c => match s.name h, c with
      | .val v, c => callJ s (.key v c) fun s x => s.give (.val (x.take c.len))
      | n, .seed .. => s.under n c fun s x => s.give (.val (x.take 64))
      | n, c => s.give (.der n c)
  | .pair a b i j cx lo hi => callJ s (.key (jval s a) (.pair i j cx lo hi)) fun s x =>
      callJ s (.key (jval s b) (.pair j i cx lo hi)) fun s y => s.give (.val (xorB (x.take 64) (y.take 64)))
  | .eval h c => match s.name h with
      | .val v => callJ s (.key v c) fun s x => .ret (.big x, s)
      | n => s.under n c fun s x => .ret (.big x, s)
  | .check h c n tag => callJ s (.key (jval s h) c) fun s x => .ret (.bit (decide (tag = x.take n)), s)
  | .vkey th i w l => tagsJ th i w l s fun s tg => s.give (.val (sumOf tg))
  | .seal sk th i w m hs => callJ s (.key (jval s sk) (.stream th i w)) fun s z =>
      .ret (.bytes (xorB (cd.plain m (hs.map (jval s))) (z.take (cd.plain m (hs.map (jval s))).length)), s)
  | .sum sk b => .ret (.bit (decide (b = jval s sk)), s)
  | q => boxI cd false s q
noncomputable def boxJSys (K : Kem1) (cd : Codec) (nk cm : Nat) (real : Bool) : Sys (BQ K) (BA K) :=
  over (boxJ cd) {} (kemSys K.toKem nk cm real)

def treeCall : KCall K → Prop | .draw .. => True | .sv .. => True | _ => False
def isTree : KN K → Prop | .hedge _ => True | .der n c => isTree n ∧ treeCall c | _ => False
abbrev BH (K : Kem1) := List (BQ K × BA K)

def StmtJ (K : Kem1) : Prop := ∀ (cd : Codec) (nk cm : Nat) (real : Bool) (T : BP K Bool),
  (T.out (fair cd (boxISys K cd nk cm false real))).Pr id ≤ (T.out (fair cd (boxJSys K cd nk cm real))).Pr id ∧
  ∀ n, Prog.Budget BQ.isCall T n →
    (T.out (fair cd (boxJSys K cd nk cm real))).Pr id ≤ (T.out (fair cd (boxISys K cd nk cm false real))).Pr id + n * n / 2 ^ 512

end E2E.SB
