import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Word.Covers
/-! # Tests of `covers`: what it accepts, forged functions that it has to refuse, and (the last case) a right one that it can't accept -/
namespace NistP.Word.TestCovers
open Isa Isa.Sym

def z : Atom := .c 0
/-- Nodes 2 and 3 are a sum and a product, node 4 is function 7 of them; node 2 is assumed not to be 0. -/
def f : Fn := ⟨2, [.op .add (.n 0) (.n 1) z, .op .mul (.n 0) (.n 1) z, .assert (.n 2), .app 7 [.n 2, .n 3] 1], [.n 4, .n 3]⟩
def seven : Fn := ⟨2, [.op .sub (.n 0) (.n 1) z, .assert (.n 2)], [.n 2]⟩
def t : Trie Fn := Trie.set .nil 7 seven

def cases : List (String × Trie Fn × Fn × Bool) := [
  ("the same", .nil, f, true),
  ("another order", .nil, ⟨2, [.op .mul (.n 0) (.n 1) z, .op .add (.n 0) (.n 1) z, .app 7 [.n 3, .n 2] 1, .assert (.n 3)], [.n 4, .n 2]⟩, true),
  ("an assumption less", .nil, ⟨2, [.op .mul (.n 0) (.n 1) z, .op .add (.n 0) (.n 1) z, .app 7 [.n 3, .n 2] 1], [.n 4, .n 2]⟩, true),
  ("a true assumption", .nil, { f with body := f.body ++ [.assert (.c 1)] }, true),
  ("the call inlined", t, ⟨2, [.op .mul (.n 0) (.n 1) z, .op .add (.n 0) (.n 1) z, .op .sub (.n 3) (.n 2) z, .assert (.n 4)], [.n 4, .n 2]⟩, true),
  ("an assumption more", .nil, { f with body := f.body ++ [.assert (.n 3)] }, false),
  ("a false assumption", .nil, { f with body := f.body ++ [.assert z] }, false),
  ("an assumption on a result of the call", .nil, { f with body := f.body ++ [.assert (.n 4)] }, false),
  ("a call more, unused", .nil, { f with body := f.body ++ [.app 7 [.n 3, .n 2] 1] }, false),
  ("a call of another function, unused", .nil, { f with body := f.body ++ [.app 8 [.n 2, .n 3] 1] }, false),
  ("arguments exchanged", .nil, ⟨2, [.op .add (.n 0) (.n 1) z, .op .mul (.n 0) (.n 1) z, .app 7 [.n 3, .n 2] 1], [.n 4, .n 3]⟩, false),
  ("results exchanged", .nil, { f with outs := [.n 3, .n 4] }, false),
  ("a result less", .nil, { f with outs := [.n 4] }, false),
  ("another operation", .nil, ⟨2, [.op .add (.n 0) (.n 1) z, .op .umulh (.n 0) (.n 1) z, .app 7 [.n 2, .n 3] 1], [.n 4, .n 3]⟩, false),
  ("an input more", .nil, ⟨3, [.op .add (.n 0) (.n 1) z, .op .mul (.n 0) (.n 1) z, .app 7 [.n 3, .n 4] 1], [.n 5, .n 4]⟩, false),
  ("a node used before it is defined", .nil, { f with body := .assert (.n 9) :: f.body }, false),
  ("inlined without leave", .nil, ⟨2, [.op .mul (.n 0) (.n 1) z, .op .add (.n 0) (.n 1) z, .op .sub (.n 3) (.n 2) z], [.n 4, .n 2]⟩, false),
  ("the call kept where the old one is inlined", t, { f with body := f.body ++ [.assert (.c 1)] }, false)]

example : cases.all (fun c => covers c.2.1 8 f c.2.2.1 == c.2.2.2) = true := by kernel_decide

end NistP.Word.TestCovers
