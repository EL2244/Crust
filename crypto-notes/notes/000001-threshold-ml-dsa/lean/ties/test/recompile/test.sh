#!/bin/bash
# test.sh COUNT: tests the tool. The comparison of ../run.sh, on the crate model-test, must show no difference. Then a changed
# model and changed forms in C must differ. The tool must refuse replacements without a proof, a further axiom, code that takes a list
# apart, initializers and false twins, and it must name definitions that run in another form. CODE names the folder code if it lies elsewhere. It needs cargo. Exit 0 is a pass.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd) || exit 2
code=$(cd "${CODE:-$here/../../../../code}" && pwd) || exit 2
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
(cd "$code" && cargo run -q --release --locked -p model-test -- "${1:-200}") > "$work/lines" || exit 2
ulimit -s unlimited
verdict=pass
play() { # play PATTERN [MODULE OLD NEW]: the output must hold the pattern
  { bash "$here/build.sh" Run "$work/out" "${@:2}" && cat "$work/out/trusted.txt" && "$work/out/run" "$work/lines"; } > "$work/log" 2>&1
  grep -E -m 1 "$1" "$work/log" || { echo "not seen: $1"; verdict=fail; }
}
play "^cases .* lines $(grep -c '' "$work/lines") differ 0$"
play '^cases .* differ [1-9]' Rust.Std.Models '(Option T) := ok (if b then some x else none)' '(Option T) := ok (if b then none else some x)'
play 'slen_eq rests on' Replay.Boxes '@slen := by funext α s; simp only [Slice.len, slen, val_length]' '@slen := sorry'
play 'idle in Run rests on' Run 'def half' 'theorem idle : 2 ^ 9 = 512 := by decide +native
def half'
play 'takes apart a value' Run '  if kind = "run" then' '  if (match (Slice.new Nat).list with | .nil => false) then [] else if kind = "run" then'
play '^half$' Run 'def half' 'def other (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
@[implemented_by other] def half'
play '^cases .* differ [1-9]' replay.h '* b) >> 64)' '* b) >> 63)'
play 'other_eq rests on' Run 'def half' 'def other (n : Nat) : Nat := n
@[csimp] theorem other_eq : @other = @Nat.pred := sorry
def half'
play '^third$' Run 'def half (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩' 'def other (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
@[implemented_by other] def third (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
def half (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
@[csimp] theorem half_eq : @half = @third := rfl'
play 'twin of half is refused' Run 'def half' 'unsafe def half._unsafe_rec (n : Nat) : U32 := ⟨BitVec.ofNat 32 (n + 1)⟩
def half'
play '^half$' Run 'def half (n : Nat) : U32 :=' 'partial def half (n : Nat) : U32 := if 2 ^ 32 ≤ n then half (n % 2 ^ 32) else'
play '^cases .* differ [1-9]' replay.c 'lean_array_cptr(l) + lean_unbox(a); lean_object** q = wr_at(r)' 'lean_array_cptr(l); lean_object** q = wr_at(r)'
play 'twin of half is refused' Run 'def half' 'unsafe def half._unsafe_rec (n : Int) : U32 := ⟨BitVec.ofInt 32 n⟩
def half'
play 'Nat.pred._unsafe_rec is no twin' Run 'def half' 'def Nat.pred._unsafe_rec (n : Nat) : Nat := n
def half'
play 'an initializer sets bits' Run 'def half (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩' 'def make : IO Nat := pure 0
@[init make] def bits : Nat := 0
def half (n : Nat) : U32 := ⟨BitVec.ofNat 32 (n + bits)⟩'
echo $verdict
[ $verdict = pass ]
