#!/bin/bash
# closure.sh: Closure.lean refuses reductions that have no algorithm, also through a library or a game, and lists that do not fit the claims.
set -euo pipefail
cd "$(dirname "$0")/../.."; t=$PWD/tools; w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; mkdir -p $w/Sylvanite/Solution
l() { tools/lk env bash -c 'cd $0; LEAN_PATH=$0:$LEAN_PATH exec lean "$@"' $w "$@"; }
# passes RED ALLOW: with red of this type and value; the claim names red and a game that decides classically.
passes() { printf 'import Mathlib\nopen Classical\nnamespace Sylvanite\nnoncomputable def game (p : Prop) : Bool := decide p
noncomputable def mass (p : PMF Bool) : ENNReal := p true\nnoncomputable def red %s\ntheorem claim : game True = game True ∧ @red = @red := ⟨rfl, rfl⟩\n' "$1" > $w/Sylvanite/Solution/A.lean
  l Sylvanite/Solution/A.lean -o Sylvanite/Solution/A.olean || { echo "closure: selftest: does not compile: $1"; exit 1; }
  printf "$2" > $w/allow; l --run $t/Closure.lean allow Sylvanite.Solution.A > /dev/null 2>&1; }
good=': PMF (Fin 4) := PMF.uniformOfFintype _' list='root red\nfree PMF.uniformOfFintype Fin.fintype\ngame game\n'
passes "$good" "$list" && passes "$good" "${list/root red/type PMF}" || { echo "closure: selftest: a good pair is refused"; exit 1; }
plant() { ! passes "$@" || { echo "closure: selftest: accepted: $*"; exit 1; }; echo "closure: $*" >> ${PLANTS:-/dev/null}; }
plant '(f : Fin 4 → Bool) [Nonempty {x // f x}] : PMF {x // f x} := PMF.uniformOfFintype _' "$list"
u='(PMF.uniformOfFintype (Fin 4), '
plant "(p : PMF Bool) := ${u}@decide (1 / 2 < p true) (ENNReal.instLinearOrder.toDecidableLT _ _))" "$list"
plant "(p : PMF Bool) := ${u}(mass p : Option NNReal).isSome)" "$list"
plant "(f : Fin 4 → ℕ) (s : Set (Fin 4)) (h : s.Nonempty) := ${u}Function.argminOn f s h)" "$list"
plant "(f : Fin 4 → Bool) := ${u}@decide (f = fun _ => false) (Fintype.decidablePiFintype _ _))" "$list"
plant "(p : Prop) := ${u}game p)" "$list"
plant "$good" "${list/game game/}"
plant "$good" "${list}free PMF.bind\n"
plant "$good" "${list}root mass\n"
plant "(p : Prop) : PMF (Fin 4) := if game p then PMF.uniformOfFintype _ else PMF.uniformOfFintype _" "${list/root red/type PMF}"
echo "closure: selftest OK"
