# The language

The signers in this folder are written in a small imperative language embedded in Lean 4. Each program is a term of an inductive type. The security games use that same term as their party, C and Rust are printed from it, and it is the input to the lowering into machine code. The following sections explain how programs are written, what the two static checks require, what is proved about the printed code, and how the program logic is used to prove contracts. The definitions are split across [events](shared/all/lean/Lang/Base.lean), [syntax](shared/all/lean/Lang/Syntax.lean), [semantics](shared/all/lean/Lang/Sem.lean) and [the type check](shared/all/lean/Lang/Types.lean). [The proof file on machine code](../proofs/machine-code.md#1-the-language) states the erasure lemma and the step to binaries.

## Programs

The command `proc` of [Notation](shared/all/lean/Lang/Notation.lean) elaborates a readable form to a term of type `Proc`. Theorems and printers read the term, so the notation is not trusted. Files of programs open `Threshold.Lang.Notation`.

```
def zetas : Table := ⟨"zetas", .u32, #[...]⟩   -- a constant array is a plain Lean definition

proc mulq (a : u32) (b : u32) : u32 {          -- defines mulq : Proc
  let t : u64 := a * b;                        -- a new variable, in scope to the end of the block
  let u : u32 := t >> 18;                      -- narrowing is exact
  let m : u64 := u * 268697824;
  let h : u32 := m >> 33;
  let r : u64 := t - h * q;                    -- q is a Lean constant of type Nat
  return sel(r < q, r, r -% q);                -- last statement only
}
proc layer (a : mut u32[256]) (m : pub u8[]) (l : pub u64) {
  local t : sec u32[256];                      -- local arrays come first and start as zeros
  for j in 0..l { t[j] := addq(a[j], mulq(a[j + l], zetas[l])); }
  if l < 4 && m[0] == 1 { other(t, a[0 :+ 128], a2[256 * l :+ _]); } else { ... }
  xof shake256 t8[0 :+ 64] (m, a8[32 :+ 16]);  -- the output slice, then the parts of the input
  let b : u8 := reveal(t[0] & 1);  reveal out[0 :+ 48] := t8[0 :+ 48];
  commit(pub[off :+ n] := src[0 :+ n], sec);   -- commit, reply and stop: in entries only
  reply(out[0 :+ n], outsec[0 :+ 0]);  stop;
}
```

A Lean constant of type `Nat` is evaluated to a literal, and `#(term)` does the same for other terms. An array parameter marked `mut` is written, and one declared with `[]` has any length, which `len(m)` gives. A slice is a whole array `a` or `a[off :+ len]`, and `_` as the length of an argument is the size of the parameter. Nested calls are hoisted into temporaries. The hash functions are `shake256`, `shake128` and `cshake`.

### Words and operators

The words `u8`, `u16`, `u32` and `u64` are unsigned.

| Operators | Meaning |
|-|-|
| `+ - * <<` | exact: a result out of range is a fault, so the proof must exclude it |
| `+% -% *% <<%` | modulo $`2^w`$ at width $`w`$ |
| `& \| ^ ~ >> / %`, `mulhi`, `rotl` | bitwise operations, right shift, division and remainder, the upper half of a product, rotation |
| `< <= > >= == !=` | comparisons, with values 0 and 1 |
| `&&`, `\|\|` | join comparisons and evaluate both sides |
| `sel(c, a, b)` | `a` if `c` = 1 and `b` if `c` = 0; any other `c` is a fault |

Precedence is that of Rust. A shift or rotation by the width or more and a division by zero are faults, as is an access out of bounds. A signed value is a word modulo $`2^w`$ under the wrapping operators; [Arrays](shared/all/lean/Lang/Arrays.lean) has `enc (2 ^ w) z` and its rules.

The notation has these short forms.

| Form | Meaning |
|-|-|
| `+= -= ^= \|= &= +%= -%=`, `else if`, `(a b : u32)` | as usual |
| `reply(a)` | a reply with an empty secret part |
| `commit(pub, sec)` | a commit that writes nothing into `pub` first |
| `unroll i in 0..5 { }` | repeats the block with `i` a literal |
| `lit(T[3])` | an entry of a table as a literal |
| `a[f]` in the place of a slice | a field, with `def f : Nat × Nat := (off, len)` |
| `_` as the length of the source in `commit` and `reveal` | the length of the destination |

### Widths

The width of an operation is the larger of the widths of its operands and of the place that takes the result. For `mulhi`, `rotl` and comparisons only the operands count. Amounts of shifts and of `rotl` do not count. Indices, bounds, offsets and lengths are places of 64 bits, and `lowN(e)` computes `e` for a place of N bits.

Widening is silent. Narrowing is silent and exact, so the proof must show that the value fits. To truncate, a program writes `low8(e)`, `low16(e)` or `low32(e)`.

### Calls and loops

Calls copy slices in and out, and there is no recursion. An array that a call writes stands once among its arguments, and the output of an `xof` lies in another array than its input. A loop index is not assigned and lives only in its loop. The static bound on oracle queries ([Cost](shared/all/lean/Lang/Cost.lean)) is defined when each loop around an `xof` has a literal upper bound and the output of each `xof` has a literal length or lies in an array whose length is known statically.

### Entries and events

An entry is a procedure on six byte arrays and nothing else: `pub` and `sec`, the two parts of the store, which are `mut`, and `inp`, `msg`, `priv` and `coins`. The term `Proc.run ask emit p [pub, sec, inp, msg, priv, coins]` gives its events in any monad. Inputs must be bytes (below 256), and the caller of `Proc.run` sees to this.

`reveal` makes a value or a slice public. `commit(pub[off :+ n] := src[0 :+ n], sec)` makes the source public, writes it into `pub` and gives the event that replaces the store by `pub` and `sec`. The source has any label and is another array. `reply` sends a message with a public and a secret part, and `stop` ends the call. The statements `commit`, `reply` and `stop` stand in entries only, never in a called procedure.

In the programs of this folder a commit writes nothing to durable storage. Entries work in place, the store stays in the caller's memory, and the callback reads nothing and returns 1 ([D5 and D6](../specs/moulin-quorum.md#12-duties), [R3](../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller)).

## The type check

A label is `pub`, `sec` or absent. An unlabelled parameter follows the data of the call, so one procedure serves public and secret data. Labels of local variables and of unlabelled local arrays are inferred. Conditions of `if`, bounds of loops, indices, offsets, lengths, shift amounts and the operands of `/` and `%` must be public. The check is of the kind used for Jasmin code ([Almeida et al., 2024](https://eprint.iacr.org/2024/843), section 7), and [Barbosa et al., 2021](https://eprint.iacr.org/2019/1393) survey other tools.

Products at 64 bits (`*`, `*%`, `mulhi`) leak the upper halves of their operands, so a secret operand must be below $`2^{32}`$ by its form (`Expr.narrow`), as `x & 0xFFFF` is. The notation marks an operand that is not public as fitting into 32 bits if its width is at most 32 bits or if it is `x >> k` with `k` ≥ 32, and the proof must show that it fits. The forms `fit8(e)`, `fit16(e)` and `fit32(e)` set this mark by hand. The type check refuses all other secret operands.

## Printed C and Rust

The printers rest on a second static check, `Program.check` in [Wf](shared/all/lean/Lang/Wf.lean), on widths, scopes, aliasing and names. The C text is printed from a tree that has a semantics of its own, a model of the rules of C99 with an `int` of 32 bits and a type of 128 bits ([CDef](shared/all/lean/Lang/CDef.lean), [CStmt](shared/all/lean/Lang/CStmt.lean)). In this model a loop faults if its body changes the counter or the counter would wrap. The Rust text has a model of the same kind ([RDef](shared/all/lean/Lang/RDef.lean), [RStmt](shared/all/lean/Lang/RStmt.lean)). The following theorems are proved for all programs, in the namespace `Threshold.Lang`.

| Theorem | Statement |
|-|-|
| [`widths_sound`, `scopes_sound`](shared/all/lean/Lang/WfSound.lean) | Under the static check, values keep to their widths and variables to their scopes. |
| [`references_sound`](shared/all/lean/Lang/Heap.lean) | Under the static check, passing arrays by reference gives the same events. |
| [`C.printed_sound`](shared/all/lean/Lang/CRun.lean), [`Rust.printed_sound`](shared/all/lean/Lang/RRun.lean) | Under the static check, on byte strings shorter than $`2^{64}`$ on which the program does not fault, the printed tree has the events of the semantics, leakage apart. |
| [`C.printed_time`](shared/all/lean/Lang/CTime.lean), [`Rust.printed_time`](shared/all/lean/Lang/RTime.lean) | If the type check passes too, the printed tree leaks the same in two calls without fault, on equal public inputs and lengths, that reveal, commit and reply the same. |
| [`erase_follows`](shared/all/lean/Lang/Erase.lean) | On a call without fault, the erased run of a procedure that passes the type check has only the public inputs and the lengths, is given the public parts of reveals, commits and replies, and computes all leakage from them. |
| [`events_budget`](shared/all/lean/Lang/CostBudget.lean) | A call asks the oracles at most as often as its static bound says. |
| [`link_trace`](shared/all/lean/Lang/Link.lean) | Let the output of each `xof` have a literal length below $`2^{64}`$. With each `xof` replaced by a call of the sponge code, an entry has its events under Keccak, with leakage that depends on function and lengths in place of each hash call. |

The two theorems on time are relational, and say nothing for an entry whose reveals, commits and replies determine its secrets. The models of C and Rust, the printers and the compilers are trusted ([T7](../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller)).

Comparisons and `sel` are printed as functions with a value barrier. In C the barrier is left out on public operands and where the value is public anyway (conditions, indices, bounds, amounts), and in Rust in conditions of `if` only. This rests on the type check, which the printers [Gen](shared/all/lean/Lang/Gen.lean) and `MoulinProg.Keep` demand of the program: [Loud](shared/all/lean/Lang/Loud.lean) proves that all values that the C printer prints without a barrier are public. The coordinator's programs hold no secret, and their printer `CoordinatorProg.Plain` skips the check.

The type check binds the source only. A compiler may join narrow products into a wide one again; `sel(1, product, 0)` hides a product from it behind the barrier. Loops that must vectorize use shifts and masks in place of barriers, and a compiler may turn a product with a visible bit into a branch ([Pornin, 2025](https://eprint.iacr.org/2025/435), section 2, describes branches that compilers add). Compiled code is therefore traced, by [the leakage tools](kit/README.md).

## The program logic

Proofs about programs import `Lang.Logic`, and find lemmas in [Arrays](shared/all/lean/Lang/Arrays.lean), [ArraysMore](shared/all/lean/Lang/ArraysMore.lean), [ArraysNum](shared/all/lean/Lang/ArraysNum.lean) and [Words](shared/all/lean/Lang/Words.lean). Values are natural numbers. Arrays are `Vec = Array Nat`, with `rd`, `wr`, `slice`, `splice`, `zeros` and `Bnd a b` (all entries are below `b`).

### Contracts

[Contracts](shared/all/lean/Lang/LogicDef.lean) have three forms, and are stated for every oracle `O`.

| Contract | Meaning |
|-|-|
| `p.Does O [scalars] [arrays] fun r out => P` | no fault and no event; `r` is the result, and `out 0`, `out 1`, … are the arrays marked `mut`, in order |
| `p.Shows O xs as fun r out ms => P` | the same with the events `ms` (reveals) |
| `p.Gives O [pub, sec, ...] fun tr => P` | for an entry; `tr` holds all its events other than leakage, and `Proc.Gives.marks` leads to `marks O p ins` |

A contract named `p.spec` is applied by `vc` at each call of `p`. Facts on a table `T` are named `T.size : T.data.size = n` and `T.bnd : Bnd T.data b`.

```lean
theorem copy8.spec (O : Oracle) (d s : Vec) (h : d.size = s.size) : copy8.Does O [] [d, s] fun _ out => out 0 = s := by
  vc_start                               -- unfolds the procedure
  vc_for ∀ j, j < i → rd d j = rd s j    -- invariant before round i, in the names of the program
  · intro j hj; omega                    -- init
  · vc                                   -- step: runs the body; hypotheses lo_i, hi_i, sz_d, inv
    intro j hj; rw [rd_wr]; split
    · simp [*]
    · apply inv; omega
  · vc; exact vec_ext (by omega) fun j hj => inv j (by omega)   -- rest of the program
```

In an invariant, `d₀` is the value of `d` before the loop.

### Symbolic execution

The tactic `vc` runs statements until it meets a loop, a call with no usable `p.spec`, an `if` after which both branches go on, or the end. It introduces these names, and a newer `x` renames the older one to `x_0`, `x_1`, and so on.

| Statement | Names |
|-|-|
| `let x := e` | `x` and `hx : x = e`, and `bx` if `e` is not linear and a bound is found; variables, literals and bits are substituted |
| a call of `f` | the result, the new arrays (`a`, or `a'` for a slice), `sz_a` and `h_f` |
| `xof` | `a`, `sz_a`, `bnd_a` and `xof_a : a.toList = stream O d input n` |
| `if` | `hc` |

Side conditions (overflow, bounds, premises of contracts) are tried at once, first by intervals from `Bnd` facts and bounds in the context, then by `omega`. Those that fail are left as goals named `side` or `pre`, after the main goals. A `have` before `vc` can supply the missing fact, or the goals are closed afterwards.

Reads and slices pass through earlier writes when `omega` decides whether they hit. A hypothesis `C a ..` gives `C.size` and `C.bnd` if these theorems exist. A contract whose postcondition equates an output with a `slice`, `splice`, `wr`, `zeros` or a variable is substituted.

| Tactic | Use |
|-|-|
| `vc_for I`, `vc_forE I` | a loop with invariant `I`; the second for loops with events, where `I` may speak of `tr` and `tr₀` |
| `vc_unroll` | a loop with literal bounds, followed by `vc` |
| `vc_split` | both branches of an `if` |
| `vc_cut P`, `vc_cutE P` | replace the next statement by `P`, so that the rest of the program is not doubled |
| `vc_call thm` | an explicit contract, with ghost arguments |
| `vc_step n` | runs `n` statements |
| `vc!` | as `vc`, with terms substituted in place of names |
| `vc_side` | tries a side condition again |
| `vc_state` | shows all values |

Operators appear in goals in these forms.

| Program | Goal |
|-|-|
| `x << y`, `x >> y` | `x * 2 ^ y`, `x / 2 ^ y` |
| `x & (2^k - 1)` | `x % 2 ^ k` |
| a comparison | `bit p`, and bits join under `&`, `\|` and `^ 1` |
| `sel` on a bit | `if p then .. else ..` |
| `x -% y` | `(x + 2 ^ w - y) % 2 ^ w` |
