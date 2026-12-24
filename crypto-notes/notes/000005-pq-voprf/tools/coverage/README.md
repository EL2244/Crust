# Coverage lists

Each function, file and dependency under code/ is given a class. Unless a function is a derived impl, its class is proved, untranslated or test. The classes come from the `*.list` files in this directory. run.py checks them against what the compiler sees of the code and writes results/coverage.md.

A name takes the form in which run.py prints it: `crate::module::f`, `crate::module::Type::f`, `crate::module::Type/Trait::f`, or, for a function that no build compiles, `file:f`. `f~2` picks out the second impl with that name. Braces, as in `{a,b}`, are expanded. An entry with one part per theorem is matched to the theorems in order. Anything after `#` is printed in results/coverage.md as the note.

| Line | Meaning |
|---|---|
| `import MODULE` and `proved MARK : THEOREMS : ENTRIES # claim` | Names from Lean. Each theorem states what each entry computes, and everything that the entries call counts as proved |
| `shim KIND NAMES # why` | Untranslated code, trusted. KIND is one of randomness, ffi, dispatch, erasure, accessor, io, barrier, format, external (a call to an outside crate), logic (decisions or computation that no theorem covers). Wildcards are not accepted |
| `test GLOBS` | Tests, demos and benchmarks, given as names or files. Proved code and code on a `shim` line may not call them |
| `file CLASS PATH # use` | A non-Rust file, or a build script |
| `unbuilt FILE HASH # why`, `foreign FILE WORD # why` | Code behind a cfg that none of the builds satisfies; `extern` blocks, `include!`, `global_asm!` and similar constructs. run.py prints the line |
| `crate NAME # use` | An outside crate named by a crate in the workspace |

Translated code not reached by any theorem is refused, unless it is a derived impl or a literal constant or is listed on a `shim format` or `test` line.

## Decisions in the untranslated client code

The privacy theorems for clients are stated for translated state machines. What matters in the untranslated code around those machines is therefore the set of places where that code could act on a client's history. decisions.py lists all of these places: every branch, comparison, field, static, changed variable, inspection of translated state, outside call, and call of a function that performs I/O, and in TypeScript, where a new name can hide an old one, every statement and declaration. It reads the TypeScript through the compiler's own syntax tree and type checker. It refuses any such line that has no class in decisions/*.allow, where classes are written in the format `CLASS note | function | line`. scope.allow records the files that are read, the server-only code, and the outside functions that make no choices.

| Class | What the line is or depends on |
|---|---|
| config, input, action, clock | the settings; the argument or answer just received; the action returned by translated code; a clock reading that is passed on |
| io, error, format, erase, cpu | a read, write or request; an error's name or text; encoding; erasure; the processor |
| machine | the translated code's state, kept or passed as a whole |
| host NOTE | storage or locks that the games model |
| outside NOTE | persistent state that no game models |
