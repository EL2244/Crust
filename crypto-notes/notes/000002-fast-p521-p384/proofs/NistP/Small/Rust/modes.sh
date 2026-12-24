#!/bin/bash
# modes.sh CODE: the builds that unwind and that abort give the same texts after the passes below, but for names, nounwind, uwtable, and the scopes of accesses and weights of branches
# (not for vec.rs, whose drops are laid out in other ways)
set -eo pipefail; c=$(realpath $1); cd "$(dirname "$0")"; t=$(mktemp -d); opt=$(ls $(rustc +${TC:-1.89.0} --print sysroot)/lib/rustlib/*/bin/opt)
for b in "asm x86_64 driver.rs" "asm aarch64 driver.rs" "plain x86_64 driver.rs" "asm x86_64 ../Cpu/small.rs" "asm aarch64 ../Cpu/small.rs" "plain x86_64 ../Cpu/small.rs"; do set -- $b; for m in unwind abort; do
  PANIC=$m PORTABLE=$1 python3 lower.py $c $2-unknown-linux-gnu $t/a.ll $3
  sed -E 's/anon\.[0-9a-f]{32}/anon/g; s/Cs[0-9A-Za-z]+_5fastp/fastp/g; s/ personality ptr @rust_eh_personality//; /^declare .*@rust_eh_personality/d' $t/a.ll |
    $opt -S -passes='function(simplifycfg,sroa,early-cse,instsimplify,dce,simplifycfg),globaldce' | python3 -c '
import re, sys
t = sys.stdin.read()
node = dict(re.findall(r"(?m)^(?:attributes )?([#!]\d+) = (.*)$", t))
t = re.sub(r"(?m), !(alias.scope|noalias|prof|srcloc) !\d+|^(attributes|!|;|.*noalias.scope.decl).*| +; .*", "", t)
t = re.sub(r"(?<= )[#!]\d+", lambda m: node[m[0]].replace("nounwind ", "").replace("uwtable ", "").replace("{ }", ""), t)
for f in re.split(r"(?m)^(?=define |declare )", t):      # blocks in the order in which they are reached, values numbered as they occur
    head, *l = re.split(r"(?m)^(?=(?:\"[^\"\n]*\"|[-\w.$]+):)", f)
    if not l or not head.startswith("define"): print(head); continue
    blocks, order, names = {"%" + re.match(r"\"[^\"]*\"|[-\w.$]+", b)[0]: b for b in l}, [], {}
    todo = [next(iter(blocks))]
    while todo:
        if (b := todo.pop()) not in order: order.append(b); todo += reversed(re.findall(r"label (%\"[^\"]*\"|%[-\w.$]+)", blocks[b]))
    text = head + "".join("%" + blocks[b].replace("}\n", "") for b in order)
    print(re.sub(r"%\"[^\"]*\"|%[-\w.$]+", lambda m: names.setdefault(m[0], f"%{len(names)}"), text))
' | sed 's/ *$//' | grep -v '^$' > $t/$m; done
  echo "$b: $(wc -l < $t/abort) lines, $(diff $t/unwind $t/abort | grep -c '^[<>]') differ"; cmp -s $t/unwind $t/abort; done; rm -r "$t"
