#!/bin/bash
# decisions-selftest.sh: checks that decisions.py refuses planted decisions, each at its line.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd); w=$(mktemp -d); cd "$root"
git ls-files -co --exclude-standard Cargo.toml Cargo.lock rust-toolchain.toml code tools | tar cf - --ignore-failed-read -T - | tar xf - -C $w
cd "$w"; git init -q .
sed -i '/^build /{/x86.*bins\|wasm --all-features/!d}' tools/coverage/base.list  # two builds are enough here
tools/coverage/decisions.py > good 2>&1 || true
# plant FILE SED MESSAGE [ARGUMENT]: the message must be new, whatever the tree itself is refused for.
plant() { cp $1 keep; sed -i "$2" $1; ! cmp -s $1 keep || { echo "decisions selftest: changes nothing: $2"; exit 1; }
  if tools/coverage/decisions.py ${4:-} > log 2>&1 || ! grep -q "^decisions: .*$3" <(grep -vxFf good log); then echo "decisions selftest: not refused with '$3': $2"; tail -5 log; exit 1; fi
  echo "$2" >> ${PLANTS:-/dev/null}; cp keep $1; rm keep; }
c=code/sylvanite/src/tokens/steps.rs h=code/sylvanite/src/tokens/client.rs a=code/sylvanite/src/api.rs t=code/wasm/js/src/client.ts
at='s/^ *let io = desk::start::.*/'
plant $c "$at"'if now == 7 { return Io::Count(0); }\n&/' 'branch.*now == 7'
plant $c "$at"'let now = now + self.0.clerk.began;\n&/' 'peek.*self.0.clerk.began'
plant $c "$at"'let now = now + self.0.client.memory.loaded.len() as u64;\n&/' 'peek.*memory.loaded'
plant $c "$at"'let now = Some(now).filter(|_| now != 1).unwrap_or(0);\n&/' 'filter'
plant $c "$at"'macro_rules! m { ($x:expr) => { $x \&\& true } }\nlet now = m!(now > 1) as u64;\n&/' 'now > 1'
plant $c "$at"'static N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);\n&/' 'static N'
plant $c '$a pub struct Seen {\n    pub visits: u64,\n}' 'field.*visits'
plant $h 's/^ *self.steps.renew(op, .*/&\nlet _ = now();/' 'calls .*now'
plant $h 's/^ *self.steps.renew(op, .*/&\nlet _ = fs::metadata("x");/' 'metadata'
plant $h 's/^ *self.steps.renew(op, .*/&\nself.list = Vec::new();/' 'write'
plant $a 's/^ *let longest = .*/&\nif self.0.0.inputs_ok(0, 0) { return Err(Error::Fault); }/' 'inputs_ok(0, 0)'
plant code/wasm/src/client.rs 's/^ *let now = a.number()?;/&\nlet now = now.max(5);/' 'Ord::max'
at='s/^ *let detail = "".*/&\n'
plant $t "$at"'if (field == 7) field = 0;/' 'field == 7'
plant $t "$at"'field += localStorage.length;/' 'localStorage'
plant $t "$at"'const seen = this.handle;/' 'this.handle'
plant $t "$at"'void this.get(detail, 1);/' 'calls TokenClient.get'
plant $t "$at"'const g = (globalThis as any).navigator;/' 'untyped navigator'
plant $t '$a let visits = 0;' 'variable.*visits'
plant $t '$a export const s = `a\nfetch(1)`;' 'text.*fetch(1)'
plant code/wasm/js/src/engine.ts 's/handle.length == 24/handle.length == 25/' 'length == 25'
l=tools/coverage/decisions
plant $l/tokens.allow '0,/^io /s//state nobody /' 'needs a class'
plant $l/tokens.allow '0,/^io /s//host /' 'need a note'
plant $l/scope.allow '$a server sylvanite::nothing' 'matches nothing'
rm -rf "$w"; echo "decisions: selftest OK"
