#!/bin/bash
# translate.sh [--check | --sums] [PROJECT]: writes FOLDER/{Types,Funs}.lean, outside.txt and sources.txt in PROJECT (default: this folder) from the
# crate that each file PROJECT/translate*.txt names. With --check it writes nothing and fails on any difference.
# With --sums it only compares the sources that were read with their stored sums, which leave out lines of comments and tests.
# Otherwise charon and aeneas must be on PATH; README.md names their commits.
#
# Charon reads a copy of the workspace, with overflow checks on. The copy of the crate gets one empty function for
# each module name, so that Aeneas gives no variable such a name. Comments lose their line numbers.
set -euo pipefail
check=; case ${1:-} in --check | --sums) check=$1; shift ;; esac
project=$(realpath "${1:-$(dirname "$0")}")
translate() (
  get() { sed -n "s/^$1 //p" "$list"; }
  workspace=$(realpath "$project/$(get workspace)") crate=$(get crate) module=$(get folder)
  notes=$(realpath "$project/../../..")
  sums() {
    grep -ho "Source: '[^/][^']*" "$1"/{Types,Funs}.lean | cut -c10- | LC_ALL=C sort -u | while read -r file; do
      from=$workspace; [ -e "$from/$file" ] || from=$notes # a crate of another note
      sum=$(sed '/^#\[cfg(test)\]$/{N;/mod tests {/,$d}; /^ *\/\//d' "$from/$file" | sha256sum | cut -c1-64)
      echo "$sum  $file"
    done
  }
  if [ "$check" = --sums ]; then sums "$project/$module" | diff "$project/$module/sources.txt" -; exit; fi
  work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
  copy=$work/notes/$(realpath --relative-to="$notes" "$workspace")
  mkdir -p "$copy"
  for note in "$notes"/*; do [ -e "$work/notes/${note##*/}" ] || ln -s "$note" "$work/notes/"; done
  (cd "$workspace"; cp -r Cargo.toml Cargo.lock crates "$copy")
  cd "$copy"
  flags=(); lib=crates/$crate/src/lib.rs
  for name in $(sed -n 's/^\(pub \)\?mod \([a-z_0-9]*\);/\2/p' $lib) core alloc tf_core; do
    printf '#[charon::rename("%s")]\nfn reserved_%s() {}\n' $name $name >> $lib
    flags+=(--start-from crate::reserved_$name)
  done
  for kind in start-from opaque include exclude; do
    while read -r item; do flags+=(--$kind "$item"); done < <(get $kind)
  done
  CARGO_TARGET_DIR=$work/target CARGO_BUILD_BUILD_DIR=$work/target/build RUSTFLAGS='-Ctarget-feature=+aes,+pclmulqdq,+avx2 -Awarnings' \
    charon cargo --preset=aeneas --sysroot default --abort-on-error "${flags[@]}" --dest-file "$work/$crate.llbc" \
    '--rustc-arg=-Zcrate-attr=feature(register_tool)' '--rustc-arg=-Zcrate-attr=register_tool(charon)' \
    -- -q --lib -p $crate --locked --target x86_64-unknown-linux-gnu --config profile.dev.opt-level=0 \
    --config profile.dev.debug-assertions=false --config profile.dev.overflow-checks=true
  aeneas -backend lean -dest "$work/lean" -subdir $module -split-files -filter-trait-methods -all-computable -no-progress-bar \
    -sequential -abort-on-error "$work/$crate.llbc" > "$work/log" || { cat "$work/log"; exit 1; }
  cd "$work/lean/$module"
  sed -i "s/', lines [0-9:-]*/'/; s|'$work/notes/|'|" Types.lean Funs.lean
  # The items outside the crate, each of which has a model.
  cat TypesExternal_Template.lean FunsExternal_Template.lean | tr '\n' ' ' | grep -oE ' axiom +[^ ]+' | awk '{print $2}' > outside.txt
  sums . > sources.txt
  for file in Types.lean Funs.lean outside.txt sources.txt; do
    if [ -n "$check" ]; then diff "$project/$module/$file" $file; else cp $file "$project/$module/"; fi
  done
  echo "translate: $crate ${check:+equals the tree}"
)
for list in "$project"/translate*.txt; do translate; done
