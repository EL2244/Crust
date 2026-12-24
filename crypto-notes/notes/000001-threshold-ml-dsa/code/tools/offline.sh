#!/usr/bin/env bash
# Shows that the tree builds and passes its checks from this repository and crates.io's packages alone. It copies the
# note, with the crate that it takes from note 000002, to a new folder, fetches the locked crates once, and runs
# check.sh with the network cut and an empty environment.
#
# Use: tools/offline.sh [CRATE...]    With no CRATE it checks both workspaces and calc/. It needs Linux and unshare.
set -u -o pipefail
note=$(cd "$(dirname "$0")/../.." && pwd)
# Cargo obeys .cargo/config.toml in each folder above a build. So the copy lies where no other user can write, and the
# run sees it as /srv, above which only the root folder stands.
cache=${XDG_CACHE_HOME:-$HOME/.cache}/threshold-ml-dsa
work=$(mkdir -p "$cache" && mktemp -d "$cache/offline.XXXXXX") || exit 3
seen=/srv
trap 'rm -rf "$work"' EXIT
[ ! -e /.cargo ] || { echo "the root folder holds .cargo"; exit 3; }
mkdir -p "$work/tree" "$work/home/.cargo" "$work/bin"
tar -C "$note" --exclude=target --exclude=.lake -cf - . | tar -C "$work/tree" -xmf - || exit 3
tar -C "$note/.." -cf - 000002-fast-p521-p384/code/{small/{Cargo.toml,asm,rust},parts} | tar -C "$work" -xmf - || exit 3
(cd "$work/tree/code" && cargo vendor -q --locked --versioned-dirs --respect-source-config \
  --sync "$work/tree/commonware/Cargo.toml" "$work/vendor" >/dev/null) || { echo "the crates could not be fetched"; exit 3; }
printf '[source.crates-io]\nreplace-with = "vendored"\n[source.vendored]\ndirectory = "%s"\n[net]\noffline = true\n' \
  "$seen/vendor" >"$work/home/.cargo/config.toml"

# The pinned toolchain, a C compiler, Python and the system's tools are all that the run can reach.
sysroot=$(cd "$work/tree/code" && rustc --print sysroot)
for tool in cc c++ gcc g++ ar as ld cmake make perl; do
  path=$(command -v $tool) && ln -s "$(readlink -f "$path")" "$work/bin/$tool"
done
printf '#!/bin/sh\nexec %s "$@"\n' "$(command -v python3)" >"$work/bin/python3" && chmod +x "$work/bin/python3"
cat >"$work/run.sh" <<END
[ "\$(tail -n +3 /proc/net/dev | wc -l)" -eq 1 ] || { echo "the network is not cut"; exit 3; }
ip link set lo up 2>/dev/null
mount --bind $work $seen && cd $seen || { echo "the copy could not be mounted"; exit 3; }
status=0
CARGO_TARGET_DIR=$seen/target bash $seen/tree/code/check.sh $* || status=1
if [ $# -eq 0 ]; then
  CARGO_TARGET_DIR=$seen/target-commonware bash $seen/tree/code/check.sh -C $seen/tree/commonware || status=1
  bash $seen/tree/code/check.sh calc || status=1
fi
exit \$status
END
cut=(unshare -mn)
[ "$(id -u)" -eq 0 ] || cut=(unshare -rmn)
touch "$work/start"
"${cut[@]}" env -i HOME="$seen/home" CARGO_HOME="$seen/home/.cargo" \
  PATH="$sysroot/bin:$seen/bin:/usr/bin:/bin:/usr/sbin:/sbin" "$BASH" "$work/run.sh"
status=$?
changed=$(find "$work/tree" -type f -newer "$work/start" | head -n 5)
[ -z "$changed" ] || { echo "the run wrote into the tree: $changed"; status=1; }
if [ $status -eq 0 ]; then echo "the offline run passed"; else echo "the offline run did not pass"; fi
exit $status
