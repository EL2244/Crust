# Read by every run.sh below this folder.
# It stops at the first failure, works in the folder of run.sh and gives a scratch folder $B.
#   keep FILE COMMAND..   writes what COMMAND prints to out/FILE, once COMMAND has succeeded
#   vary FILE COMMAND..   the same, for output that depends on the clock, the processor or the compiler
#   needs FEATURE..       ends the run with a line unless the host is x86-64 Linux with these features of /proc/cpuinfo
# With CHECK=1 nothing is written: keep fails if the output differs from out/FILE, and vary prints the difference.
[ -n "$BASH_VERSION" ] || exec bash "$0" "$@"
set -eEu -o pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"; mkdir -p out; OUT=$PWD/out
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT; trap 'echo "$0: failed: ${keep_to:-$BASH_COMMAND}" >&2' ERR
keep() {
    local keep_to=$OUT/$1; shift; "$@" > "$B/.new"
    if [ -z "${CHECK:-}" ]; then cat "$B/.new" > "$keep_to"; else diff "$keep_to" "$B/.new" >&2; fi
}
vary() {
    local keep_to=$OUT/$1; shift; "$@" > "$B/.new"
    if [ -z "${CHECK:-}" ]; then cat "$B/.new" > "$keep_to"; else diff "$keep_to" "$B/.new" || :; fi
}
needs() {
    local w; [ "$(uname -sm)" = "Linux x86_64" ] || { echo "skipped: needs x86-64 Linux"; exit 0; }
    for w in "$@"; do grep -q -w "$w" /proc/cpuinfo || { echo "skipped: needs a processor with $w"; exit 0; }; done
}
