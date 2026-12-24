# the other addresses at which hw places its memory (BASE; the default is 20000000)
BASES="ffffe000 ffefe000 1fffff000 2aaa55500000 555aaaa00000 6f5a5a5a0000"
[ "$(uname -m)" != aarch64 ] || BASES="$BASES aaaa55500000 f5a5a5a00000"
