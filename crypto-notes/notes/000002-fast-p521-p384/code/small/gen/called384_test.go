package main

import (
	"crypto/elliptic"
	"math/big"
	"strings"
	"testing"
)

// smallWords384 counts the stores of words that differ from run to run and have, in all of three runs, 16 bits at most
// where an address has a 1 (see unlikeAddresses).
func smallWords384(text string) (count int) {
	var upper [3][]int64
	defer func() { scale384Of, upper384 = big.NewInt(3), nil }()
	for i := range upper {
		scale384Of, upper384 = new(big.Int).Rand(random, prime384), &upper[i]
		whole384(text, new(big.Int).Rand(random, elliptic.P384().Params().N))
	}
	near := func(x int64) bool { return (x+1<<16)&(1<<24-1) < 1<<17 }
	for i, a := range upper[0] {
		b, c := upper[1][i], upper[2][i]
		count += oneIf(!(a == b && b == c) && near(a) && near(b) && near(c))
	}
	return count
}

func TestCalled384(t *testing.T) {
	f := &file{print: printA64}
	times384A64(f)
	text := f.String()
	if n := smallWords384(text); n != 0 {
		t.Error(n, " small words")
	}
	for _, piece := range strings.Fields("first triple keep_calls rescale_calls pair_calls powers_calls scale_calls both_calls centre1") {
		before, rest, _ := strings.Cut(text, "Ltimes384_"+piece+":")
		wrong := before + "Ltimes384_" + piece + ":" + strings.Replace(rest, "bl Ltimes384_mul", "bl Ltimes384_plus", 1)
		refuses(t, "another entry", func() { whole384(wrong, nil) })
	}
	write := func(text string, spare ...int) func() {
		return func() {
			home := map[string]site{"a": {"x0", 0}, "v": {"x0", 48}, "r": {"sp", 0}}
			called384(&file{print: printA64, names: map[string]string{"mem": "sp"}}, "x", text, home, 1, spare)
		}
	}
	refuses(t, "no value", write("r = a*b"))
	refuses(t, "not tight", write("r = a*v"))
	refuses(t, "stands alone", write("r = a + half(a)"))
	refuses(t, "cannot write", write("r, b = a*a, a*a"))
	refuses(t, "cannot write", write("r := a + a"))
	refuses(t, "times 0", write("r = a + 0*a*a"))
	refuses(t, "no such call", write("r = nothing(a)"))
	refuses(t, "no place", write("r = (a*a + a)*(a*r + a)", 48)) // no square, which one place would do for
	refuses(t, "no such word", write("late: r = a*a"))
	refuses(t, "no place", write("b = a*a; c = a*b; r = b*c", 48))
	refuses(t, "no room", write("r = a*a", givenAt384))
	refuses(t, "<nil>", write("b = a*a; c = a*b; r = a*c", 48))
}
