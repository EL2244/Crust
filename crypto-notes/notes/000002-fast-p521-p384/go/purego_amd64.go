//go:build purego

package fastp

func init() { clearRegisters = zeroArguments }

// zeroArguments zeroes the registers in which Go passes arguments: nine general ones, and X0 to X14, which TestRegisters
// sees. Like zeroRegistersAmd it has no check of the stack.
//
//go:nosplit
func zeroArguments() { crowd(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) }

// crowd has more variables than arguments, so that the compiler takes the other registers too (TestDumps).
//
//go:noinline
func crowd(a, b, c, d, e, f, g, h, i uint64, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ float64) uint64 {
	j, k, l, m := a, a, a, a
	for a != 0 {
		a, b, c, d, e, f, g, h, i, j, k, l, m = a-1, b+a, c+b, d+c, e+d, f+e, g+f, h+g, i+h, j+i, k+j, l+k, m+l
	}
	return b + c + d + e + f + g + h + i + j + k + l + m
}
