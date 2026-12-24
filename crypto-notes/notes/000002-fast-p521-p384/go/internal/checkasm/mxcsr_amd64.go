//go:build !purego

package checkasm

// SwapMXCSR sets the register and returns what it held.
func SwapMXCSR(next uint32) (old uint32)
