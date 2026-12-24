//go:build !purego

package checkasm

// DIT reads the register, on processors that have it.
func DIT() uint64
