// Package probe reads the core's clock from a chain of dependent additions.
package probe

const Cycles = 600 // in a reading of Clock

func Chain(n int) // 50 n cycles
func Ticks() int64
func timed(n int) int64
func Clock() float64 { a := timed(2); return float64(timed(14) - a) }
