package checkasm

// Choose and Sum break rules that TestTraces checks. Choose moves from memory under a condition, Sum loads words in a loop.
func Choose(p *uint64, x uint64) uint64
func Sum(p *uint64, n int) uint64
