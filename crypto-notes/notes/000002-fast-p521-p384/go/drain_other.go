//go:build !amd64 || purego

package fastp

// Units on amd64 (cpu_amd64.go).

func drain(*uint64)       {}
func drainSlowly(*uint64) {}
