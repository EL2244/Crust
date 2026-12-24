//go:build purego || !(amd64 || arm64)

package fastp

func chainsOf(f field) chains { return unnamed(f) }
