//go:build !purego

package fastp

func chainsOf(f field) chains {
	switch f := f.(type) {
	case *trios:
		return f
	case *words384:
		return f
	}
	return unnamed(f)
}
