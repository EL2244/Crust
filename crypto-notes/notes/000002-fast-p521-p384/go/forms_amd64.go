//go:build !purego

package fastp

func chainsOf(f field) chains {
	switch f := f.(type) {
	case *planes:
		return f
	case *pairs:
		return f
	}
	return unnamed(f)
}
