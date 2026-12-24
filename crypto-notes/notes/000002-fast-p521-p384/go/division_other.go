//go:build !amd64 || purego

package fastp

// No config uses these here. Calls through variables would move a division to the heap.

func divide(s *division, passes, public int) { divideGeneric(s, passes, public) }
func update(s *division, least uint64)       { updateGeneric(s, least) }

func divide30(s *division30, passes, public int) { divide30Generic(s, passes, public) }
func update30(s *division30, least uint64)       { update30Generic(s, least) }
