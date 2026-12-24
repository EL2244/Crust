//go:build !purego

package fastp

// These units are in avx2_amd64.s. They do what the functions of division30.go with the suffix Generic do, for passes
// ≥ 1, public 0 or 1 and least ≤ 3·2^30. Of the matrix only the low halves count. divide30 reads its first words before
// the update, and so wants the matrix that changes nothing.

//go:noescape
func divide30(s *division30, passes, public int)

//go:noescape
func update30(s *division30, least uint64)
