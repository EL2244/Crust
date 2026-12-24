package fastp

// raw returns r ‖ s, in size bytes each, of a signature in DER, or nothing.
func raw(size int, der []byte) []byte {
	rs := make([]byte, 2*size)
	return rs[:readDER(rs, der)]
}

// readDER writes r and s to the halves of rs, which is zero, and returns len(rs). It takes the one encoding of two
// integers that are not negative, and returns 0 for all else.
func readDER(rs, der []byte) int {
	at, end := content(0x30, der, 0)
	r, next := integer(der, at)
	s, last := integer(der, next)
	size := len(rs) / 2
	if end != len(der) || next == 0 || last != end || next-r > size || last-s > size {
		return 0
	}
	copy(rs[size-(next-r):], der[r:next])
	copy(rs[2*size-(last-s):], der[s:last])
	return len(rs)
}

// integer is like content, for an integer that is not negative. It leaves out the zero in front.
func integer(der []byte, at int) (from, to int) {
	from, to = content(2, der, at)
	if from == to || der[from] > 127 || to-from > 1 && der[from] == 0 && der[from+1] < 128 {
		return 0, 0
	}
	if der[from] == 0 {
		from++
	}
	return from, to
}

// content says where the content of the element at der[at:] lies, if that has the tag and up to 255 bytes, or else 0, 0.
func content(tag byte, der []byte, at int) (from, to int) {
	if len(der)-at < 2 || der[at] != tag {
		return 0, 0
	}
	n := int(der[at+1])
	from = at + 2
	if n == 0x81 && from < len(der) && der[from] > 127 {
		n = int(der[from])
		from++
	} else if n > 127 {
		return 0, 0
	}
	if n > len(der)-from {
		return 0, 0
	}
	return from, from + n
}

// toDER returns the signature r ‖ s in DER.
func toDER(rs []byte) []byte {
	der := make([]byte, len(rs)+9)
	return der[:writeDER(der, rs)]
}

// writeDER writes the encoding to der, which is zero, and returns its length.
func writeDER(der, rs []byte) int {
	r, s := rs[:len(rs)/2], rs[len(rs)/2:]
	n, at := 4+shortest(r)+shortest(s), 2
	if n > 127 {
		der[1], at = 0x81, 3
	}
	der[0], der[at-1] = 0x30, byte(n)
	return writeInteger(der, writeInteger(der, at, r), s)
}

// writeInteger writes x to der[at:], and returns where it ends.
func writeInteger(der []byte, at int, x []byte) int {
	n := shortest(x)
	k := min(n, len(x))
	der[at], der[at+1] = 2, byte(n)
	copy(der[at+2+n-k:], x[len(x)-k:])
	return at + 2 + n
}

// shortest returns the number of bytes that x takes with its sign.
func shortest(x []byte) int {
	i := 0
	for i < len(x) && x[i] == 0 {
		i++
	}
	if i == len(x) || x[i] > 127 {
		return len(x) - i + 1
	}
	return len(x) - i
}
