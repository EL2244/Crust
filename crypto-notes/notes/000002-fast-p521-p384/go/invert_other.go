//go:build purego || !arm64

package fastp

func (md *modulus) useUnits(config string) { // avx2 or ifma
	if md.units = true; config == "avx2" {
		md.use30()
	} else {
		md.useLanes()
	}
}

func (md *modulus) inverseByUnits(x *words, public bool) words {
	if md.first30 != nil {
		return md.inverse30(x, public)
	}
	return md.inverseInLanes(x, public)
}
