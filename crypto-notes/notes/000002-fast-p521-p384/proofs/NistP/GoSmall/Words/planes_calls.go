// Written by planes.py. Do not edit.

package fastp

func touch_12_5_256(t *[3072]uint64, d *[5]uint16) uint64 { return touch(t[:], d[:], 12) }
func touch_12_5_512(t *[6144]uint64, d *[5]uint16) uint64 { return touch(t[:], d[:], 12) }
func touch_12_64_32(t *[384]uint64, d *[64]uint16) uint64 { return touch(t[:], d[:], 12) }
func touch_16_4_128(t *[2048]uint64, d *[4]uint16) uint64 { return touch(t[:], d[:], 16) }
func touch_16_8_256(t *[4096]uint64, d *[8]uint16) uint64 { return touch(t[:], d[:], 16) }
func touch_16_8_512(t *[8192]uint64, d *[8]uint16) uint64 { return touch(t[:], d[:], 16) }
func touch_16_64_32(t *[512]uint64, d *[64]uint16) uint64 { return touch(t[:], d[:], 16) }
func touch_18_6_128(t *[2304]uint64, d *[6]uint16) uint64 { return touch(t[:], d[:], 18) }
func touch_18_6_256(t *[4608]uint64, d *[6]uint16) uint64 { return touch(t[:], d[:], 18) }
func touch_18_7_256(t *[4608]uint64, d *[7]uint16) uint64 { return touch(t[:], d[:], 18) }
func touch_18_7_512(t *[9216]uint64, d *[7]uint16) uint64 { return touch(t[:], d[:], 18) }
func touch_18_87_32(t *[576]uint64, d *[87]uint16) uint64 { return touch(t[:], d[:], 18) }
func touch_20_8_256(t *[5120]uint64, d *[8]uint16) uint64 { return touch(t[:], d[:], 20) }
func touch_20_8_512(t *[10240]uint64, d *[8]uint16) uint64 { return touch(t[:], d[:], 20) }
func touch_20_87_32(t *[640]uint64, d *[87]uint16) uint64 { return touch(t[:], d[:], 20) }
func touch_22_8_256(t *[5632]uint64, d *[8]uint16) uint64 { return touch(t[:], d[:], 22) }
func touch_22_8_512(t *[11264]uint64, d *[8]uint16) uint64 { return touch(t[:], d[:], 22) }
func touch_22_87_32(t *[704]uint64, d *[87]uint16) uint64 { return touch(t[:], d[:], 22) }
