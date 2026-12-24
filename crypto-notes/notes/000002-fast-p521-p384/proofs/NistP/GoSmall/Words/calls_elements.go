// Written by elements.py. Do not edit.

package fastp

func put384_1(x *element384, t *[6]uint64) { x.put(t[:], 1) }
func put384_4(x *element384, t *[21]uint64) { x.put(t[:], 4) }
func put521_1(x *element521, t *[9]uint64) { x.put(t[:], 1) }
func put521_4(x *element521, t *[33]uint64) { x.put(t[:], 4) }
func scan384_32(z *element384, t *[192]uint64, index uint64) { z.scan(t[:], index) }
func scan384_64(z *element384, t *[384]uint64, index uint64) { z.scan(t[:], index) }
func scan521_16(z *element521, t *[144]uint64, index uint64) { z.scan(t[:], index) }
func scan521_32(z *element521, t *[288]uint64, index uint64) { z.scan(t[:], index) }
func scan521_64(z *element521, t *[576]uint64, index uint64) { z.scan(t[:], index) }
func pick384_4(x, n *element384, t *[48]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick521_4(x, n *element521, t *[72]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick384_32(x, n *element384, t *[384]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick384_128(x, n *element384, t *[1536]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick384_256(x, n *element384, t *[3072]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick384_512(x, n *element384, t *[6144]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick521_32(x, n *element521, t *[576]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick521_128(x, n *element521, t *[2304]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick521_256(x, n *element521, t *[4608]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
func pick521_512(x, n *element521, t *[9216]uint64, digit uint64) { x.pick(n, t[:], uint16(digit)) }
