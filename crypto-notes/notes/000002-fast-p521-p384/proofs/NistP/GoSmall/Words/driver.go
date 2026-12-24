// Written by driver.py. Do not edit.

package fastp

var p384m = modulus{m:words{0xffffffff, 0xffffffff00000000, 0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0}, size:6, inv:0x100000001, limbs:limbs{6148914692668172970, 6533221836532307285, 6533221859438799786, 6533221859438799530, 6533221859438799530, 6533221859438799530, 6148914691242109610, 6148914691236517205, 6148914691236517205}, negated:limbs{6533221858007143764, 6148914714143009450, 6148914691236516949, 6148914691236517205, 6148914691236517205, 6148914691236517205, -6148914691242109611, 6148914691236517205, 6148914691236517205}, count:7, start:limbs{6148914691236517141, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205}, passes:15}
var n384m = modulus{m:words{0xecec196accc52973, 0x581a0db248b0a77a, 0xc7634d81f4372ddf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0}, size:6, inv:0x6ed46089e88fdc45, limbs:limbs{6465282576110091302, 6121955888193282811, 6203942276309748237, 6533221859438799139, 6533221859438799530, 6533221859438799530, 6148914691242109610, 6148914691236517205, 6148914691236517205}, negated:limbs{6216853974565225432, 6560180662482033924, 6478194274365568498, 6148914691236517596, 6148914691236517205, 6148914691236517205, -6148914691242109611, 6148914691236517205, 6148914691236517205}, count:7, start:limbs{6280700633931547893, 6823461666662145907, 5988261572568498601, 6148914691236504684, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205}, passes:15}
var p521m = modulus{m:words{0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ff}, size:9, inv:0x1, limbs:limbs{6533221859438799530, 6533221859438799530, 6533221859438799530, 6533221859438799530, 6533221859438799530, 6533221859438799530, 6533221859438799530, 6533221859438799530, 6148913958228765354}, negated:limbs{6148914691236517204, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, -6148913958228765355}, count:9, start:limbs{6148914691236517141, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205, 6148914691236517205}, passes:20}
var n521m = modulus{m:words{0xbb6fb71e91386409, 0x3bb5c9b8899c47ae, 0x7fcc0148f709a5d0, 0x51868783bf2f966b, 0xfffffffffffffffa, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ff}, size:9, inv:0x1d2f5ccd79a995c7, limbs:limbs{6789988203260359004, 6776174566370783166, 6436802350600455534, 6714144285906952873, 6533221859439084755, 6533221859438799530, 6533221859438799530, 6533221859438799530, 6148913958228765354}, negated:limbs{5892148347414957730, 5905961984304533569, 6245334200074861201, 5967992264768363862, 6148914691236231980, 6148914691236517205, 6148914691236517205, 6148914691236517205, -6148913958228765355}, count:9, start:limbs{6148914691236517205, 5892148347414957730, 5905961984304533569, 6245334200074861201, 5967992264768363862, 6148914691236231980, 6148914691236517205, 6148914691236517205, 6148914691236517205}, passes:20}
var public384x5x8 = shape{columns: 5, teeth: 77, count: 8, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x8000000000000000, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6b26, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x8000000000000000, 0x0, 0x0, 0x0}}
var secret384x4x16 = shape{columns: 4, teeth: 96, count: 16, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6b36, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var public384x64x1 = shape{columns: 64, teeth: 6, count: 1, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6b46, 0x53f2f926dba7ac41, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var secret384x64x1 = shape{columns: 64, teeth: 6, count: 1, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6b46, 0x53f2f926dba7ac41, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var public384x8x5 = shape{columns: 8, teeth: 48, count: 5, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6a46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var secret384x8x8 = shape{columns: 8, teeth: 48, count: 8, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6a46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var secret384x8x7 = shape{columns: 8, teeth: 48, count: 7, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6a46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var public384x4x12 = shape{columns: 4, teeth: 96, count: 12, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6b36, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var secret384x4x14 = shape{columns: 4, teeth: 96, count: 14, offset: words{0x8989f34a999d6b46, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, started: words{0x8989f34a999d6b36, 0x53f2f926dba7ac42, 0x1c4e593f05e46910, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}}
var public521x7x8 = shape{columns: 7, teeth: 75, count: 8, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0xf00}, started: words{0xa2482470b763cd7b, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0xf00}}
var secret521x6x16 = shape{columns: 6, teeth: 87, count: 16, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}, started: words{0xa2482470b763cdbb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}}
var public521x87x1 = shape{columns: 87, teeth: 6, count: 1, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}, started: words{0xa2482470b763cdfb, 0xe2251b23bab1dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}}
var secret521x87x1 = shape{columns: 87, teeth: 6, count: 1, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}, started: words{0xa2482470b763cdfb, 0xe2251b23bab1dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}}
var public521x8x7 = shape{columns: 8, teeth: 66, count: 7, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x7f00}, started: words{0xa2482470b763ccfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x7f00}}
var secret521x8x10 = shape{columns: 8, teeth: 66, count: 10, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x7f00}, started: words{0xa2482470b763ccfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x7f00}}
var public521x6x10 = shape{columns: 6, teeth: 87, count: 10, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}, started: words{0xa2482470b763cdbb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}}
var secret521x6x13 = shape{columns: 6, teeth: 87, count: 13, offset: words{0xa2482470b763cdfb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}, started: words{0xa2482470b763cdbb, 0xe2251b23bb31dc28, 0x4019ff5b847b2d17, 0xd73cbc3e206834ca, 0x2, 0x0, 0x0, 0x0, 0x100}}
var curve384 = curve{bits: 384, size: 48, half: words{0x0, 0x0, 0x0, 0x0, 0x0, 0x8000000000000000, 0x0, 0x0, 0x0}, rr: words{0x2d319b2419b409a9, 0xff3d81e5df1aa419, 0xbc3e483afcb82947, 0xd40d49174aab1cc5, 0x3fb05b7a28266895, 0xc84ee012b39bf21, 0x0, 0x0, 0x0}, b: words{0x2a85c8edd3ec2aef, 0xc656398d8a2ed19d, 0x314088f5013875a, 0x181d9c6efe814112, 0x988e056be3f82d19, 0xb3312fa7e23ee7e4, 0x0, 0x0, 0x0}, n: &n384m}
var curve521 = curve{bits: 521, size: 66, half: words{0xfdc0000000000000, 0x14512412385bb1e6, 0x8bf1128d91dd98ee, 0x65200cffadc23d96, 0x16b9e5e1f10341a, 0x0, 0x0, 0x0, 0x0}, rr: words{0x137cd04dcf15dd04, 0xf707badce5547ea3, 0x12a78d38794573ff, 0xd3721ef557f75e06, 0xdd6e23d82e49c7db, 0xcff3d142b7756e3e, 0x5bcc6d61a8e567bc, 0x2d8e03d1492d0d45, 0x3d}, b: words{0xef451fd46b503f00, 0x3573df883d2c34f1, 0x1652c0bd3bb1bf07, 0x56193951ec7e937b, 0xb8b489918ef109e1, 0xa2da725b99b315f3, 0x929a21a0b68540ee, 0x953eb9618e1c9a1f, 0x51}, n: &n521m}
var planes384 = format{p: modulus{m: words{0xffffffff, 0xffffffff00000000, 0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0}, size: 0, inv: 0x0, limbs: limbs{0, 0, 0, 0, 0, 0, 0, 0, 0}, negated: limbs{0, 0, 0, 0, 0, 0, 0, 0, 0}, count: 0, start: limbs{0, 0, 0, 0, 0, 0, 0, 0, 0}, passes: 0}, at: []int{0, 48, 96, 144, 192, 240, 288, 336}, order: []int{0, 1, 2, 3, 4, 5, 6, 7}, mask: [11]uint64{0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0x0, 0x0, 0x0}, fold: [11]uint64{0xffff00000001, 0xffffffffffff, 0x100000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, bias: [11]uint64{0x20002fffffffd, 0x1fffffffffffe, 0x2fffcfffffffb, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd, 0x0, 0x0, 0x0}}
var planes521 = format{p: modulus{m: words{0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ff}, size: 0, inv: 0x0, limbs: limbs{0, 0, 0, 0, 0, 0, 0, 0, 0}, negated: limbs{0, 0, 0, 0, 0, 0, 0, 0, 0}, count: 0, start: limbs{0, 0, 0, 0, 0, 0, 0, 0, 0}, passes: 0}, at: []int{0, 379, 237, 95, 474, 332, 190, 48, 427, 285, 143}, order: []int{0, 7, 3, 10, 6, 2, 9, 5, 1, 8, 4}, mask: [11]uint64{0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff}, fold: [11]uint64{0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}, bias: [11]uint64{0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe}}
var reducer384 = modulus{m: words{0xffffffff, 0xffffffff00000000, 0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0}}
var reducer521 = modulus{m: words{0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ff}}

func inverse_p384m(z, x *words)       { *z = p384m.inverseGeneric(x, false) }
func inversePublic_p384m(z, x *words) { *z = p384m.inverseGeneric(x, true) }
func updateExact_p384m(a, b *limbs, t *matrix) { p384m.update(a, b, *t, 0) }
func updateMod_p384m(a, b *limbs, t *matrix)   { p384m.update(a, b, *t, p384m.inv) }
func inverse_n384m(z, x *words)       { *z = n384m.inverseGeneric(x, false) }
func inversePublic_n384m(z, x *words) { *z = n384m.inverseGeneric(x, true) }
func updateExact_n384m(a, b *limbs, t *matrix) { n384m.update(a, b, *t, 0) }
func updateMod_n384m(a, b *limbs, t *matrix)   { n384m.update(a, b, *t, n384m.inv) }
func inverse_p521m(z, x *words)       { *z = p521m.inverseGeneric(x, false) }
func inversePublic_p521m(z, x *words) { *z = p521m.inverseGeneric(x, true) }
func updateExact_p521m(a, b *limbs, t *matrix) { p521m.update(a, b, *t, 0) }
func updateMod_p521m(a, b *limbs, t *matrix)   { p521m.update(a, b, *t, p521m.inv) }
func inverse_n521m(z, x *words)       { *z = n521m.inverseGeneric(x, false) }
func inversePublic_n521m(z, x *words) { *z = n521m.inverseGeneric(x, true) }
func updateExact_n521m(a, b *limbs, t *matrix) { n521m.update(a, b, *t, 0) }
func updateMod_n521m(a, b *limbs, t *matrix)   { n521m.update(a, b, *t, n521m.inv) }
func setBytes33(w *words, b *[33]byte)  { w.setBytes(b[:]) }
func setBytes48(w *words, b *[48]byte)  { w.setBytes(b[:]) }
func setBytes66(w *words, b *[66]byte)  { w.setBytes(b[:]) }
func fillBytes48(w *words, b *[48]byte) { w.fillBytes(b[:]) }
func fillBytes66(w *words, b *[66]byte) { w.fillBytes(b[:]) }
func setLimbs(w *words, l *limbs) { w.setLimbs(l) }
func halve(w *words) { w.shiftRight(1) }
func xorInner(b *[128]byte, k *[64]byte) { xorPad(b, k, 0x3636363636363636) }
func xorOuter(b *[128]byte, k *[64]byte) { xorPad(b, k, 0x5c5c5c5c5c5c5c5c) }
func digits_public384x5x8_0(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 0, false) }
func digits_public384x5x8_1(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 1, false) }
func digits_public384x5x8_2(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 2, false) }
func digits_public384x5x8_3(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 3, false) }
func digits_public384x5x8_4(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 4, false) }
func digits_public384x5x8_5(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 5, false) }
func digits_public384x5x8_6(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 6, false) }
func digits_public384x5x8_7(d *[5]uint16, u *words) { public384x5x8.digits(d[:], u, 7, false) }
func digits_secret384x4x16_0(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 0, true) }
func digits_secret384x4x16_1(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 1, true) }
func digits_secret384x4x16_2(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 2, true) }
func digits_secret384x4x16_3(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 3, true) }
func digits_secret384x4x16_4(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 4, true) }
func digits_secret384x4x16_5(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 5, true) }
func digits_secret384x4x16_6(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 6, true) }
func digits_secret384x4x16_7(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 7, true) }
func digits_secret384x4x16_8(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 8, true) }
func digits_secret384x4x16_9(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 9, true) }
func digits_secret384x4x16_10(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 10, true) }
func digits_secret384x4x16_11(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 11, true) }
func digits_secret384x4x16_12(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 12, true) }
func digits_secret384x4x16_13(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 13, true) }
func digits_secret384x4x16_14(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 14, true) }
func digits_secret384x4x16_15(d *[4]uint16, u *words) { secret384x4x16.digits(d[:], u, 15, true) }
func digits_public384x64x1_0(d *[64]uint16, u *words) { public384x64x1.digits(d[:], u, 0, false) }
func digits_secret384x64x1_0(d *[64]uint16, u *words) { secret384x64x1.digits(d[:], u, 0, true) }
func digits_public384x8x5_0(d *[8]uint16, u *words) { public384x8x5.digits(d[:], u, 0, false) }
func digits_public384x8x5_1(d *[8]uint16, u *words) { public384x8x5.digits(d[:], u, 1, false) }
func digits_public384x8x5_2(d *[8]uint16, u *words) { public384x8x5.digits(d[:], u, 2, false) }
func digits_public384x8x5_3(d *[8]uint16, u *words) { public384x8x5.digits(d[:], u, 3, false) }
func digits_public384x8x5_4(d *[8]uint16, u *words) { public384x8x5.digits(d[:], u, 4, false) }
func digits_secret384x8x8_0(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 0, true) }
func digits_secret384x8x8_1(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 1, true) }
func digits_secret384x8x8_2(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 2, true) }
func digits_secret384x8x8_3(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 3, true) }
func digits_secret384x8x8_4(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 4, true) }
func digits_secret384x8x8_5(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 5, true) }
func digits_secret384x8x8_6(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 6, true) }
func digits_secret384x8x8_7(d *[8]uint16, u *words) { secret384x8x8.digits(d[:], u, 7, true) }
func digits_secret384x8x7_0(d *[8]uint16, u *words) { secret384x8x7.digits(d[:], u, 0, true) }
func digits_secret384x8x7_1(d *[8]uint16, u *words) { secret384x8x7.digits(d[:], u, 1, true) }
func digits_secret384x8x7_2(d *[8]uint16, u *words) { secret384x8x7.digits(d[:], u, 2, true) }
func digits_secret384x8x7_3(d *[8]uint16, u *words) { secret384x8x7.digits(d[:], u, 3, true) }
func digits_secret384x8x7_4(d *[8]uint16, u *words) { secret384x8x7.digits(d[:], u, 4, true) }
func digits_secret384x8x7_5(d *[8]uint16, u *words) { secret384x8x7.digits(d[:], u, 5, true) }
func digits_secret384x8x7_6(d *[8]uint16, u *words) { secret384x8x7.digits(d[:], u, 6, true) }
func digits_public384x4x12_0(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 0, false) }
func digits_public384x4x12_1(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 1, false) }
func digits_public384x4x12_2(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 2, false) }
func digits_public384x4x12_3(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 3, false) }
func digits_public384x4x12_4(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 4, false) }
func digits_public384x4x12_5(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 5, false) }
func digits_public384x4x12_6(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 6, false) }
func digits_public384x4x12_7(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 7, false) }
func digits_public384x4x12_8(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 8, false) }
func digits_public384x4x12_9(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 9, false) }
func digits_public384x4x12_10(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 10, false) }
func digits_public384x4x12_11(d *[4]uint16, u *words) { public384x4x12.digits(d[:], u, 11, false) }
func digits_secret384x4x14_0(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 0, true) }
func digits_secret384x4x14_1(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 1, true) }
func digits_secret384x4x14_2(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 2, true) }
func digits_secret384x4x14_3(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 3, true) }
func digits_secret384x4x14_4(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 4, true) }
func digits_secret384x4x14_5(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 5, true) }
func digits_secret384x4x14_6(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 6, true) }
func digits_secret384x4x14_7(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 7, true) }
func digits_secret384x4x14_8(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 8, true) }
func digits_secret384x4x14_9(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 9, true) }
func digits_secret384x4x14_10(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 10, true) }
func digits_secret384x4x14_11(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 11, true) }
func digits_secret384x4x14_12(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 12, true) }
func digits_secret384x4x14_13(d *[4]uint16, u *words) { secret384x4x14.digits(d[:], u, 13, true) }
func digits_public521x7x8_0(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 0, false) }
func digits_public521x7x8_1(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 1, false) }
func digits_public521x7x8_2(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 2, false) }
func digits_public521x7x8_3(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 3, false) }
func digits_public521x7x8_4(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 4, false) }
func digits_public521x7x8_5(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 5, false) }
func digits_public521x7x8_6(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 6, false) }
func digits_public521x7x8_7(d *[7]uint16, u *words) { public521x7x8.digits(d[:], u, 7, false) }
func digits_secret521x6x16_0(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 0, true) }
func digits_secret521x6x16_1(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 1, true) }
func digits_secret521x6x16_2(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 2, true) }
func digits_secret521x6x16_3(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 3, true) }
func digits_secret521x6x16_4(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 4, true) }
func digits_secret521x6x16_5(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 5, true) }
func digits_secret521x6x16_6(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 6, true) }
func digits_secret521x6x16_7(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 7, true) }
func digits_secret521x6x16_8(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 8, true) }
func digits_secret521x6x16_9(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 9, true) }
func digits_secret521x6x16_10(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 10, true) }
func digits_secret521x6x16_11(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 11, true) }
func digits_secret521x6x16_12(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 12, true) }
func digits_secret521x6x16_13(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 13, true) }
func digits_secret521x6x16_14(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 14, true) }
func digits_secret521x6x16_15(d *[6]uint16, u *words) { secret521x6x16.digits(d[:], u, 15, true) }
func digits_public521x87x1_0(d *[87]uint16, u *words) { public521x87x1.digits(d[:], u, 0, false) }
func digits_secret521x87x1_0(d *[87]uint16, u *words) { secret521x87x1.digits(d[:], u, 0, true) }
func digits_public521x8x7_0(d *[8]uint16, u *words) { public521x8x7.digits(d[:], u, 0, false) }
func digits_public521x8x7_1(d *[8]uint16, u *words) { public521x8x7.digits(d[:], u, 1, false) }
func digits_public521x8x7_2(d *[8]uint16, u *words) { public521x8x7.digits(d[:], u, 2, false) }
func digits_public521x8x7_3(d *[8]uint16, u *words) { public521x8x7.digits(d[:], u, 3, false) }
func digits_public521x8x7_4(d *[8]uint16, u *words) { public521x8x7.digits(d[:], u, 4, false) }
func digits_public521x8x7_5(d *[8]uint16, u *words) { public521x8x7.digits(d[:], u, 5, false) }
func digits_public521x8x7_6(d *[8]uint16, u *words) { public521x8x7.digits(d[:], u, 6, false) }
func digits_secret521x8x10_0(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 0, true) }
func digits_secret521x8x10_1(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 1, true) }
func digits_secret521x8x10_2(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 2, true) }
func digits_secret521x8x10_3(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 3, true) }
func digits_secret521x8x10_4(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 4, true) }
func digits_secret521x8x10_5(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 5, true) }
func digits_secret521x8x10_6(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 6, true) }
func digits_secret521x8x10_7(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 7, true) }
func digits_secret521x8x10_8(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 8, true) }
func digits_secret521x8x10_9(d *[8]uint16, u *words) { secret521x8x10.digits(d[:], u, 9, true) }
func digits_public521x6x10_0(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 0, false) }
func digits_public521x6x10_1(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 1, false) }
func digits_public521x6x10_2(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 2, false) }
func digits_public521x6x10_3(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 3, false) }
func digits_public521x6x10_4(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 4, false) }
func digits_public521x6x10_5(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 5, false) }
func digits_public521x6x10_6(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 6, false) }
func digits_public521x6x10_7(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 7, false) }
func digits_public521x6x10_8(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 8, false) }
func digits_public521x6x10_9(d *[6]uint16, u *words) { public521x6x10.digits(d[:], u, 9, false) }
func digits_secret521x6x13_0(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 0, true) }
func digits_secret521x6x13_1(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 1, true) }
func digits_secret521x6x13_2(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 2, true) }
func digits_secret521x6x13_3(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 3, true) }
func digits_secret521x6x13_4(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 4, true) }
func digits_secret521x6x13_5(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 5, true) }
func digits_secret521x6x13_6(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 6, true) }
func digits_secret521x6x13_7(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 7, true) }
func digits_secret521x6x13_8(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 8, true) }
func digits_secret521x6x13_9(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 9, true) }
func digits_secret521x6x13_10(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 10, true) }
func digits_secret521x6x13_11(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 11, true) }
func digits_secret521x6x13_12(d *[6]uint16, u *words) { secret521x6x13.digits(d[:], u, 12, true) }
func leftmost384_1(e *words, b *[1]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_2(e *words, b *[2]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_3(e *words, b *[3]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_4(e *words, b *[4]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_5(e *words, b *[5]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_6(e *words, b *[6]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_7(e *words, b *[7]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_8(e *words, b *[8]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_9(e *words, b *[9]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_10(e *words, b *[10]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_11(e *words, b *[11]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_12(e *words, b *[12]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_13(e *words, b *[13]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_14(e *words, b *[14]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_15(e *words, b *[15]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_16(e *words, b *[16]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_17(e *words, b *[17]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_18(e *words, b *[18]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_19(e *words, b *[19]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_20(e *words, b *[20]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_21(e *words, b *[21]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_22(e *words, b *[22]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_23(e *words, b *[23]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_24(e *words, b *[24]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_25(e *words, b *[25]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_26(e *words, b *[26]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_27(e *words, b *[27]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_28(e *words, b *[28]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_29(e *words, b *[29]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_30(e *words, b *[30]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_31(e *words, b *[31]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_32(e *words, b *[32]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_33(e *words, b *[33]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_34(e *words, b *[34]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_35(e *words, b *[35]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_36(e *words, b *[36]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_37(e *words, b *[37]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_38(e *words, b *[38]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_39(e *words, b *[39]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_40(e *words, b *[40]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_41(e *words, b *[41]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_42(e *words, b *[42]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_43(e *words, b *[43]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_44(e *words, b *[44]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_45(e *words, b *[45]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_46(e *words, b *[46]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_47(e *words, b *[47]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_48(e *words, b *[48]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_49(e *words, b *[49]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_50(e *words, b *[50]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_51(e *words, b *[51]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_52(e *words, b *[52]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_53(e *words, b *[53]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_54(e *words, b *[54]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_55(e *words, b *[55]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_56(e *words, b *[56]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_57(e *words, b *[57]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_58(e *words, b *[58]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_59(e *words, b *[59]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_60(e *words, b *[60]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_61(e *words, b *[61]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_62(e *words, b *[62]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_63(e *words, b *[63]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_64(e *words, b *[64]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_65(e *words, b *[65]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_66(e *words, b *[66]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_67(e *words, b *[67]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_68(e *words, b *[68]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_69(e *words, b *[69]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_70(e *words, b *[70]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_71(e *words, b *[71]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_72(e *words, b *[72]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_73(e *words, b *[73]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_74(e *words, b *[74]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_75(e *words, b *[75]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_76(e *words, b *[76]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_77(e *words, b *[77]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_78(e *words, b *[78]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_79(e *words, b *[79]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_80(e *words, b *[80]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_81(e *words, b *[81]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_82(e *words, b *[82]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_83(e *words, b *[83]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_84(e *words, b *[84]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_85(e *words, b *[85]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_86(e *words, b *[86]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_87(e *words, b *[87]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_88(e *words, b *[88]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_89(e *words, b *[89]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_90(e *words, b *[90]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_91(e *words, b *[91]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_92(e *words, b *[92]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_93(e *words, b *[93]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_94(e *words, b *[94]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_95(e *words, b *[95]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_96(e *words, b *[96]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_97(e *words, b *[97]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_98(e *words, b *[98]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_99(e *words, b *[99]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_100(e *words, b *[100]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_101(e *words, b *[101]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_102(e *words, b *[102]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_103(e *words, b *[103]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_104(e *words, b *[104]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_105(e *words, b *[105]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_106(e *words, b *[106]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_107(e *words, b *[107]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_108(e *words, b *[108]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_109(e *words, b *[109]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_110(e *words, b *[110]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_111(e *words, b *[111]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_112(e *words, b *[112]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_113(e *words, b *[113]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_114(e *words, b *[114]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_115(e *words, b *[115]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_116(e *words, b *[116]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_117(e *words, b *[117]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_118(e *words, b *[118]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_119(e *words, b *[119]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_120(e *words, b *[120]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_121(e *words, b *[121]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_122(e *words, b *[122]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_123(e *words, b *[123]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_124(e *words, b *[124]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_125(e *words, b *[125]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_126(e *words, b *[126]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_127(e *words, b *[127]byte) { curve384.leftmost(e, b[:]) }
func leftmost384_128(e *words, b *[128]byte) { curve384.leftmost(e, b[:]) }
func leftmost521_1(e *words, b *[1]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_2(e *words, b *[2]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_3(e *words, b *[3]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_4(e *words, b *[4]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_5(e *words, b *[5]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_6(e *words, b *[6]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_7(e *words, b *[7]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_8(e *words, b *[8]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_9(e *words, b *[9]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_10(e *words, b *[10]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_11(e *words, b *[11]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_12(e *words, b *[12]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_13(e *words, b *[13]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_14(e *words, b *[14]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_15(e *words, b *[15]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_16(e *words, b *[16]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_17(e *words, b *[17]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_18(e *words, b *[18]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_19(e *words, b *[19]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_20(e *words, b *[20]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_21(e *words, b *[21]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_22(e *words, b *[22]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_23(e *words, b *[23]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_24(e *words, b *[24]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_25(e *words, b *[25]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_26(e *words, b *[26]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_27(e *words, b *[27]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_28(e *words, b *[28]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_29(e *words, b *[29]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_30(e *words, b *[30]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_31(e *words, b *[31]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_32(e *words, b *[32]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_33(e *words, b *[33]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_34(e *words, b *[34]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_35(e *words, b *[35]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_36(e *words, b *[36]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_37(e *words, b *[37]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_38(e *words, b *[38]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_39(e *words, b *[39]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_40(e *words, b *[40]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_41(e *words, b *[41]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_42(e *words, b *[42]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_43(e *words, b *[43]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_44(e *words, b *[44]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_45(e *words, b *[45]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_46(e *words, b *[46]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_47(e *words, b *[47]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_48(e *words, b *[48]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_49(e *words, b *[49]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_50(e *words, b *[50]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_51(e *words, b *[51]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_52(e *words, b *[52]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_53(e *words, b *[53]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_54(e *words, b *[54]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_55(e *words, b *[55]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_56(e *words, b *[56]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_57(e *words, b *[57]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_58(e *words, b *[58]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_59(e *words, b *[59]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_60(e *words, b *[60]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_61(e *words, b *[61]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_62(e *words, b *[62]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_63(e *words, b *[63]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_64(e *words, b *[64]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_65(e *words, b *[65]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_66(e *words, b *[66]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_67(e *words, b *[67]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_68(e *words, b *[68]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_69(e *words, b *[69]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_70(e *words, b *[70]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_71(e *words, b *[71]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_72(e *words, b *[72]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_73(e *words, b *[73]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_74(e *words, b *[74]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_75(e *words, b *[75]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_76(e *words, b *[76]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_77(e *words, b *[77]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_78(e *words, b *[78]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_79(e *words, b *[79]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_80(e *words, b *[80]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_81(e *words, b *[81]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_82(e *words, b *[82]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_83(e *words, b *[83]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_84(e *words, b *[84]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_85(e *words, b *[85]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_86(e *words, b *[86]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_87(e *words, b *[87]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_88(e *words, b *[88]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_89(e *words, b *[89]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_90(e *words, b *[90]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_91(e *words, b *[91]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_92(e *words, b *[92]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_93(e *words, b *[93]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_94(e *words, b *[94]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_95(e *words, b *[95]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_96(e *words, b *[96]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_97(e *words, b *[97]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_98(e *words, b *[98]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_99(e *words, b *[99]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_100(e *words, b *[100]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_101(e *words, b *[101]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_102(e *words, b *[102]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_103(e *words, b *[103]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_104(e *words, b *[104]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_105(e *words, b *[105]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_106(e *words, b *[106]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_107(e *words, b *[107]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_108(e *words, b *[108]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_109(e *words, b *[109]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_110(e *words, b *[110]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_111(e *words, b *[111]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_112(e *words, b *[112]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_113(e *words, b *[113]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_114(e *words, b *[114]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_115(e *words, b *[115]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_116(e *words, b *[116]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_117(e *words, b *[117]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_118(e *words, b *[118]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_119(e *words, b *[119]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_120(e *words, b *[120]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_121(e *words, b *[121]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_122(e *words, b *[122]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_123(e *words, b *[123]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_124(e *words, b *[124]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_125(e *words, b *[125]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_126(e *words, b *[126]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_127(e *words, b *[127]byte) { curve521.leftmost(e, b[:]) }
func leftmost521_128(e *words, b *[128]byte) { curve521.leftmost(e, b[:]) }
