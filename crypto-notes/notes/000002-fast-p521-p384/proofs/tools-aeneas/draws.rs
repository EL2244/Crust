
// Inputs for cases of more.rs, which cosim.sh appends to a copy of cosim.rs.

fn words_of(b: &[u8], n: usize) -> Vec<u64> {
    let mut w = vec![0; n];
    put_bytes(&mut w, 0, b);
    w
}

impl Draw {
    fn valid<const L: usize>(&mut self) -> [u8; L] {
        let x: Vec<u64> = self.scalar(&PARAMETERS[L / 66][1], L).iter().map(|x| x >> 8 << 8 | 1 << 24).collect();
        bytes(&x, 0)
    }

    /// Compressed points and claims: all valid; or a bit or a length is wrong; or all teeth are equal.
    fn batches<const L: usize>(&mut self, i: usize) -> Vec<u64> {
        let (w, mut storage, j) = (&mut Work::new(), vec![0; CURVE_WORDS], i % 8);
        let c = Curve::<L>::new(&mut storage, w, Cpu(0)).unwrap();
        let (n, slots, size) = (PARAMETERS[L / 66][1], &c.c.constants[SLOT * N..], L.div_ceil(8));
        let count = [1, 5, 21, 9, 2, 0, 16, 8][j];
        let one = |q: Point<L>| [&[2 + (q.0[1][L - 1] & 1)], &q.0[0][..]].concat();
        let all: Vec<u8> = (0..21).flat_map(|_| one(c.public_key(w, &Secret(self.valid())).unwrap())).collect();
        let mut x = [vec![count, count * (L as u64 + 1) + (j == 4) as u64], words_of(&all, 176)].concat();
        x.push([1, 4, 9, 2, 3, 0, 7, 5][j]);
        let shared = self.valid::<L>();
        for t in 0..9 {
            let a = if t % 3 == 0 || j == 4 { shared } else { self.valid() };
            let (r, h) = (if j == 4 { a } else { self.valid() }, self.valid::<L>());
            let ha = mul(&mul(&from_bytes(&h), &from_bytes(&a), slots, size), &number(&c.c.constants, SLOT * RR), slots, size);
            let s = reduce(&add(&ha, &from_bytes(&r)), &n);
            let s: Vec<u8> = (0..L).rev().map(|b| (s[b / 8] >> (b % 8 * 8)) as u8).collect();
            let [key, point] = [a, r].map(|k| c.public_key(w, &Secret(k)).unwrap().0);
            for part in [&key[0][..], &key[1], &point[0], &point[1], &s, &h] {
                x.extend(words_of(part, 9));
            }
            x.extend([self.any(), self.any()]);
        }
        match j {
            3 => (x[2], x[216]) = (x[2] ^ 4, x[216] ^ 1 << 16),
            6 => x[179 + 56 * 5 + 46] ^= 1 << 16,
            7 => x[180] ^= 1 << 16,
            _ => {}
        }
        x
    }

    fn other_round<const L: usize>(&mut self, i: usize) -> Vec<u64> {
        let method = match i % 18 {
            k @ 0..10 => k + 1,
            k @ 10..15 => (k - 9) << 8,
            k => [0x106, 0x409, 11][k - 15],
        };
        let mut x = self.round::<L>([0, 4, 5][i % 3]);
        x[0] = method as u64;
        x
    }
}
