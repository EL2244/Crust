// Binary BCH code of length 255 and dimension 191 that corrects 8 errors; systematic, message in positions 64..254.
pub struct Bch {
    exp: [u8; 510],
    log: [usize; 256],
    gen: Vec<u8>,
}
impl Bch {
    pub fn new() -> Bch {
        let (mut exp, mut log) = ([0u8; 510], [0usize; 256]);
        let mut x = 1u16;
        for i in 0..255 {
            exp[i] = x as u8;
            exp[i + 255] = x as u8;
            log[x as usize] = i;
            x <<= 1;
            if x & 256 != 0 {
                x ^= 0x11d
            }
        }
        let mut c = Bch { exp, log, gen: vec![1] };
        let mut root = [false; 255];
        for i in 1..=16 {
            let mut j = i;
            while !root[j] {
                root[j] = true;
                j = 2 * j % 255
            }
        }
        let mut g = vec![1u8];
        for j in 0..255 {
            if root[j] {
                g.push(0);
                for i in (0..g.len()).rev() {
                    g[i] = c.mul(g[i], c.exp[j]) ^ if i > 0 { g[i - 1] } else { 0 }
                }
            }
        }
        assert!(g.len() == 65 && g.iter().all(|b| *b < 2));
        c.gen = g;
        c
    }
    fn mul(&self, a: u8, b: u8) -> u8 {
        if a == 0 || b == 0 { 0 } else { self.exp[self.log[a as usize] + self.log[b as usize]] }
    }
    pub fn encode(&self, m: &[u8]) -> [u8; 255] {
        let mut r = [0u8; 255];
        r[64..].copy_from_slice(m);
        for i in (64..255).rev() {
            if r[i] == 1 {
                for j in 0..65 {
                    r[i - 64 + j] ^= self.gen[j]
                }
            }
        }
        r[64..].copy_from_slice(m);
        r
    }
    // Berlekamp-Massey and a search over all positions
    pub fn decode(&self, w: &[u8]) -> Option<Vec<u8>> {
        let mut s = [0u8; 16];
        for j in 0..16 {
            for i in 0..255 {
                if w[i] == 1 {
                    s[j] ^= self.exp[i * (j + 1) % 255]
                }
            }
        }
        let (mut c, mut b) = ([0u8; 34], [0u8; 34]);
        c[0] = 1;
        b[0] = 1;
        let (mut l, mut m, mut p) = (0, 1, 1u8);
        for n in 0..16 {
            let mut d = s[n];
            for i in 1..=l {
                d ^= self.mul(c[i], s[n - i])
            }
            if d == 0 {
                m += 1;
                continue;
            }
            let t = c;
            let f = self.mul(d, self.exp[255 - self.log[p as usize]]);
            for i in 0..17 {
                c[i + m] ^= self.mul(f, b[i])
            }
            if 2 * l <= n {
                l = n + 1 - l;
                b = t;
                p = d;
                m = 1
            } else {
                m += 1
            }
        }
        if l > 8 {
            return None;
        }
        let mut o = w[..255].to_vec();
        let mut k = 0;
        for i in 0..255 {
            let mut v = 0;
            for j in 0..=l {
                v ^= self.mul(c[j], self.exp[(255 - i) * j % 255])
            }
            if v == 0 {
                o[i] ^= 1;
                k += 1
            }
        }
        if k == l { Some(o[64..].to_vec()) } else { None }
    }
}
