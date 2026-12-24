#!/usr/bin/env python3
"""more.py SRC: adds the cases of more.rs, with their inputs, to a copy of the crate's sources."""
import os, sys
def edit(f, *pairs, end=""):
    s = open(f := sys.argv[1] + "/" + f).read()
    for a, b in pairs:
        assert s.count(a) == 1, a
        s = s.replace(a, b)
    open(f, "w").write(s + end)
cases, public = open(os.path.dirname(__file__) + "/more.rs").read().split("// public.rs\n")
edit("public.rs", end=public)
edit("cases.rs", ("        _ => library(x, out),", "        16 => library(x, out),\n        _ => more(k, x, out),"), end=cases)
edit("cosim.rs", ("10, 10, 27000]", "10, 10, 27000, 9000, 16384, 400, 240, 1516, 3000, 3000, 13, 10, 10, 8000, 18, 18, 8, 8]"), ("in (0..17).flat_map", "in (0..32).flat_map"), ("            14 => (self.round", """\
            17 => ([vec![i as u64 % 9], self.edgy(2), vec![self.below(70)]].concat(), 1),
            18 => (vec![i as u64, self.any() & self.any() | self.below(2) << 16, self.below(40), self.below(6)], 15),
            19 => (vec![i as u64, self.any() & self.any() | self.below(2) << 16, self.below(2) * self.below(11) | self.below(7) << 8], 290),
            20 => (vec![i as u64 % 15, if i < 165 { i as u64 / 15 } else { (i as u64 / 15 - 10) << 8 }], 4600),
            21 => (vec![i as u64], 6),
            22 => ([self.edgy(2), vec![self.below(20), self.below(20), 0]].concat(), 7),
            23 => ([vec![i as u64 % 10, self.below(600), self.below(70)], self.edgy(18)].concat(), 18),
            24 => (vec![i as u64], 8300),
            25 => (self.round::<48>(i), 110),
            26 => (self.round::<66>(i), 110),
            27 => (vec![i as u64, self.any() & self.any() | self.below(2) << 16, self.below(8) / 7, self.any()], 6),
            28 => (self.other_round::<48>(i), 60),
            29 => (self.other_round::<66>(i), 60),
            30 => (self.batches::<48>(i), 390),
            31 => (self.batches::<66>(i), 390),
            14 => (self.round"""), end=open(os.path.dirname(__file__) + "/draws.rs").read())
