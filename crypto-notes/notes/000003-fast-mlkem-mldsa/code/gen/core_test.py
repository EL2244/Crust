"""Tests of core.py and addresses.py on small functions: the dependencies found and the faults rejected."""
import contextlib
import unittest
from unittest import mock

import addresses
import core
from a64 import A64
from core import Function, Mem, NoRegister, new, newg
from x86 import X86


def waits(f):
    return [sorted(w) for w in f.waits(f.blocks[-1].code)]


def sum_of_two():
    """Loads two vectors, adds them and stores the sum."""
    f = Function(X86('y', 16), 'f')
    out, a = f.args(2)
    x = f.vmovdqa(new, Mem(a))
    y = f.vmovdqa(new, Mem(a, 32))
    f.vmovdqa(Mem(out), f.vpaddw(new, x, y))
    return f


def with_order(f, numbers, order):
    """The text of f under this searched order."""
    f.split()
    f.parted = True
    digest, _ = f.identity(f.blocks[0])
    with mock.patch.object(core, 'searched', lambda: {digest: (numbers, order)}):
        return f.finish()


def call(named):
    """A file in which a function calls one that writes x9 and v8, and names these registers as written."""
    file = core.File(A64(), 'file', '')
    called, outer = file.function('called'), file.function('outer')
    called.mov(called.named('g', 9), 1)
    called.movi(called.named('v', 8).d2, 0)
    outer.bl('called', writes=[outer.named(*r) for r in named])
    return file


def copy_back(distance, called):
    """A file in which a word is stored at x0 and one is loaded through x1 = x0 + distance, with the load
    coming first, an order that a search might give."""
    file = core.File(A64(), 'file', '')
    f = outer = file.function('outer')
    p, q, x = f.args(3)
    f.add(q, p, distance)
    f.fence()
    if called:
        f = file.function('called', inner=True)
        outer.bl('called', reads=[p, q, x], writes=[outer.named('g', 2), outer.named('g', 30)])
        p, q, x = f.args(3)
    f.result = [x]
    f.str(x, Mem(p))
    f.ldr(f.named('g', 3), Mem(q))
    f.arranged = [list(range(len(b.code)))[::-1] for b in f.blocks], f.arranged[1]
    return file


class Dependencies(unittest.TestCase):
    def test_registers(self):
        f = Function(A64(), 'f')
        x, y = f.g(2)
        f.mov(x, 1)
        f.add(y, x, 1)  # reads x
        f.mov(x, 2)     # overwrites x, which was read
        f.mov(y, 3)     # overwrites y
        self.assertEqual(waits(f), [[], [0], [0, 1], [1]])

    def test_updates_and_lanes_read_their_result(self):
        f = Function(A64(), 'f')
        x, y = f.v(2)
        f.movi(x.h8, 0)
        f.mla(x.h8, y.h8, y.h8)
        f.mov(x.d[1], y.d[0])
        self.assertEqual(f.waits(f.blocks[-1].code), [{}, {0: True}, {1: True}])

    def test_masks(self):
        f = Function(X86('z', 32), 'f')
        x, y, k = f.v(), f.v(), f.k()
        f.vmovdqa64(x, y, mask=k)
        f.vmovdqa64(x, y, mask=k, zero=True)
        merged, zeroed = f.blocks[-1].code
        self.assertIn(x, merged.reads)
        self.assertNotIn(x, zeroed.reads)

    def test_xor(self):
        f = Function(X86('y', 16), 'f')
        x = f.g()
        f.xorq(x, x)
        f.xorq(x, 5)
        self.assertEqual([i.reads for i in f.blocks[-1].code], [[], [x]])

    def test_memory(self):
        f = Function(A64(), 'f')
        p, q, x = f.g(3)
        f.str(x, Mem(p, 8))
        f.ldr(newg, Mem(p, 0))   # other bytes
        f.ldr(newg, Mem(p, 12))  # overlaps
        f.ldr(newg, Mem(q, 8))   # another base
        f.add(p, p, 8)
        f.ldr(newg, Mem(p, 64))  # the base has moved
        f.str(x, Mem(q, 8))      # after the load of these bytes
        self.assertEqual(waits(f), [[], [], [0], [], [0, 1, 2], [0, 4], [3]])

    def test_regions_and_indices(self):
        f = Function(A64(), 'f')
        p, q, x = f.g(3)
        f.str(x, Mem(p, region='a'))
        f.ldr(newg, Mem(q, 64, region='a'))
        f.str(x, Mem(q, index=x))
        f.ldr(newg, Mem(q, 64))
        self.assertEqual(waits(f), [[], [0], [], [2]])


class Output(unittest.TestCase):
    def test_searched_order(self):
        text = with_order(sum_of_two(), [3, 4, 3], [1, 0, 2, 3])
        self.assertLess(text.index('32(%rsi), %ymm4'), text.index(' (%rsi), %ymm3'))

    def test_value_live_around_a_loop(self):
        f = Function(A64(), 'f')
        p, = f.args(1)
        kept, count = f.mov(newg, 5), f.mov(newg, 4)
        f.label('loop')
        f.str(kept, Mem(p))
        other = f.mov(newg, 6)  # after the last use of kept in the text
        f.str(other, Mem(p, 8))
        f.subs(count, count, 1)
        f.branch('b.ne', 'loop')
        number = f.arranged[1]
        part, = f.blocks[1].code[1].writes
        self.assertNotEqual(number[part], number[kept])

    def test_idle(self):
        f = Function(A64(), 'f')
        p, = f.args(1)
        f.ldr(newg, Mem(p))
        f.str(f.ldr(newg, Mem(p, 8)), Mem(p, 16))
        self.assertEqual(f.finish().count('ldr'), 1)


class Refused(unittest.TestCase):
    def test_order_against_a_dependency(self):
        with self.assertRaises(AssertionError):
            with_order(sum_of_two(), [3, 4, 3], [0, 2, 1, 3])

    def test_order_that_drops_an_instruction(self):
        with self.assertRaises(AssertionError):
            with_order(sum_of_two(), [3, 4, 3], [0, 1, 2, 2])

    def test_two_values_in_one_register(self):
        with self.assertRaises(NoRegister):
            with_order(sum_of_two(), [3, 3, 3], [0, 1, 2, 3])

    def test_register_outside_the_pool(self):
        with self.assertRaises(NoRegister):
            with_order(sum_of_two(), [3, 16, 3], [0, 1, 2, 3])

    def test_too_few_register_numbers(self):
        with self.assertRaises(ValueError):
            with_order(sum_of_two(), [3, 4], [0, 1, 2, 3])

    def test_two_fixed_registers_with_one_number(self):
        f = sum_of_two()
        for ins in f.blocks[0].code[:2]:
            ins.writes[0].number, ins.writes[0].fixed = 5, True
        with self.assertRaises(AssertionError):
            f.finish()

    def test_flags_outside_a_group(self):
        f = Function(X86('y', 16), 'f')
        x, y = f.args(2)
        f.cmpq(x, y)
        f.cmovaq(x, y)
        with self.assertRaises(AssertionError):
            f.finish()

    def test_flags_in_ordered_code(self):
        f = Function(X86('y', 16), 'f')
        f.reach = 0  # a searched order could still part the two
        x, y = f.args(2)
        f.cmpq(x, y)
        f.cmovaq(x, y)
        with self.assertRaises(AssertionError):
            f.finish()

    def test_carry_after_dec(self):
        f = Function(X86('y', 16), 'f')
        x, = f.args(1)
        f.label('loop')
        f.subq(x, 2)
        f.decq(x)
        f.branch('jae', 'loop')
        with self.assertRaises(AssertionError):
            f.finish()

    def test_branch_without_its_flags(self):
        f = Function(A64(), 'f')
        x, = f.args(1)
        f.label('loop')
        f.subs(x, x, 1)
        f.add(x, x, 0)
        f.branch('b.ne', 'loop')
        with self.assertRaises(AssertionError):
            f.finish()

    def test_calls(self):
        whole = [('g', 9), ('v', 8), ('g', 30)]
        call(whole).text()
        for hidden in whole:
            with self.assertRaises(AssertionError):
                call([r for r in whole if r != hidden]).text()
        file = call(whole)
        file.functions[1].ldr(newg, Mem(file.functions[1].args(1)[0]))  # could move before the call
        with self.assertRaises(AssertionError):
            file.text()

    def test_arguments_of_calls(self):
        for named in True, False:
            file = core.File(A64(), 'file', '')
            called, outer = file.function('called', inner=True), file.function('outer')
            called.str(called.named('g', 9), Mem(called.args(1)[0]))
            x = outer.mov(outer.named('g', 9), 1)
            outer.fence()
            outer.bl('called', reads=outer.args(1) + [x] * named, writes=[outer.named('g', 30)])
            with contextlib.nullcontext() if named else self.assertRaises(AssertionError):
                file.text()

    def test_registers_read_before_they_are_written(self):
        for unwritten in (lambda f: f.g()), (lambda f: f.named('g', 1)):  # x1 is not among the arguments
            file = core.File(A64(), 'file', '')
            f = file.function('f')
            f.str(unwritten(f), Mem(f.args(1)[0]))
            with self.assertRaises(AssertionError):
                file.text()

    def test_register_written_on_one_path(self):
        file = core.File(A64(), 'file', '')
        f = file.function('f')
        p, n = f.args(2)
        x = f.g()
        f.branch('cbz', n, 'end', after=0)
        f.mov(x, 1)
        f.label('end')
        f.str(x, Mem(p))
        with self.assertRaises(AssertionError):
            file.text()

    def test_results_of_calls(self):
        for paths in 0, 1, 2:  # on which the called function writes x9
            file = core.File(A64(), 'file', '')
            called, outer = file.function('called', inner=True), file.function('outer')
            x, n = called.named('g', 9), called.args(1)[0]
            called.result = [x]
            if paths == 2:
                called.mov(x, 0)
            called.branch('cbz', n, 'end', after=0)
            if paths:
                called.mov(x, 1)
            called.label('end')
            outer.bl('called', reads=outer.args(1), writes=[outer.named('g', 9), outer.named('g', 30)])
            outer.fence()
            outer.str(outer.named('g', 9), Mem(outer.args(1)[0]))
            with contextlib.nullcontext() if paths == 2 else self.assertRaises(AssertionError):
                file.text()

    def test_overlap_with_a_selected_address(self):
        for k in 0, 1:
            file = core.File(A64(), 'file', '')
            f = file.function('f')
            p, q, r, x = f.args(4)
            with f.together():
                f.cmp(x, 0)
                f.csel(r, *((p, q), (q, p))[k], 'lo')
            f.fence()
            f.str(x, Mem(p))
            f.str(x, Mem(r))
            f.arranged = [[0], [1, 0]], f.arranged[1]
            with self.assertRaises(AssertionError):
                addresses.check_file(file)

    def test_overlap_under_two_bases(self):
        for called in False, True:
            addresses.check_file(copy_back(8, called))
            with self.assertRaises(AssertionError):
                addresses.check_file(copy_back(7, called))

    def test_unknown_instructions(self):
        for machine, op in (X86('y', 16), 'mulq'), (A64(), 'tbx'):
            f = Function(machine, 'f')
            with self.assertRaises(AssertionError):
                f.emit(op, f.g())


if __name__ == '__main__':
    unittest.main()
