#!/usr/bin/env python3
"""The sizes in the tables of code/README.md, from the files. Prints the rows that the page lacks and fails if there is one."""
import re, sys
from pathlib import Path
code = Path(__file__).resolve().parents[1]
def lines(*paths): return f"{(sum(len(p.read_text().splitlines()) for p in paths) + 5) // 10 * 10:,}"
def lean(*names): return [p for n in names for d in ('65', 'common', 'shared', 'tools') for p in (code.parent / 'lean' / d).glob(n)]
def header(pattern): return lambda d: int(re.search(pattern, (d / 'mldsa.h').read_text())[1])
def sets(size, *forms): return ' | '.join('; '.join(f'{size(code / s / f):,}' for f in forms) for s in ('44', '65', '87'))
step = re.compile(r'^\t.*(?:#|//) \d+', re.M)
def steps(a): return format(len(step.findall((code / '65' / a / 'listing.s').read_text())), ',')
stack, tools = header(r'STACK_BYTES (\d+)'), lean('Small/ArmEnc.lean', 'Small/Tool*.lean', 'OnBinary/Tool*.lean')
rows = [('bytes of the binary, x86-64; AArch64', sets(lambda d: (d / 'image.bin').stat().st_size, 'x64', 'a64')),
        ('workspace, x86-64; AArch64', sets(header(r'bytes\[(\d+)\]'), 'x64', 'a64')),
        ('stack of the binary, x86-64; AArch64', sets(stack, 'x64', 'a64')),
        ('stack of the generated C in signing (estimated, tested)', sets(stack, 'c')),
        ('(../lean/common/Lang/KeccakProg.lean)', lines(*lean('OnProgram/Code.lean', 'OnProgram/Fast.lean', 'Routines/Code/*.lean', 'Lang/KeccakProg.lean'))),
        ('Lower, LowerStmt, VecDef, WideDef', lines(*lean('Small/Lower.lean', 'Small/LowerStmt.lean', 'Small/VecDef.lean', 'Lanes/WideDef.lean'))),
        ('Walk, Num, Norm, Glue, TopDef', lines(*lean(*(f'Small/{n}.lean' for n in ('Walk', 'Num', 'Norm', 'Glue', 'TopDef'))))),
        ('ArmEnc and Tool\\* but ToolList', lines(*(p for p in tools if p.stem != 'ToolList'))),
        ('ToolList, listing.py', lines(*lean('Small/ToolList.lean', 'listing.py'))),
        ('generated C', lines(code / '65/c/mldsa.c')),
        (f"listing for x86-64 ({steps('x64')} instructions); for AArch64 ({steps('a64')})", '; '.join(lines(code / '65' / a / 'listing.s') for a in ('x64', 'a64')))]
page = (code / 'README.md').read_text()
missing = [r for r in (f'{name} | {value} |' for name, value in rows) if r not in page]
sys.exit('\n'.join(missing) or None)
