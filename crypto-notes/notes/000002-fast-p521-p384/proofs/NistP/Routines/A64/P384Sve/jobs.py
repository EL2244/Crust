"""The pieces of the routine for the symbolic executor (not trusted; Top.lean states the signature of the entry)."""
T = 'Lm_times384s_'
SIGNS, PLACES, SCALE = 64, 2560, 3296      # the frame begins SIGNS bytes below x28
NUMBER, INDEX, MINUS, RING, STATE = SCALE + 64, SCALE + 128, SCALE + 264, SCALE + 272, SCALE + 272 + 512
TABLE = STATE + 960; ENTRIES = TABLE + 4096; FRAME = SIGNS + ENTRIES + 8192
at = lambda o, n, step=8: '[B0+%d]x%d:%d' % (SIGNS + o, n, step)
lane = lambda o, l: at(STATE + o + 8 * l, 8, 16)
state = ' '.join([lane(320, 1), lane(320, 0), lane(448, 1), at(STATE + 128, 8), at(STATE, 8)])      # n t m W z
index = ' '.join(at(INDEX + 16 * c + h, 2) for c in range(4) for h in (0, 64))
FIXED = ['const v0.4 0x101']
ptr = lambda r, o: 'ptr %s B0 %d' % (r, SIGNS + o)
room = lambda a, b, w='w': 'region B0 %d %d %s' % (SIGNS + a, SIGNS + b, w)
def seg(name, at, *lines): return 'seg %s %s\n%send\n' % (name, T + at, ''.join(' %s\n' % l for l in lines))
THREES = dict(three=(0, 1, 2), two=(0, 1, 1), one=(0, 0, 0))      # an open place repeats the last product


def three(name, which):
    l = ['region B0 0 %d w' % PLACES, 'region B0 %d %d r' % (PLACES, PLACES + 96), 'ptr x28 B0 0', 'align B0 16 0']
    l += ['region B%d 0 64 %s' % (1 + 4 * k + i, 'wrrr'[i]) for k in set(which) for i in range(4)]
    l += ['ptr [B0+%d] B%d 0' % (PLACES + 32 * j + 8 * i, 1 + 4 * k + i) for j, k in enumerate(which) for i in range(4)]
    return seg(name, 'three', 'stop ' + T + 'row', *FIXED, *l, 'in ' + ' '.join('[B%d]x8' % (1 + 4 * k + i) for k in sorted(set(which)) for i in (1, 2, 3)), 'out ' + ' '.join('[B%d]x8' % (1 + 4 * k) for k in sorted(set(which))))


def jobs():
    base, use = FIXED + ['align B0 16 0', ptr('x28', 0)], ['strict', 'use ' + ' '.join(THREES)]
    t = ''.join(three(*x) for x in THREES.items())
    t += seg('recode', 'recode', 'stop ' + T + 'recoded', *base, room(NUMBER, INDEX), room(MINUS, MINUS + 8), 'ptr x0 %spool 0' % T, 'in [x1]x6', 'out %s %s' % (at(NUMBER, 6), at(MINUS, 1)))
    t += seg('point', 'cut', 'stop ' + T + 'digits', *base, room(ENTRIES, ENTRIES + 192), 'in [x2]x18', 'out ' + at(ENTRIES, 24))
    t += seg('digits', 'digits', 'stop ' + T + 'table', *base, room(-SIGNS, PLACES), room(NUMBER, INDEX, 'r'), room(INDEX, INDEX + 128), ptr('x1', NUMBER), 'ptr x0 %spool 0' % T,
             'const %s 0' % at(NUMBER + 48, 2), 'in ' + at(NUMBER, 6), 'out %s %s' % (index, at(-SIGNS, 8)))
    t += seg('table', 'table', 'stop ' + T + 'tabled', *base, *use, room(0, INDEX), room(TABLE, FRAME - SIGNS), ptr('x3', ENTRIES), 'in ' + at(ENTRIES, 24),
             'out %s %s %s' % (' '.join(at(TABLE + 128 * j + 64, 8) for j in range(32)), ' '.join(at(TABLE + 128 * j, 8) for j in range(32)), at(SCALE, 8)))
    t += seg('limb', 'limb', 'stop ' + T + 'limb_end', *base, room(-SIGNS, 0, 'r'), room(0, PLACES), room(INDEX, INDEX + 128, 'r'), 'region B1 0 4040 r', 'ptr x1 B1 0', 'region B2 0 8080 w', 'ptr x0 B2 0',
             'in %s %s [B1+64]x32:128 [B1]x32:128' % (index, at(-SIGNS, 8)), 'out [B2]x64:128 [B2+8]x64:128')
    t += seg('start', 'start', 'stop ' + T + 'started', *base, *use, room(0, SCALE), room(SCALE, NUMBER, 'r'), room(NUMBER, INDEX), room(STATE, ENTRIES), room(ENTRIES, ENTRIES + 128, 'r'), ptr('x1', TABLE + 64), ptr('x0', ENTRIES + 128),
             'in %s %s %s' % (at(ENTRIES, 8, 16), at(ENTRIES + 8, 8, 16), at(SCALE, 8)), 'out ' + state)
    chain = base + [room(0, PLACES), room(RING, TABLE), ptr('x0', STATE)]
    t += seg('double', 'double', 'stop ' + T + 'double_end', *chain, 'in ' + state, 'out ' + state)
    return t, chain


def text():
    t, chain = jobs()
    base, use = FIXED + ['align B0 16 0', ptr('x28', 0)], ['strict', 'use ' + ' '.join(THREES)]
    t += seg('seam', 'seam', 'stop ' + T + 'seam_end', *chain, 'region B2 0 1 r', 'ptr x27 B2 0', 'region B1 0 128 r', 'ptr x1 B1 0', 'in %s [B1]x8:16 [B1+8]x8:16 [B2]' % state, 'out ' + state)
    t += seg('finish', 'end', 'stop ' + T + 'ended', *base, *use, room(0, SCALE), room(SCALE, NUMBER, 'r'), room(NUMBER, INDEX), room(MINUS, MINUS + 8, 'r'), room(STATE, TABLE, 'r'), room(TABLE, ENTRIES), ptr('x0', STATE),
             'in %s %s %s %s %s' % (lane(320, 1), lane(448, 1), at(STATE, 8), at(SCALE, 8), at(MINUS, 1)), 'out ' + at(TABLE + 256, 24))
    t += seg('join', 'join', 'stop ' + T + 'join_end', 'in [x1]x8', 'out [x0]x6')
    return t + 'entry core Lm_fastp384_core_mul_sve2_int out:144 in:48 in:144\n apart\n keeps\n void\n use recode point digits table limb start double seam finish join\nend\n'
