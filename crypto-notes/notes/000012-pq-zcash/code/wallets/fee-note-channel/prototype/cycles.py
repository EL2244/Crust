# cycles.py ELF [CASES]: a Cortex-M4 cycle model (zero wait states): the ELF's Thumb code is translated to C; ELF.x SEEDLEN < seed | input prints cycles by mark, stack, ok, output
import os, re, sys, subprocess as sp
e = sys.argv[1]; CC = dict(eq='Z', ne='!Z', hs='C', lo='!C', mi='N', pl='!N', hi='C&&!Z', ls='!C||Z', ge='N==V', lt='N!=V', gt='!Z&&N==V', le='Z||N!=V'); I = []
for l in sp.check_output(['llvm-objdump', '-d', '--no-show-raw-insn', e], text=True).split('\n'):
    m = re.match(r'\s*([0-9a-f]+):\s+(\S+)\s*([^@<]*)', l)
    if m and l[0] == ' ': I.append((int(m[1], 16), m[2].replace('.w', ''), m[3].strip().replace('#', '')))
sh = lambda x, k, n: dict(lsl='SL', lsr='SR', asr='SA', ror='RO')[k] + '(%s,%s)' % (x, n); o = []; it = 0; ret = []
def op2(a): return sh(a[0], *a[1].split()) if a[1:] else '(u)' + a[0]
for k, (ad, m, s) in enumerate(I):
    nx = I[k + 1][0] if k + 1 < len(I) else 0; c = '1'; m0 = m
    if it: it -= 1; c = CC[m[-2:]]; m = m[:-2]
    elif m[0] == 'b' and m[1:] in CC: c = CC[m[1:]]; m = 'b'
    a = [x.strip() for x in s.split(',')]; rl = re.findall(r'\w+', s.split('{')[-1]); ld = 0; br = m in ('b', 'bl', 'bx', 'cbz', 'cbnz') or m == 'pop' and 'pc' in rl; J = lambda t: '{cy+=%d;goto L%x;}' % (2 * (int(t, 16) != nx), int(t, 16))
    cy = str(1 + len(rl)) if m[:3] in ('ldm', 'stm', 'pus', 'pop') else '3' if m in ('ldrd', 'strd') else '2-p' if m[:3] in ('ldr', 'str') else '8' if m == 'udiv' else '2' if m0 == 'mla' else '1'; ld = cy == '2-p'
    f = m[-1] == 's' and m[:-1] in 'mov add sub eor lsl lsr asr sbc adc mul orr bic and rsb mvn'.split(); b = m[:-1] if f or m in ('addw', 'subw', 'movw') else m
    if re.fullmatch('it[te]*', m): it = len(m) - 1; x = ''
    elif m == 'nop': x = ''
    elif m == 'b': x = J(a[0])
    elif m == 'bl': x = 'lr=%d;' % nx + J(a[0]); ret.append(nx)
    elif m == 'bx': x = 'pc=lr;goto R;'
    elif m[:2] == 'cb': x = 'if(%s%s)' % ('!' * (m == 'cbz'), a[0]) + J(a[1])
    elif m == 'push': x = ''.join('sp-=4;W(u,sp,%s);' % r for r in rl[::-1]) + 'if(sp<lo)lo=sp;'
    elif m == 'pop': x = ''.join('%s=D(u,sp);sp+=4;' % r for r in rl) + 'goto R;' * br
    elif m in ('ldm', 'stm'): r0 = a[0].strip('!'); x = 't=%s;' % r0 + ''.join(('%s=D(u,t);' if m == 'ldm' else 'W(u,t,%s);') % r + 't+=4;' for r in rl) + (r0 + '=t;') * ('!' in a[0])
    elif m[:3] in ('ldr', 'str'):
        q = re.match(r'(.*), \[(\w+)(?:, ([^\]]*))?\](!?)(?:, (.*))?', s); ty = {'': 'u', 'd': 'u', 'b': 'uint8_t', 'h': 'uint16_t', 'sh': 'int16_t', 'sb': 'int8_t'}[m[3:]]
        x = 't=%s+%s;' % (q[2], op2(q[3].split(', ')) if q[3] else 0) + ''.join(('%s=D(%s,t+%d);' % (r, ty, 4 * i) if m[0] == 'l' else 'W(%s,t+%d,%s);' % (ty, 4 * i, r)) for i, r in enumerate(q[1].split(', '))) + (q[2] + '=t;') * len(q[4]) + ('%s=t+%s;' % (q[2], q[5]) if q[5] else '')
    elif b in ('add', 'sub', 'adc', 'sbc', 'rsb', 'cmp', 'cmn'):
        if b[0] == 'c': a = ['t'] + a; f = 1
        elif len(a) == 2: a = a[:1] + a
        u, v = a[1], op2(a[2:]); u, v = (v, u) if b == 'rsb' else (u, v); n = b in ('sub', 'sbc', 'rsb', 'cmp'); x = 'AD(%s,%s,%s%s,%s,%d);' % (a[0], u, '~' * n, v, 'C' if b[2] == 'c' else int(n), f) + 'if(sp<lo)lo=sp;' * (a[0] == 'sp')
    else:
        if b in ('eor', 'orr', 'and', 'bic', 'lsl', 'lsr', 'asr', 'ror', 'mul') and len(a) == 2: a = a[:1] + a
        h = lambda r, t: '(int16_t)(%s>>%d)' % (r, 16 * (t == 't')); ex = lambda t: dict(ub='(uint8_t)', uh='(uint16_t)', sb='(int8_t)', sh='(int16_t)')[t[0] + t[-1]]; x = ''
        if b in ('lsl', 'lsr', 'asr', 'ror'): y = sh(a[1], b, '(%s&255)' % a[2]); x = f * ('if(%s&255)C=%s;' % (a[2], sh(a[1], b, '((%s&255)-1)' % a[2]) + ('>>31' if b == 'lsl' else '&1')))
        elif b in ('eor', 'orr', 'and', 'bic'): y = a[1] + dict(eor='^', orr='|', bic='&~').get(b, '&') + op2(a[2:])
        elif b[1:4] == 'xta': y = a[1] + '+' + ex(b) + op2(a[2:])
        elif b[1:3] == 'xt': y = ex(b) + op2(a[1:])
        elif b[:3] in ('sml', 'smu'): y = h(a[1], b[4]) + '*' + h(a[2], b[5]) + '+' + (a + ['0'])[3]
        elif b == 'umull': x = 'w=(uint64_t)%s*%s;%s=w>>32;' % (a[2], a[3], a[1]); y = 'w'
        else: y = dict(mov='{s}', mvn='~{s}', movt='{0}&65535|(u){1}<<16', mul='{1}*{2}', mla='{1}*{2}+{3}', udiv='{2}?{1}/{2}:0', clz='{1}?__builtin_clz({1}):32', ubfx='{1}>>{2}&((1ull<<{3})-1)', bfi='{0}&~(((1ull<<{3})-1)<<{2})|({1}&((1ull<<{3})-1))<<{2}')[b].format(*a, s=b[0] == 'm' and len(b) == 3 and b[1] in 'ov' and op2(a[1:]))
        x += '%s=%s;' % (a[0], y) + f * ('N=%s>>31;Z=!%s;' % (a[0], a[0]))
    o.append('L%x:cy+=%s;p=%d;if(%s){%s}' % (ad, cy, ld, c, x))
sp.run(['llvm-objcopy', '-O', 'binary', '-j', '.text', '-j', '.rodata', e, e + '.bin'], check=True); en = int.from_bytes(open(e, 'rb').read()[24:28], 'little') & ~1
open(e + '.c', 'w').write('''#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u;uint8_t F[1<<16],M[1<<18],O[1<<13];u q,lo=-1;uint64_t cy;
static inline void*A(u a){if(a>>28==2)return M+(a&0x3ffff);if(a>>28==0)return F+(a&65535);if(a>>28==6)return O+(a&8191);q=0;if(a>>28==5)fread(&q,1,4,stdin);return&q;}
void mk(u v){printf("%%u:%%lu ",v,cy);if(v==99){u w=*(u*)(O+1024);printf("%%u %%u ",0x20040000-lo,w&1);for(u i=0;i<w>>8;i++)printf("%%02x",O[1032+i]);exit(0);}}
#define D(T,a) (*(T*)A(a))
#define W(T,a,v) if((a)>>28==4)mk(v);else*(T*)A(a)=v
#define SL(x,n) ((n)>31?0:(u)(x)<<(n))
#define SR(x,n) ((n)>31?0:(u)(x)>>(n))
#define SA(x,n) ((u)((int)(x)>>((n)>31?31:(n))))
#define RO(x,n) __builtin_rotateright32(x,n)
#define AD(d,a,b,c,f) {u x=a,y=b;w=(uint64_t)x+y+c;d=w;if(f)C=w>>32,N=w>>31&1,Z=!(u)w,V=((x^w)&(y^w))>>31&1;}
int main(int c,char**a){FILE*f=fopen("%s.bin","rb");if(!f||c<2||(unsigned)atoi(a[1])>sizeof O)return 2;fread(F,1,1<<16,f);fread(O,1,atoi(a[1]),stdin);u r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,lr,pc,t,N,Z,C,V,p=0,sp=0x20040000;uint64_t w;goto L%x;
%s
R:cy+=2;switch(pc){%s}return 1;}''' % (e, en, '\n'.join(o), ''.join('case %d:goto L%x;' % (r, r) for r in ret)))
sp.run(['clang', '-O0', '-w', '-fno-strict-aliasing', e + '.c', '-o', e + '.x'], check=True)
if sys.argv[2:]:
    import json; n = 0
    for nm, sd, x, want in json.load(open(sys.argv[2])):
        y = sp.run([os.path.abspath(e + '.x'), '32'], input=bytes.fromhex(sd + x), capture_output=True, check=True).stdout.decode().split(' '); assert (y[-1] if y[-2] == '1' else None) == want, nm; n += 1; m = [list(map(int, z.split(':'))) for z in y[:-3]]; d = lambda a: sum(v[1] - u[1] for u, v in zip(m, m[1:]) if u[0] == a) / 1e6
        if nm: print('%-15s %.2fM (KEM %.2f, evidence %.3f, memo %.2f) stack %s in %d' % (nm, m[-1][1] / 1e6, d(2), d(4), d(6), y[-3], len(x) // 2))
    print(n, 'cases equal to Python')
