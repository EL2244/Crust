#!/usr/bin/env python3
"""cfuzz.py SEED DIR: random C functions, lowered as Clang/lower.py lowers the C.  In DIR: c.ll and calls."""
import random,sys,subprocess,re,os
seed=int(sys.argv[1]); R=random.Random(seed); d=sys.argv[2]; os.makedirs(d,exist_ok=True)
T=["uint8_t","int8_t","uint16_t","int16_t","uint32_t","int32_t","uint64_t","int64_t","unsigned __int128","__int128","_Bool","char"]
def e(t,n):
    if n==0 or R.random()<.12: return f"(({t})"+R.choice(["a","b","c","0","1","7","-1","255","0x80000000u","63"])+")"
    u=R.choice(T); x=lambda: e(t,n-1); y=lambda s: e(s,n-1)
    U="uint64_t"
    return "(("+t+")"+R.choice([
     lambda:f"({x()} {R.choice('&|^')} {y(u)})", lambda:f"({x()} {R.choice('+-*')} {y(u)})", lambda:f"(~{x()})", lambda:f"(!{x()})",
     lambda:f"({x()} {R.choice('/%')} ({y(u)} | 1))", lambda:f"({y(U)} {R.choice(['<<','>>'])} ({y(u)} & 31))", lambda:f"({x()} >> ({y(u)} & 7))",
     lambda:f"({x()} {R.choice(['<','<=','>','>=','==','!='])} {y(u)})", lambda:f"({y(u)} ? {x()} : {y(u)})", lambda:f"({y(u)} {R.choice(['&&','||'])} {x()})",
     lambda:f"pick((struct S){{ {y('uint8_t')}, {y(U)}, {y('int16_t')}, {{ {y('uint32_t')}, 2, {y('uint32_t')} }} }}, {y(U)} % 5)",
     lambda:f"mk({y(U)}, {y('uint8_t')}).{R.choice(['x','y','z','w[2]'])}", lambda:f"two({y(U)},{y('int32_t')}).{R.choice('pq')}",
     lambda:f"tab[{y(U)} % 3].{R.choice(['x','y','z','w[1]'])}", lambda:f"pk[{y(U)} % 2].{R.choice(['a','b','c','in.p','in.q'])}" if R.random()<.5 else f"pq[{y(U)} % 2].{R.choice(['a','b','c'])}",
     lambda:f"fn[{y(U)} % 3]({y(U)}, {y('uint16_t')})", lambda:f"bytes({y(U)}, {y(U)} % 9)", lambda:f"sw({y('int32_t')} & 15)", lambda:f"str[{y(U)} % 9]", lambda:f"bf({y('uint32_t')})", lambda:f"un({y(U)})",lambda:f"loop({y(U)},{y(U)}%7)"])()+")"
H=r'''#include <stdint.h>
#include <string.h>
struct S { uint8_t x; uint64_t y; int16_t z; uint32_t w[3]; };
struct T { int64_t p; int32_t q; };
struct __attribute__((packed)) K { uint8_t a; uint32_t b; int16_t c; struct T in; };
struct __attribute__((packed)) Q { uint8_t a; uint64_t b; int16_t c; };
static const struct S tab[3] = {{1, 2, -3, {4, 5, 6}}, {200, -1, 7}, {0}};
static const struct K pk[2] = {{1, 2, -3, {4, -5}}, {9, 8, 7, {-6, 5}}};
static const struct Q pq[2] = {{1, 2, -3}, {9, -8, 7}};
static const char str[] = "a\\\";\xff\0b\n";
static int64_t pick(struct S s, uint64_t i) { switch (i) { case 0: return s.x; case 1: return s.y; case 2: return s.z; case 3: return s.w[0]; default: return s.w[2]; } }
static struct S mk(uint64_t a, uint8_t b) { struct S s = {b, a, (int16_t)a, {0, 1, (uint32_t)(a >> 9)}}; return s; }
static struct T two(uint64_t a, int32_t b) { return (struct T){(int64_t)a, b}; }
static uint32_t f0(uint64_t a, uint16_t b) { return a >> 7 ^ b; } static uint32_t f1(uint64_t a, uint16_t b) { return (uint32_t)a / (b | 1u); } static uint32_t f2(uint64_t a, uint16_t b) { return (int16_t)b; }
static uint32_t (*const fn[3])(uint64_t, uint16_t) = {f0, f1, f2};
static uint64_t bytes(uint64_t a, uint64_t i) { uint8_t m[21]; memset(m, 0x81, 21); memcpy(m + i, &a, 8); uint64_t r = 0; for (int j = 0; j < 21; j += 2) r = r * 5 + m[j]; uint32_t q; memcpy(&q, m + i + 3, 4); return r ^ q; }
static int sw(int x) { int r = 0; switch (x) { case 1: r++; case 2: r += 3; break; case 5: case 9: r = -4; default: r *= 2; r++; } return r; }
static int bf(uint32_t x) { struct { int a : 3; unsigned b : 9; int c : 20; } s = {x, x >> 3, x >> 12}; return s.a + s.b + s.c; }
static uint64_t un(uint64_t x) { union { uint64_t w; uint8_t b[8]; int16_t h[4]; } u = {x}; u.b[1] ^= 0x5a; return u.h[0] + u.w; }
static uint64_t loop(uint64_t x, uint64_t n) { uint64_t v[7] = {1, 2, 3}; uint64_t *p = v + 7; while (p > v + n) { --p; *p += x; x = x * 3 + *p; if (x & 4) continue; x ^= 1; } return x; }
'''
N=40
src=H+"".join(f"uint64_t call{i}(uint64_t a, uint64_t b, uint64_t c) {{ unsigned __int128 v = {e(R.choice(T),3)}; return (uint64_t)v ^ (uint64_t)(v >> 64); }}\n" for i in range(N))
open(d+"/a.c","w").write(src)
w=lambda:R.choice([0,1,2,255,2**31,2**32-1,2**63,2**64-1,R.getrandbits(8),R.getrandbits(33),R.getrandbits(64)])
calls=[(i,w(),w(),w()) for i in range(N) for _ in range(6)]
open(d+"/calls","w").write("".join(f"call{i} {a} {b} {c}\n" for i,a,b,c in calls))
subprocess.run(f"clang-18 -w -std=c99 -O2 -Xclang -disable-llvm-passes -fno-discard-value-names -c -emit-llvm {d}/a.c -o {d}/a.bc && opt-18 -S --internalize-public-api-list={','.join(f'call{i}' for i in range(N))} -passes='internalize,always-inline,function(lower-expect,sroa,dce),globaldce,strip-dead-prototypes' {d}/a.bc -o {d}/b.txt",shell=True,check=True)
open(d+"/c.ll","w").write(re.sub(r"(?m)^(;|source_filename).*\n| +; preds = .*","",open(d+"/b.txt").read()))
