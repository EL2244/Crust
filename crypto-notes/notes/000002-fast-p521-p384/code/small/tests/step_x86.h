/* For step_test.c: what an instruction of x86-64, as objdump prints it, reads and writes. LOOSE marks what a load to a
 * general register or the flags gets while a secret is among the last 64 words stored (chapter 13; the caller has just
 * stored the key); registers lose it at a barrier and after 64 more stores. */
#include <cpuid.h>
#define DUMP "objdump -d --no-show-raw-insn -M intel /proc/%d/exe"
enum { BP = 4, AX = 10, CX, DX, PC = 16, SP = 19, VECTOR, MASK = 52, C = 60, O, Z }; /* struct user_regs_struct first */
enum { RESULT = AX, ARGUMENT = 14 };
static const set flags = (set)7 << C;

/* What may see a secret. In each list come first the instructions on Intel's list of data operand independent timing
 * (of May 2022), then those that are not on it, whose time is assumed to be fixed (README.md). */
static const char *const timed =
    "adc adcx add adox and andn bt bts cmovae cmovb cmove cmovl cmp dec imul inc kortestb kortestw lea mov movsx movzx "
    "mulx neg or sar sbb shl shlx shr shrx sub vbroadcasti64x2 vinserti128 vmovd vmovdqa64 vmovdqu vmovdqu64 "
    "vmovq vmovshdup vpaddd vpaddq vpaddusb vpalignr vpand vpandq vpblendd vpblendmq vpblendvb vpblendw vpcmpeqq vpcmpltuq vpermd "
    "vpermi2q vpermq vpermt2q vpextrq vpinsrq vpmadd52huq vpmadd52luq vpmovq2m vpmovzxwq vpmuldq vpmuludq vpor "
    "vporq vpshrdq vpshufb vpshufd vpsignd vpslld vpsllq vpsllvd vpsllvq vpsllw vpsrad vpsraq vpsravd vpsrldq "
    "vpsrlq vpsrlw vpsubb vpsubd vpsubq vpternlogq vptest vptestmq vptestnmq vpunpckhdq vpunpckhqdq vpunpckldq vpunpcklqdq vpunpcklwd "
    "vpxor vpxorq xor "
    /* on the list of February 2026 */
    "valignq vbroadcasti128 vextracti64x4 vinserti64x4 vpaddw vpandn vpsrlvq vpsubw vshufi64x2 "
    /* in the routines alone */
    "btr cmovne kandb kandw kmovb knotb korb kshiftrb kxorb movsxd not sete setne test valignq vbroadcasti128 "
    "vextracti128 vextracti64x2 vextracti64x4 vgf2p8affineqb vinserti32x4 vinserti64x2 vinserti64x4 vmovddup "
    "vmovdqa vmovdqa32 vmovsldup vpacksswb vpackusdw vpaddb vpaddw vpalignr vpandn vpandnq vpcmpeqb vpcmpeqd "
    "vpcmpgtb vpcmpgtd vpcmpltud vpcmpnltud vperm2i128 vpermi2d vpermilpd vpermpd vpermt2d vpermt2w vpermw "
    "vpmovb2m vpmovm2b vpmovsxbd vpmovzxbq vpslldq vpsraw vpsrld vpsrlvd vpsrlvq vpsubw vptestmb vptestmd "
    "vptestmw vpunpckhbw vpunpckhdq vpunpckhwd vpunpcklbw vpunpckldq vpxord vshufi64x2 "
    /* assumed; decode keeps the counts of the shifts public */
    "bzhi rorx sarx shld shrd vpbroadcastd vpbroadcastq "
    "cmc vblendpd vblendvpd vblendvps vmovaps vmovhpd vmovhps vmovlpd vmovlps vpbroadcastw vpermb vpermi2b vpmultishiftqb "
    "vshufpd vshufps";
static const char *const compiled = /* what compilers add */
    "cmova cmovbe cmovne cmovns cmovs movd movdqa movdqu movq movsxd mul not packuswb paddq pand pcmpeqd pop por "
    "pshufd pshuflw psllq psrld psrldq psrlq psubq punpckhqdq punpcklqdq push pxor setae setb sete setne test "
    /* assumed */
    "andpd andps bswap movapd movaps movlhps movsd movupd movups orps shufps unpckhpd";

static int named(const char *s, int *partial) {
  static const char *const old[] = {[4] = "bp", "bx", [10] = "ax", "cx", "dx", "si", "di", [19] = "sp"};
  size_t n = strlen(s);
  *partial = 0;
  if (strchr("xyz", *s) && !strncmp(s + 1, "mm", 2)) return VECTOR + atoi(s + 3);
  if (*s == 'k' && n == 2) return MASK + s[1] - '0';
  if (*s == 'r' && atoi(s + 1) >= 8)
    return *partial = strchr("wb", s[n - 1]) != 0, (int[]){9, 8, 7, 6, 3, 2, 1, 0}[atoi(s + 1) - 8];
  *partial = !(n == 3 && strchr("re", *s));
  for (int i = 0; i < 20; i++)
    if (old[i] && (*partial ? n == 2 ? *s == *old[i] && (s[1] == old[i][1] || (strchr("lh", s[1]) && old[i][1] == 'x'))
                                     : n == 3 && !strncmp(s, old[i], 2) && s[2] == 'l'
                            : !strcmp(s + 1, old[i])))
      return i;
  return -1;
}

static place address(char *s, const char *comment, int *unknown) {
  static const char *const sizes[] = {"BYTE", "WORD", "DWORD", "QWORD", "XMMWORD", "YMMWORD", "ZMMWORD"};
  place p = {0, -1, -1, 0, 0, 0};
  int partial;
  for (int i = 0; i < 7; i++)
    if (!strncmp(s, sizes[i], strlen(sizes[i]))) p.size = 1 << i;
  if (strstr(s, "fs:")) p.size = 0; /* the thread's own words */
  if (strstr(s, "[rip")) return p.by = (int64_t)strtoull(comment, 0, 16), p;
  for (s = strchr(s, '[') ? strchr(s, '[') : strchr(s, ':'); *s && *s != ']';) {
    char sign = *s++, term[24] = "", *star;
    sscanf(s, "%23[^]+-]", term), s += strlen(term);
    if (*term == '0')
      p.by += (int64_t)strtoull(term, 0, 16) * (sign == '-' ? -1 : 1);
    else if ((star = strchr(term, '*')))
      *star = 0, p.index = named(term, &partial), p.shift = __builtin_ctz((unsigned)atoi(star + 1));
    else
      p.base = named(term, &partial);
    *unknown |= *term != '0' && named(term, &partial) < 0;
  }
  return p;
}

static void decode(op *o) {
  char text[300], *m, *w[5], *comment = strchr(strcpy(text, o->text), '#'), *end;
  int n = 0, r[5], partial[5] = {0};
  if (comment) *comment++ = 0;
  text[strcspn(text, "<")] = 0;
  for (m = strtok(text, " "); listed("rep repz notrack bnd data16 cs {vex} {evex}", m) && (end = strtok(0, " "));
       m = end)
    o->repeat |= *m == 'r';
  while (n < 5 && (w[n] = strtok(0, ","))) w[n] += strspn(w[n], " "), n++;
  if (n == 5 && strtok(0, ",")) return (void)(o->unknown = 1);
  int pure = listed("mov movabs movzx movsx movsxd lea movq movd movdq* movap* movup* movs stos rorx shlx shrx sarx "
                    "mulx andn bzhi pshufd pextr* pop k* v*",
                    m) &&
             !listed("vpmadd52* vpternlog* vpermi2* vpermt2* vpdp* vpshldv* vpshrdv*", m);
  int test = listed("cmp test bt vptest ptest kortest* ktest*", m),
      jump = *m == 'j' || listed("call push prefetch* vldmxcsr", m);
  int none;
  o->aimed = listed("call jmp", m) && n == 1 && (strchr(w[0], '[') || named(w[0], &none) >= 0);
  int plain =
      listed("not bswap xchg cmov* set* movhps movlps movhlps movlhps movsd movss shufp* unpck* andp* andnp* orp* "
             "xorp* vshufp* vunpck* vandp* vandnp* vorp* vxorp* p* vp* vmov* vinsert* vextract* vblend* vperm* vbroadcast* vshufi* "
             "valign* vgf2p8affineqb",
             m) &&
      !listed("popcnt pushf* popf* pdep pext pcmpi* pcmpestr* vpcmpi* vpcmpestr* vpgather* vpscatter* vpcompress* "
              "vpexpand* vpmaskmov*",
              m);
  int sums = listed(
      "add sub and or xor adc sbb neg inc dec imul mul shl shr sar shld shrd rol ror adcx adox bts btr cmc andn bzhi", m);
  o->unknown = !(plain || sums || test || jump || (pure && *m != 'v') ||
                 listed("ret leave cqo cdq cdqe nop endbr64 lfence vzero* vstmxcsr clc stc cmc fldz fstp emms div idiv", m));
  o->untimed = !jump && !listed(timed, m) && (assembly(o->function) || !listed(compiled, m));
  if (listed("vldmxcsr", m)) o->mode = WRITE;
  if (listed("lfence", m)) o->mode = BARRIER;
  if (listed("vpmadd* vpmul* pmadd* pmul*", m)) o->mode = PRODUCT;
  if (listed("nop", m) || !strcmp(o->text, "xchg   ax,ax")) return;
  pure |= listed("imul", m) && n == 3;
  for (int i = 0; i < n; i++) {
    char *brace = strstr(w[i], "{k");
    if (brace) o->mask = MASK + brace[2] - '0', o->in |= BIT(o->mask), pure &= strstr(brace, "{z}") != 0;
    w[i][strcspn(w[i], "{")] = 0;
    if ((r[i] = -1, strpbrk(w[i], "[:"))) {
      place p = address(w[i], comment, &o->unknown);
      set used = BIT(p.base) | BIT(p.index);
      if (listed("lea", m)) {
        o->in |= used;
        continue;
      }
      o->clean |= used | BIT(o->mask ? o->mask : -1);
      if (i == 0 && !test && !jump) o->store = p;
      if ((i > 0 || !pure || jump || test) && !listed("prefetch*", m)) o->load = p;
    } else {
      w[i][strcspn(w[i], " ")] = 0, r[i] = named(w[i], &partial[i]);
      int written = !test && !jump && (i == 0 || (i == 1 && listed("mulx xchg", m)));
      int low = partial[i] && strchr("lb", w[i][strlen(w[i]) - 1]);
      if (written) *(low ? &o->out8 : &o->out) |= BIT(r[i]);
      if (!written || !(pure || listed("set*", m)) || (partial[i] && !low)) *(low ? &o->in8 : &o->in) |= BIT(r[i]);
      if (strchr("yz", *w[i])) o->wide |= BIT(r[i]) & o->in;
      if (written && *m == 'v' && r[i] >= VECTOR && r[i] < MASK) o->above = BIT(r[i]), o->upper = *w[i] != 'x';
      /* else a number, an address, or the stack of x87, which only END touches */
      o->unknown |= r[i] < 0 && w[i][strspn(w[i], "0123456789abcdefx")] && !listed("st*", w[i]);
    }
  }
  if (listed("bt bts btr btc", m) && o->load.size) o->clean |= BIT(r[1]); /* the number of the bit moves the address */
  if (listed("sarx shld shrd", m)) o->clean |= BIT(r[2]);              /* the count */
  if (strstr(o->text, "fs:") && !o->load.size) o->untimed = 1;            /* no marks there */
  if (o->mask && o->store.size) o->load.size = 0, o->element = listed("vmovdq*", m) ? atoi(m + 7) / 8 : 0;
  const char *when = *m == 'j' ? m + 1 : listed("set*", m) ? m + 3 : listed("cmov*", m) ? m + 4 : "";
  set read = BIT(listed("b ae be a", when) || listed("adc sbb adcx cmc", m) ? C : -1) |
             BIT(listed("o no l ge le g", when) || listed("adox", m) ? O : -1) |
             BIT(listed("e ne s ns p np be a l ge le g", when) ? Z : -1);
  if (n >= 2 && r[n - 1] >= 0 && r[n - 1] == r[n - 2] && !o->mask && !partial[0] &&
      listed("xor sub sbb pxor xorp* vpxor* vxorps kxor*", m))
    o->in = o->wide = 0;
  o->in |= read;
  if (listed("cmov*", m) && o->load.size) o->clean |= read; /* if not taken, it may skip the load */
  if (sums || test)
    o->out |= listed("adcx bt bts btr cmc", m) ? BIT(C)
              : listed("adox", m)      ? BIT(O)
              : listed("inc dec", m)   ? flags ^ BIT(C)
              : listed("rol ror", m)   ? flags ^ BIT(Z)
                                       : flags;
  if (sums && r[n - 1] == CX && partial[n - 1]) o->in |= flags; /* a shift by 0 keeps them */
  if (listed("shl shr sar shld shrd rol ror", m) && *w[n - 1] == '0') {
    int quad = *w[0] == 'Q' || (*w[0] == 'r' && !strchr("dwb", w[0][strlen(w[0]) - 1]));
    if (strtol(w[n - 1], 0, 16) % (quad ? 64 : 32) == 0) o->out &= ~flags;
  }
  if (listed("clc stc cmc", m)) o->out = BIT(C), o->in = listed("cmc", m) ? BIT(C) : 0;
  if (listed("mulx", m)) o->in |= BIT(DX);
  if (listed("div idiv", m)) o->in |= BIT(DX), o->out |= flags;
  if ((listed("mul imul div idiv", m) && n == 1) || listed("cqo cdq", m))
    o->in |= BIT(AX), o->out = (o->out & flags) | BIT(AX) | BIT(DX), o->out8 = 0, o->store.size = 0;
  if (listed("vzero*", m)) o->above = (set)65535 << VECTOR;
  if (listed("vzeroall", m)) o->out = o->above;
  if (listed("call push", m)) o->store = (place){8, SP, -1, 0, 0, -8};
  if (listed("ret pop", m)) o->load = (place){8, SP, -1, 0, 0, 0};
  if (listed("leave", m)) o->load = (place){8, BP, -1, 0, 0, 0}, o->out = o->clean = BIT(BP);
  if (listed("ret call j* vldmxcsr", m)) o->clean |= o->in, o->target = o->load.size ? 1 + listed("call j*", m) : 0;
  if (listed("ret call push pop", m)) o->clean |= BIT(SP);
  if (o->repeat || listed("jrcxz jecxz", m)) o->clean |= BIT(CX);
}

static uint64_t lanes(pid_t child, int mask) {
  static uint64_t state[2048];
  unsigned a, at, c, d;
  __cpuid_count(13, 5, a, at, c, d);
  ptrace(PTRACE_GETREGSET, child, NT_X86_XSTATE, &(struct iovec){state, sizeof state});
  return state[at / 8 + (unsigned)mask - MASK];
}
