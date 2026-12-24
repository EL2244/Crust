/* For step_test.c: what an instruction of AArch64, as objdump prints it, reads and writes. Addresses and counts have
 * places of their own: LOOSE marks what comes from a place that has held a secret. */
#define DUMP "objdump -d --no-show-raw-insn -M no-aliases /proc/%d/exe"
enum { CX, FLAGS = 31, SP = 31, PC, STATE, VECTOR = 32 }; /* sp has no mark, and leaves its bit to the flags */
enum { RESULT = 0, ARGUMENT = 0 };
static const set flags = BIT(FLAGS);

/* What may see a secret, on general, NEON and SVE registers: forms whose pages in Arm's A64 instruction set (DDI 0602)
 * promise data-independent time under PSTATE.DIT. Those of SVE need SVE2, and mla a fixed predicate. The vector bic on
 * registers and st1 of one lane rest on the timing tests (README, Security claims). */
static const char *const timed[] = {
    "adc adcs add adds and ands bic ccmp csel csinv csneg eor extr ldp ldpsw ldr ldrsw ldur lsrv madd msub orr "
    "sbc sbcs sbfm smaddl smsubl smulh stp str strb stur sub subs ubfm umulh csinc eon movk orn",
    "add and bic bif cmtst dup eor ext ins ldp ldr ldur mla mul neg orr rev64 shl smlal smlal2 smlsl smlsl2 smull "
    "smull2 sshl sshr ssra st1 stp str sub tbl trn1 umov ushl ushr uzp1 uzp2 zip1 zip2 addp bit ld1r not saddw saddw2 shrn shrn2 sli sshll sshll2 "
    "ssubw ssubw2 stur uaddw2 umlal umlal2 umlsl umlsl2 usra",
    "adr mla mul sqrdmlah sqrdmulh add and cadd dup lsl movprfx neg orr sel smulh ssra sub tbl tbx trn1 trn2"};
/* What compilers add. Arm promises nothing for fmov, or mrs and msr of the flags: their time is assumed to be fixed. */
static const char *const compiled[] = {"bfm csinc ldrb ldrh ldurb lslv orn rev mrs msr",
                                       "cmeq ld1 ld1r ld2 ld4 stur usra fmov", ""};
/* The assembly loads secrets to general registers, and stores them, in whole words, but for the limbs of 32 bits that
 * these units load and the bytes that LOAD and STORE write. */
static const char *const limbs = "LGET521 Lpair521* LTWICE521 Ltwice521 Ldouble521 Lstep521 Lfirst521 Lthree521* "
                                 "Lfastp521_double_neon* Lfastp521_double_add_neon*";

static int named(const char *s, int *size) {
  const char *dot = strchr(s, '.'), *kinds = "bhsdq";
  if (!*s || !s[1] || !strchr("0123456789", s[1])) return -1;
  if (*s == 'x' || *s == 'w') return *size = *s == 'x' ? 8 : 4, atoi(s + 1);
  if (*s == 'z' && !dot) return *size = 16, VECTOR + atoi(s + 1); /* movprfx */
  if (strchr("vz", *s) && dot)
    return *size = (atoi(dot + 1) ? atoi(dot + 1) : 1)
                   << (strchr(kinds, dot[1 + strspn(dot + 1, "0123456789")]) - kinds),
           VECTOR + atoi(s + 1);
  return strchr(kinds, *s) ? *size = 1 << (strchr(kinds, *s) - kinds), VECTOR + atoi(s + 1) : -1;
}

/* An operand that is no register: a number, an address, a lane, a shift, a condition, a predicate, or a name that goes
 * with the instruction. Of the system's registers, those are known that hold no result of an instruction, and the flags. */
static int no_register(const char *m, const char *s) {
  if (listed("mrs msr", m)) return *s == '#' || listed("nzcv dit s3_3_c4_c2_5 tpidr_el0", s);
  return strchr("#[", *s) || !s[strspn(s, "0123456789abcdefx")] || (*s == 'p' && strchr("0123456789", s[1])) ||
         listed("lsl lsr asr ror msl uxt* sxt* eq ne cs hs cc lo mi pl vs vc hi ls ge lt gt le al nv", s) ||
         listed("prf* dsb isb ptrue", m);
}

static void decode(op *o) {
  char text[200], *m = strtok(strcpy(text, o->text), "\t "), *rest = strtok(0, "<"), *memory;
  if (rest && strstr(rest, "//")) *strstr(rest, "//") = 0;
  int sve = rest && (*rest == 'z' || strstr(rest, "{z") || strstr(rest, " z")), merges = rest && strstr(rest, "/m");
  for (memory = rest; sve && (memory = strpbrk(memory, "[]")) && listed("adr", m);)
    *memory = ' '; /* a sum, not an address */
  memory = rest ? strstr(rest, " [") : 0;
  int n = 0, r[12] = {0}, size = 0, last = 0, load = listed("ld*", m), store = listed("st*", m),
      sp = rest && !strncmp(rest, "sp,", 3);
  int pure = listed("add adds sub subs adc adcs sbc sbcs and ands orr orn eor eon bic bics madd msub smaddl smsubl "
                    "umaddl umsubl umulh smulh "
                    "ubfm sbfm extr lslv lsrv asrv rorv rev* rbit csel csinc csinv csneg movz movn adr adrp mrs sdiv "
                    "udiv movi mvni dup umov smov fmov mul "
                    "smull* umull* shl sshr ushr sshl ushl sshll* ushll* ext tbl zip* uzp* trn* cm* not neg xtn shrn "
                    "addp uaddl* uaddw* saddl* saddw* ssubw* lsl "
                    "sqrdmulh sel dupm movprfx rdvl",
                    m);
  int adds =
      listed("movk bfm ins mla mls smlal* smlsl* umlal* umlsl* ssra usra sli sri bif bit bsl xtn2 shrn2 sqrdmlah cadd tbx", m);
  int jump = listed("b b.* bl br blr ret cb* tbz tbnz msr", m), test = listed("ccmp ccmn", m);
  o->aimed = listed("br blr", m);
  o->unknown = !(pure || adds || jump || test ||
                 listed("ptrue pfalse setffr hint prfm prfum isb dsb sb ldr* ldur* ldp* ld1 ld1r ld2 ld3 ld4 str* "
                        "stur* stp st1 st2 st3 st4",
                        m));
  /* Predicates need no marks: what could make one from a secret is not listed, or not known, as loads of SVE. */
  o->unknown |= memory && (sve || *rest == 'p') && !listed("prf*", m);
  if (memory) *memory = 0, memory += 2;
  int lane = rest && strchr(rest, '[') && (strchr(rest, '[') < rest + strcspn(rest, ",") || strstr(rest, "}["));
  for (char *w = rest ? strtok(rest, " ,{}\t") : 0, *dash; w; w = strtok(0, " ,{}\t")) {
    if (n >= 8) return (void)(o->unknown = 1);
    if (*w == 'p' && !n && sve)
      r[n++] = -1; /* a predicate is written */
    else if (listed("xzr wzr sp wsp", w))
      size = size ? size : *w == 'w' ? 4 : 8, r[n++] = -1;
    else if ((r[n] = named(w, &last)) >= 0)
      size = size ? size : last, n++;
    else
      o->unknown |= !no_register(m, w);
    if ((dash = strchr(w, '-')) && *w == 'v')
      for (int to = named(dash + 1, &last); r[n - 1] != to; n++) r[n] = VECTOR + (r[n - 1] + 1) % 32;
  }
  int kind = 0;
  for (int i = 0; i < n; i++) kind |= r[i] >= VECTOR;
  if (sve) kind = 2;
  o->untimed = !listed("b.* cb* tbz tbnz", m) && !listed(timed[kind], m) &&
               (assembly(o->function) || !listed(compiled[kind], m));
  for (int i = 0; i < n; i++) {
    int written = load || (i == 0 && !store && !jump && !test);
    if (written) o->out |= BIT(r[i]);
    if (!written || lane || merges || !(pure || load) || (n == 1 && listed("orr bic", m)))
      o->in |= BIT(r[i]);
  }
  if (listed("bfm", m) && size == 8) { /* compilers fill a register by halves, whatever it held */
    if (strstr(o->text, ", #0, #31")) o->in = BIT(r[1]), o->out8 = o->out, o->out = 0;
    if (strstr(o->text, ", #32, #31")) o->in = BIT(r[1]), o->in8 = o->out;
  }
  int nzcv = strstr(o->text, "nzcv") != 0;
  if (listed("adc* sbc* cs* ccm* b.*", m) || (nzcv && !jump)) o->in |= flags;
  if (listed("adds subs adcs sbcs ands bics ccm*", m) || (nzcv && jump)) o->out |= flags;
  o->mode = strstr(o->text, "dit, #0x1") ? WRITE : listed("dsb", m) ? HALF : listed("sb isb", m) ? BARRIER : 0;
  if (listed("ret", m) && !n) o->in |= BIT(30);
  if ((jump && !nzcv) || sp || listed("sdiv udiv", m)) o->clean |= o->in;
  if (listed("bl blr", m)) o->out = BIT(30);
  if (!memory) return;
  place p = {size, -1, -1, 0, 0, 0};
  char *after = strchr(memory, ']'), *w;
  *after++ = 0;
  p.base = (w = strtok(memory, " ,"), *w == 's' ? SP : named(w, &last));
  o->unknown |= p.base < 0;
  while ((w = strtok(0, " ,")))
    if (*w == '#')
      *(p.index < 0 ? &p.by : &(int64_t){0}) = p.shift = atoi(w + 1);
    else if (strchr("xwz", *w))
      p.index = named(w, &last), o->unknown |= p.index < 0 && !listed("xzr wzr", w);
    else
      p.extend = listed("sxtw", w) ? 's' : listed("uxtw", w) ? 'u' : 0;
  o->clean |= BIT(p.base == SP ? -1 : p.base) | BIT(p.index) | BIT(named(after + strspn(after, ", "), &last));
  if (size <= 8 && r[0] < VECTOR) p.size = strchr(m + 2, 'b') ? 1 : strchr(m + 2, 'h') ? 2 : strstr(m, "sw") ? 4 : size;
  if (listed("ld1r", m)) p.size = 8; /* or less */
  if (listed("ld2 ld3 ld4 st2 st3 st4", m) || lane)
    p.size *= n;
  else
    for (; (load || store) && o->parts < n; o->parts++) o->part[o->parts] = r[o->parts];
  if (load && p.size < 8 && r[0] < VECTOR && assembly(o->function))
    o->untimed |= p.size < 4 || !listed(limbs, o->function);
  if (store && p.size * n < 8 && assembly(o->function)) o->untimed |= !listed("Lreverse", o->function);
  if (load) o->load = p;
  if (store) o->store = p;
}
static uint64_t lanes(pid_t child, int mask) { return (uint64_t)(child + mask); } /* not called */
