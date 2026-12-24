/* A reader of programs for tests that include oracle.h. */
/* follow reads each program before it runs. Programs do not branch on data, so one run shows for all inputs that
 * weights and places stay in bounds, that no element is read before it is written, that a call on secrets reads each
 * byte of its inputs once, and that no element depends on a key or nonce when the call ends. The seed is left to
 * step_test and residue_test. */
static const field *real;
static struct {
  int weight, carried, open, secret, checked, loose, moved; /* loose: as a routine left it; moved: by GET or WADD */
} word[MEMORY];     /* of the element or number that starts there */
static int secrets; /* the inputs are secret, and END has not cleared yet */
static struct { const uint8_t *from, *to; } loaded[24];
static int loads;

static void follow_load(const uint8_t *from, int n) {
  for (int i = 0; i < loads; i++)
    if (from < loaded[i].to && loaded[i].from < from + n) FAIL("an input is read twice");
  if (loads == 24) FAIL("too many inputs");
  loaded[loads].from = from, loaded[loads++].to = from + n;
}

static void follow_element(enum code code, int d, int a, int b) {
  if (d >= at(CAPACITY - 8) || a >= at(CAPACITY - 8) || b >= at(CAPACITY - 8)) FAIL("out of elements");
  if (!word[a].weight || !word[b].weight) FAIL("instruction %d reads what was not written", code);
  /* What PLUS and MINUS leave is the first factor of a product, or is taken from zero. */
  int zero = code == MINUS && word[a].open < 0, copy = code == MOV || code == FILL;
  if ((word[a].open > 0 && code != MUL && code != MULBY) || (word[b].open > 0 && !zero)) FAIL("an open sum is read");
  if (code == LESS && !(word[a].carried && word[b].carried)) FAIL("LESS takes carried elements");
  word[d].open = code == PLUS || code == MINUS ? 1 : copy && (a == at(0) || word[a].open < 0) ? -1 : 0;
  int weight = 1;
  if (code == ADD) weight = word[a].weight + word[b].weight;
  if (code == MOV || code == FILL) weight = word[a].weight;
  if (weight > MAX_WEIGHT) FAIL("a sum is too heavy");
  word[d].weight = weight;
  word[d].carried = code == MOV || code == FILL ? word[a].carried : code != SCAN && code != LESS;
  word[d].secret = word[a].secret | word[b].secret;
}

/* TWICE, STEP and tables take limbs as a product, a sum or a difference leaves them. */
static void carried(int first, int count) {
  for (int i = first; i < first + count * real->unit; i += real->unit)
    if (!word[i].weight || !word[i].carried || word[i].open > 0) FAIL("element %d is not carried", (i - FIELD_AT) / real->unit);
}

/* follow_rounds: the count elements from d + from on are read, and all up to d + room may be written. */
static void follow_rounds(int d, int from, int count, int room, int secret) {
  carried(d + from * real->unit, count);
  for (int i = from; i < from + count; i++) secret |= word[d + i * real->unit].secret;
  for (int i = 0; i < room; i++) word[d + i * real->unit].secret |= secret;
  if (d + room * real->unit > at(CAPACITY - 8)) FAIL("out of elements");
}

static void follow_end(void) {
  for (int i = 0; i < MEMORY; i++) {
    if (i >= FIELD_AT && word[i].secret) FAIL("a secret stays in element %d", (i - FIELD_AT) / real->unit);
    word[i].secret = 0;
  }
  secrets = 0;
}

static int parted, again, force; /* runs of ONCE_KEY and ONCE_BOTH; whether verify is made to fall back */
static const uint64_t *forced;   /* one more program whose sum force makes undecided */

static int past; /* verify is made to go on behind the routines */

static int follow(const uint64_t *program, uint64_t *w, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1,
                  uint8_t *out) {
  const uint64_t *pc = program, *loop = program;
  for (int turns = 0, unit = real->unit;;) {
    enum code code = *pc & 255;
    int n = *pc >> 8 & 255, d = *pc >> 16 & 65535, a = *pc >> 32 & 65535, b = *pc >> 48;
    pc++;
    if (code >= MUL && code != NEXT && !n) FAIL("no elements");
    if ((code >= MUL && code <= MOV) || (code >= PLUS && code <= LESS)) {
      int length = n * unit, b_length = code == MULBY ? unit : length;
      if (a != d && a < d + length && d < a + length) FAIL("a overlaps the result in part");
      if (code != SQR && code != MOV && (b != d || b_length < length) && b < d + length && d < b + b_length)
        FAIL("b overlaps the result in part");
    }
    switch (code) {
    case END:
      for (int i = DIGITS_AT; i < SCRATCH_AT && c->method & 255 && program == c->store + c->start[ECDH]; i++)
        if (word[i].weight % 4) FAIL("a word of digits is left without its top");
      if (n) follow_end();
      int status = real->run(program, w, tables, in0, in1, out);
      parted += program == c->store + c->start[ONCE_KEY];
      again += program == c->store + c->start[ONCE_BOTH];
      if (force && (program == c->store + c->start[ONCE_BOTH_SUM] || program == forced)) memset(w + SLOT * T3, 0, 72);
      static int timed; /* ONCE_G_SUM follows TIMES_KEY */
      if ((force || past) && program == c->store + c->start[timed ? ONCE_G_SUM : ROUTINE_SUM]) memset(w + SLOT * T3, 0, 72), timed = 0;
      if (program == c->store + c->start[TIMES_KEY] || program == c->store + c->start[SCALARS]) timed = program == c->store + c->start[TIMES_KEY];
      return status;
    case CHECK:
      if (word[a].loose) FAIL("CHECK takes reduced numbers");
      word[a].checked = 1;
      break;
    case LOAD:
      if (secrets) follow_load((a ? in1 : in0) + b, n);
      word[d].secret = secrets, word[d].checked = 0;
      break;
    case STORE:
      if (word[SLOT * RR].secret && !word[a].checked) FAIL("r or s is not checked");
      break;
    case WADD:
      word[d].secret = word[a].secret | word[b].secret, word[d].checked = 0;
      word[d].loose = word[a].loose | word[b].loose, word[d].moved = 1;
      break;
    case REDUCE: word[d].secret = word[a].secret, word[d].checked = word[d].loose = 0; break;
    case WMUL:
      if (n > 9) FAIL("WMUL on more than a number");
      word[d].secret |= word[a].secret, word[d].checked = 0;
      break;
    case INVERT:
      if (word[a].secret && n >> 4) FAIL("a secret is inverted in variable time");
      if ((pc[1] & 255) == INVERT && (d & 2047) == (int)(pc[1] >> 32 & 65535)) FAIL("INVERTs in a row have to be independent");
      word[d & 2047].secret = word[a].secret, word[d & 2047].checked = 0;
      break;
    case DIGITS:
      if (d + n > 4 * (SCRATCH_AT - DIGITS_AT)) FAIL("too many digits");
      for (int i = DIGITS_AT; i < SCRATCH_AT && !d; i++) word[i].weight = 0; /* a sum begins */
      if (secrets && word[DIGITS_AT + d / 4].weight > d % 4) FAIL("a digit is written again");
      for (int i = d; i < d + n; i++) word[DIGITS_AT + i / 4].weight = i % 4 + 1;
      break;
    case SET:
      if (word[a].loose) FAIL("SET takes reduced numbers");
      word[d].secret = word[a].secret, word[d].weight = word[d].carried = 1, word[d].open = 0;
      break;
    case GET:
      if (!word[a].weight || word[a].open > 0) FAIL("GET reads what was not written, or not carried");
      word[d].secret = word[a].secret, word[d].checked = word[d].loose = 0, word[d].moved = 1;
      break;
    case MUL:
    case ADD:
    case SUB:
    case PLUS:
    case MINUS:
    case LESS:
      for (int i = 0; i < n * unit; i += unit) follow_element(code, d + i, a + i, b + i);
      break;
    case MULBY:
      for (int i = 0; i < n * unit; i += unit) follow_element(code, d + i, a + i, b);
      break;
    case SQR:
    case MOV:
      for (int i = 0; i < n * unit; i += unit) follow_element(code, d + i, a + i, a + i);
      break;
    case FILL:
      for (int i = 0; i < n * unit; i += unit) follow_element(code, d + i, a + b * turns, a + b * turns);
      break;
    case SCAN:
      for (int i = 0; i < n * unit; i += unit) {
        word[a + i].weight = 1, word[a + i].carried = word[a + i].open = 0, word[a + i].secret = secrets;
        follow_element(code, d + i, a + i, a + i);
        word[d + i].carried = 1; /* as the table took it */
      }
      if (*pc >> 32 > 64 || (*pc >> 32) % (uint64_t)real->least) FAIL("SCAN does not take such a table");
      pc++;
      break;
    case REPEAT: loop = pc, turns = n - 1; break;
    case NEXT:
      if (pc - loop > 64 && !(c->method & 255 && program == c->store + c->start[ECDH])) FAIL("a loop is too long for fastp_emit");
      if (turns > 0) pc = loop, turns--;
      break;
    case TWICE:
      for (int i = 4; i < 8; i++)
        if (word[d + i * unit].weight > 1 || word[d + i * unit].secret) FAIL("TWICE takes public elements of weight 1");
      follow_rounds(d, 4, 4, 16, 0);
      break;
    case STEP:
      for (int i = -unit; i < n * unit; i += unit) follow_element(MOV, a + i, a + i, b + i + unit);
      carried(a - unit, n + 1);
      follow_rounds(d, 15, 5, 28, secrets);
      word[d + 17 * unit].carried = 0; /* X may be a sum of two products */
      break;
    case CHORD:
    case CHORDBY: {
      int n1 = *pc & 65535, x2 = *pc >> 16 & 65535, n2 = *pc >> 32 & 65535, C = *pc >> 48, step = code == CHORD;
      pc++;
      if (n % 4) FAIL("CHORD takes fours");
      carried(d, n), carried(x2, n), carried(a, n), carried(b, step ? n : 1), carried(C, step ? n : 1);
      for (int i = 0; i < n * unit; i += unit) {
        follow_element(ADD, x2 + i, d + i, x2 + i), follow_element(MUL, x2 + i, x2 + i, b + step * i);
        follow_element(ADD, n2 + i, n1 + i, n2 + i), follow_element(MUL, n2 + i, n2 + i, C + step * i);
        follow_element(MUL, d + i, a + i, x2 + i), follow_element(MUL, n1 + i, d + i, n2 + i);
      }
      break;
    }
    case BASE:
    case TIMES:
      for (int i = 0; i < 3; i++) {
        if (code == TIMES && word[a].secret && !word[b + SLOT * i].moved) FAIL("the point has no random scale");
        word[d + SLOT * i].secret = word[a].secret, word[d + SLOT * i].checked = 0, word[d + SLOT * i].loose = 1;
      }
      break;
    case ASK: break;
    case DIVIDE:
    case PAIR:
      if (word[a].loose || word[b].loose) FAIL("divisions take reduced numbers");
      for (int i = 0; i <= (code != DIVIDE); i++) word[d + SLOT * i].secret = secrets, word[d + SLOT * i].checked = 0;
      break;
    default: FAIL("follow does not know instruction %d", code);
    }
  }
}

static void followed_pick(uint64_t *w, vec x, vec n, const uint64_t *t, int size, int first) {
  for (int i = 0; i < x.n; i++) {
    word[at(x.at + i)].weight = word[at(n.at + i)].weight = 1;
    word[at(x.at + i)].carried = 1, word[at(n.at + i)].carried = 0;
    word[at(x.at + i)].open = word[at(n.at + i)].open = 0;
  }
  real->pick(w, x, n, t, size, first);
}

static void followed_table(uint64_t *w, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  carried(at(x.at), x.n);
  carried(at(n.at), n.n);
  real->table(w, x, n, t, first, size, secret);
}

/* CALL gives the status of a call. One on secrets has to end in a program that clears. */
static void begins(int secret) {
  memset(word, 0, sizeof word);
  secrets = secret, loads = 0;
}
static int ended(int status) {
  if (secrets) FAIL("a call does not clear");
  return status;
}
#define CALL(secret, call) (begins(secret), ended(call))

