// Brings a note up to date over a year of 103 epochs with residue evidence, in modes W and C,
// at once and epoch by epoch. Usage: sync_year VALUES_PER_BLOCK
// Epoch 0 has 32 filled blocks, for the test of a larger evidence file; the others have one.
#include "driver.h"
#include "whole_file.h"
#include <unistd.h>

const u64 YEAR = 103;
const int FIRST = 32;

static void check(const char* error) {
  if (error) throw Err{error};
}

// Sums the proving times and counts the steps between start() and stop().
struct Tally {
  double seconds = 0;
  int steps = 0, before = 0;
  void start() { TSUM = 0, before = NODES; }
  void stop() { seconds += TSUM, steps += NODES - before; }
  void report(const char* what) { printf("%-52s %4d steps %6.2f s\n", what, steps, seconds); }
};

const char *SMALL = "mode W: test of a one-chunk file", *LARGE = "mode W: test of the file of epoch 0";
static double median(const char* label) {
  auto v = TT[label].t;
  std::sort(v.begin(), v.end());
  return v[v.size() / 2];
}

static SPx borrowed(O* x) { return SPx(x, [](O*) {}); }

static VF nullifiers(const F& mk, u64 from, u64 to) {
  VF nf;
  for (u64 j = from; j < to; j++) nf.push_back(nfat(mk, j));
  return nf;
}

// NoteInit on a segment that starts at epoch 0, then Bind until the segment is bound.
static SPx start_note(const Led& ledger, const F& cm, const F& mk, SPx segment) {
  static F chunk[8192];
  size_t index = 0;
  const Tick* found = 0;
  for (auto& t : ledger.tk) {
    if (found || t.k || t.e) continue;
    if (std::count(t.tg.begin(), t.tg.end(), cm)) found = &t;
    else index++;
  }
  Sw p = ninit(cm, mk, ledger.nm.at(0), index, found->tg, ledger.sc[0], ledger.bk(0), chunk);
  SPx note = spv("NoteInit", p, segment, SPx());
  while (HD(*note)[NO_OK] != F1) {
    Sw q = bindw();
    note = spv("Bind, continuing", q, note, SPx());
  }
  return note;
}

static SPx bind(SPx note, SPx segment) {
  Sw q = bindw();
  return spv("Bind, new segment", q, note, segment);
}

// The service's segment in slim form: its steps, the release and the slim step.
static SPx serve(const Led& ledger, const F& mk, u64 from, u64 to, Tally& service) {
  service.start();
  SPx s = segment(ledger, nullifiers(mk, from, to), from, to);
  wire(*s);
  TSUM += tSL, NODES++;
  service.stop();
  return s;
}

static void expect_current(const SPx& note) {
  check(HD(*note)[NO_OK] == F1 && HD(*note)[NO_E] == fu(YEAR) ? 0 : "note not current");
}

int main(int argc, char** argv) {
  int fill = atoi(argv[1]);
  init();
  try {
    Led ledger;
    Acct owner = acct(1);
    F cm = minto(ledger, owner, 700).cm();
    for (u64 e = 0; e < YEAR; e++) {
      for (int b = 0; b < (e ? 1 : FIRST); b++) {
        ledger.filler(fill, FIRST * e + b);
        check(blk(ledger, {}));
      }
      ledger.to((e + 1) * EL);
    }

    // The builder's evidence, as files that a wallet in mode W tests whole.
    WFs files;
    Id point_key = b2("test key", &cm, 32);
    for (u64 e = 0; e < YEAR; e++) {
      files[e] = wfile(ledger, e);
      check(waccept(ledger, e, files[e], point_key));
    }
    // The cost of a further value is the slope between a small file and the large one.
    for (int r = 0; r < 11; r++)
      for (u64 e = 0; e < 2; e++) {
        double t = now();
        check(waccept(ledger, e, files[e], point_key));
        rec(e ? SMALL : LARGE, now() - t);
      }
    printf("file of epoch 0: %d values, %zu buckets, %zu B; test %.2f us a value, beyond %.1f ms "
           "for a file of one chunk\n", FIRST * fill + 1, files[0].q.size(), files[0].bytes(),
           (median(LARGE) - median(SMALL)) * 1e3 / ((FIRST - 1) * fill + 1), median(SMALL));

    // A wallet in mode W makes the Pair objects once, for all its notes.
    Tally w_pairs;
    w_pairs.start();
    for (u64 e = 0; e + 1 < YEAR; e += 2) {
      Sw p = bindw();
      p.id = S_PAIR;
      files[e + 1].pr = spv("W: Pair", p, files[e].top, files[e + 1].top);
    }
    w_pairs.stop();
    // A first note makes the service's Pair objects.
    segment(ledger, nullifiers(rnd(), 0, YEAR), 0, YEAR);
    {
      static F buckets[8192];
      for (u64 e = 0; e < YEAR; e++) {
        Sw p = bindw();
        double t = now();
        wrow(files[e], rnd(), p, 0, buckets);
        rec("mode W: witness of one read", now() - t);
      }
    }

    Tally w_once, w_each, c_wallet, c_service, c_wallet_each, c_service_each;
    F mk = rnd();
    w_once.start();
    expect_current(start_note(ledger, cm, mk, segW("W", mk, 0, YEAR, files)));
    w_once.stop();

    w_each.start();
    SPx note = start_note(ledger, cm, mk, segW("W", mk, 0, 1, files));
    for (u64 e = 1; e < YEAR; e++) note = bind(note, segW("W", mk, e, e + 1, files));
    w_each.stop();
    expect_current(note);

    {
      Fr frame;
      SPx s = serve(ledger, mk, 0, YEAR, c_service);
      c_wallet.start();
      note = start_note(ledger, cm, mk, borrowed(recv("wallet: receive segment", *s)));
      c_wallet.stop();
      expect_current(note);
    }
    for (u64 e = 0; e < YEAR; e++) {
      Fr frame;
      SPx s = serve(ledger, mk, e, e + 1, c_service_each);
      c_wallet_each.start();
      SPx got = borrowed(recv("wallet: receive segment", *s));
      note = e ? bind(note, got) : start_note(ledger, cm, mk, got);
      c_wallet_each.stop();
      SLW.clear();
    }
    expect_current(note);

    w_pairs.report("mode W, the Pair steps that all notes share");
    w_once.report("mode W, a year at once");
    w_each.report("mode W, epoch by epoch");
    c_wallet.report("mode C, a year at once: wallet, with its check");
    c_service.report("mode C, a year at once: service");
    c_wallet_each.report("mode C, epoch by epoch: wallet, with its checks");
    c_service_each.report("mode C, epoch by epoch: service");
  } catch (Err& e) {
    printf("FAILED: %s\n", e.e), fflush(0), _exit(1);
  }
  table();
  fflush(stdout);
  _exit(0);
}
