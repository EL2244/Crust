// Sizes and times on full batches of real payments, on one core. Usage: bench fts|stf|clue SLOTS [COLORS]
#include <chrono>
#include <cstdio>
#include "clue.h"

static Stream rng = Oracle(DOMAIN("bench")).stream();
template <class T> T draw() { T x; rng.read(&x, sizeof x); return x; }
static Seed seed() { Seed k = draw<Seed>(); for (u8 &x : k) x &= 127; return k; }
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
template <class F> double timed(F f) { double t = now(); f(); return now() - t; }
template <class F> double median(int runs, F f) { std::vector<double> t; for (int i = 0; i < runs; i++) t.push_back(timed(f)); std::sort(t.begin(), t.end()); return t[runs / 2]; }

int main(int argc, char **argv) {
    std::string flow = argv[1]; int n = atoi(argv[2]), m = argc > 3 ? atoi(argv[3]) : 1, found = 0, paid = 0;
    double ticket, prove, verify, host, scan; size_t argument;
    if (flow != "clue") {
        Wallet w(draw<Digest>()), other(draw<Digest>());     // half of the payments go to the reader
        if (flow == "fts") {
            std::vector<fts::Sender> s(n); std::vector<Ticket> t; std::vector<u32> bar; Batch b;
            for (int i = 0; i < n; i++) { s[i].ad = draw<Digest>(); s[i].a = (i & 1 ? other : w).address(draw<Half>()); s[i].k = seed(); s[i].value = i; }
            ticket = timed([&] { for (int i = 0; i < n; i++) s[i].start((i & 1 ? other : w).entry[s[i].a.dv[0] & 7]); }) / n;
            for (auto &x : s) t.push_back(x.x.T);
            prove = timed([&] { b = fts::aggregate(t, bar); });
            verify = median(9, [&] { verify_argument(Params(FINISH_SIGN, n), b); });
            std::vector<fts::Output> out(n);
            double record = median(9, [&] { fts::Record r(n, b); });
            fts::Record r(n, b);
            host = record + timed([&] { for (int i = 0; i < n; i++) { Words x; memcpy(x.data(), &bar[32 * i], 128); out[i] = *s[i].finish(r, x); } }) / n;
            scan = timed([&] {
                fts::Record c(n, b); Decoder d(w, *c.s);
                for (int k = 0; k < n; k += 64) { RecordView v = c.view(k); d.record(v); for (int i = k; i < k + 64; i++) found += fts::dec(d, c, v, out[i]) == s[i].k; }
            });
            argument = b.argument.size();
        } else {
            std::vector<std::unique_ptr<stf::Sender>> s(n); std::vector<Ticket> t; std::vector<Digest> keys;
            for (int i = 0; i < n; i++) { s[i] = std::make_unique<stf::Sender>(); s[i]->ad = draw<Digest>(); s[i]->a = (i & 1 ? other : w).address(draw<Half>()); s[i]->k = seed(); s[i]->value = i; }
            ticket = timed([&] { for (int i = 0; i < n; i++) s[i]->start((i & 1 ? other : w).entry[s[i]->a.dv[0] & 7], Digest{}); }) / n;
            std::vector<std::pair<Digest, int>> order;
            for (int i = 0; i < n; i++) order.push_back({s[i]->key(), i});
            std::sort(order.begin(), order.end());
            for (auto &o : order) { t.push_back(s[o.second]->x.T); keys.push_back(o.first); }
            std::unique_ptr<stf::Aggregator> g; std::vector<stf::Cell> cells(n); std::vector<stf::Finish> f(n);
            prove = timed([&] { g = std::make_unique<stf::Aggregator>(t, keys); });
            host = 0;
            for (int k = 0; k < n; k += 64) { stf::Reply r = g->reply(k / 64); host += timed([&] { for (int i = k; i < k + 64; i++) f[i] = *s[order[i].second]->finish(r); }) / n; }
            for (int i = 0; i < n; i++) cells[i] = s[order[i].second]->cell;
            prove += timed([&] { g->prove(cells, f); });
            verify = median(9, [&] { verify_argument(g->p, g->b, true); });
            scan = timed([&] {
                stf::Mined c(n, g->b, f, false); Decoder d(w, *c.s);
                for (int k = 0; k < n; k += 64) { RecordView v = c.view(k); d.record(v); for (int i = k; i < k + 64; i++) found += stf::dec(d, c, v, cells[i], f[i]) == s[order[i].second]->k; }
            });
            argument = g->b.argument.size() + 32;        // with the hash of the early values
        }
        paid = n / 2;
    } else {
        clue::Wallet w(draw<Digest>()); std::unique_ptr<clue::Opened> parts[4];
        for (int c = 0; c < 4; c++) parts[c] = w.open(c);
        std::vector<clue::Sender> s(n); std::vector<clue::Ticket> t; std::vector<Digest> h;
        for (int i = 0; i < n; i++) { s[i].ad = draw<Digest>(); s[i].k = draw<Digest>(); s[i].a = w.a; s[i].color = i / 1024 % m; s[i].m = m; }
        ticket = timed([&] { for (int i = 0; i < n; i++) if (i % 1024) s[i].start(*parts[s[i].color]); }) / n;
        for (int i = 0; i < n; i++) { if (i % 1024 == 0) s[i].start_filler(rng); t.push_back(s[i].x->T); h.push_back(t[i].h); }
        Digest context = draw<Digest>(), tags = draw<Digest>(); Batch b;
        prove = timed([&] { b = clue::aggregate(t, m, context); });
        verify = median(9, [&] { verify_argument(Params(CLUE, n, m), b); });
        clue::Record r(n, m, b, h, context, tags);
        std::vector<clue::Pair> y(n);
        host = median(9, [&] { Salted z(r.p, b.salt, false); });
        host += timed([&] { for (int i = 0; i < n; i++) if (i % 1024) y[i] = *s[i].finish(r.reply(i), *r.z, r.id, r.chi[i]); }) / n;
        scan = median(9, [&] {                               // from the salt, the elements U and the tags
            Salted z(r.p, b.salt, false); clue::Scanner c(w, z); found = 0;
            for (int k = 0; k < n; k += 1024) { c.record(r.element(k), k / 1024); for (int i = k + 1; i < k + 1024; i++) found += c.near(i, y[i]); }
        });
        paid = n - n / 1024;
        argument = b.argument.size() + (b.B0.size() * 31 - b.top.size() * 18) / 8;    // with the B_0, less the U
    }
    printf("%s, %d slots, colors %d: argument %zu bytes, %.1f per slot; the reader finds %d of its %d payments\n", flow.c_str(), n, m, argument, (double)argument / n, found, paid);
    printf("  proving %.2f ms per slot; verifying %.1f ms; ticket %.0f us; finish %.2f ms; reading %.2f us per cell\n",
           prove * 1e3 / n, verify * 1e3, ticket * 1e6, host * 1e3, scan * 1e6 / n);
}
