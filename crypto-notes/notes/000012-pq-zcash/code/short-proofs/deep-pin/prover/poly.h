// poly.h: Ligero with polynomial challenges, in the chained format of its Theorem 3. Every message enters the chain by
// its digest.
#pragma once
#include "reduce.h"
struct PolyTest {
    const Params &P;
    Relation R;
    Points pt;
    KeyFn key;
    explicit PolyTest(const Params &p)
        : P(p), R(p.nu, (size_t)p.r * p.k * p.L), pt(p.k), key([&p](int h) { return p.key(h ? "node" : "leaf", h); }) {}
    vec<u32> weights(const Claim &C, const vec<K> &u) const {
        vec<K> B = C.B;
        for (int i = 0; i < P.r; i++) {
            K x = C.gamma * u[i];
            for (int j = 0; j < pt.J; j++) B[i * pt.J + j] += x;
        }
        return coords_of(B);
    }
    vec<u8> prove(const Digest &st, Bits bits, Stats &s) const {
        double t0 = cpu();
        int r = P.r, k = P.k;
        Witness W(P, std::move(bits));
        Rows rows(r, k);
        rows_of(rows, pt, 1, W.sym);
        vec<u32> f = rows.syms(k);
        Encoder enc(rows, k, P.H, key);
        double t1 = cpu();
        Digest rt = enc.commit();
        s.tree = cpu() - t1;
        Transcript T(P, st, true);
        BitR c = T.round(rt, (size_t)P.eta * r * P.e * P.L, [](BitR &) { return true; });
        vec<Planes> fp;
        for (int i = 0; i < r; i++) fp.emplace_back(&f[(size_t)i * k], k);
        vec<vec<u32>> z;
        vec<Mat> m;
        BitW msg, mid;
        for (int l = 0; l < P.eta; l++) {
            Planes a(P.N);
            for (int i = 0; i < r; i++) {
                vec<u32> ci = c.syms(P.e);
                mats_of(m, ci.data(), P.e);
                convolve(a, m, fp[i]);
            }
            z.push_back(a.syms(P.N));
            msg.syms(z[l]);
        }
        BitR c2 = T.round(msg, (P.nu + r) * P.kap);
        vec<K> tau = c2.els(P.nu), u = c2.els(r);
        K yu;
        for (int i = 0; i < r; i++) {
            K a;
            for (int j = 0; j < pt.J; j++) a += W.arr[i * pt.J + j];
            yu += u[i] * a;
        }
        Claim C = reduce(P, R, st, T, tau, &W.w, &W.arr, &yu, &mid, nullptr);
        Rows pr(r, k);
        rows_of(pr, pt, 1, weights(C, u));
        vec<u32> ps = pr.syms(k);
        Planes a(2 * k - 1);
        for (int i = 0; i < r; i++) mats_of(m, &ps[(size_t)i * k], k), convolve(a, m, fp[i]);
        vec<u32> zp = a.syms(2 * k - 1);
        BitW lm;
        lm.syms(zp);
        BitR c3 = T.round(T.commit(lm), P.q * P.H, [&](BitR &x) { return distinct(positions(x, P)); });
        vec<u32> pos = positions(c3, P), Z = vanishing(pos);
        BitW o;
        o.dig(T.cv);
        T.write(o);
        write_columns(o, f, P, pos);
        s.sib = enc.open(pos, o);
        for (auto &x : z) o.syms(pdiv(x, Z));
        append(o, mid);
        for (int j = 1; j < pt.J; j++) o.el(fl->eval(zp.data(), zp.size(), pt.zeta[j]));
        o.syms(pdiv(pdiv(zp, pt.M), Z));
        s.total = cpu() - t0;
        s.last = T.last_time;
        s.tries = T.last_tries;
        s.bits = o.n;
        return T.ok ? o.b : vec<u8>{};
    }
    bool verify(const Digest &st, const vec<u8> &pf) const {
        int r = P.r, k = P.k, q = P.q;
        BitR in(pf);
        Digest end = in.dig();
        Transcript T(P, st, false);
        T.read(in);
        BitR pc(last_node(P.key("expand", 0), (const u8 *)end.data(), 32).xof(64));
        vec<u32> pos = positions(pc, P);
        if (!distinct(pos)) return false;
        vec<vec<u32>> col, pw(q);
        for (int a = 0; a < q; a++) col.push_back(in.syms(r));
        Digest rt = root_from(pos, col, P.H, key, in);
        vec<u32> Z = vanishing(pos);
        for (int a = 0; a < q; a++) {
            pw[a].assign(k, 1);
            for (int j = 1; j < k; j++) pw[a][j] = fl->mul(pw[a][j - 1], pos[a]);
        }
        BitR c = T.round(rt, (size_t)P.eta * r * P.e * P.L, [](BitR &) { return true; });
        BitW msg;
        for (int l = 0; l < P.eta; l++) {
            vec<u32> val(q, 0);
            for (int i = 0; i < r; i++) {
                vec<u32> ci = c.syms(P.e);
                for (int a = 0; a < q; a++) val[a] ^= fl->mul(dot(ci.data(), pw[a].data(), P.e), col[a][i]);
            }
            vec<u32> z = pmul(in.syms(P.N - q), Z);
            padd(z, interpolate(pos, val));
            msg.syms(z);
        }
        BitR c2 = T.round(msg, (P.nu + r) * P.kap);
        vec<K> tau = c2.els(P.nu), u = c2.els(r);
        K dummy;
        Claim C = reduce(P, R, st, T, tau, nullptr, nullptr, &dummy, nullptr, &in);
        vec<u32> ps = weights(C, u), val(q);
        vec<K> v(pt.J);
        v[0] = C.y + C.gamma * C.extra;
        for (int j = 1; j < pt.J; j++) v[j] = in.el(), v[0] += v[j];
        vec<u32> rem = pt.with_values(v);
        for (int a = 0; a < q; a++) {
            vec<u32> lg(k);
            for (int s = 0; s < k; s++) lg[s] = dot(&pt.lag[(size_t)s * k], pw[a].data(), k);
            u32 x = 0;
            for (int i = 0; i < r; i++) x ^= fl->mul(dot(&ps[(size_t)i * k], lg.data(), k), col[a][i]);
            val[a] = fl->mul(x ^ dot(rem.data(), pw[a].data(), k), fl->inv(fl->eval(pt.M.data(), k + 1, pos[a])));
        }
        vec<u32> zp = pmul(in.syms(k - 1 - q), Z);
        padd(zp, interpolate(pos, val));
        zp = pmul(zp, pt.M);
        padd(zp, rem);
        zp.resize(2 * k - 1);
        BitW lm;
        lm.syms(zp);
        T.round(lm, q * P.H);
        return in.done() && T.ok && T.cv == end;
    }
};
