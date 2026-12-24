// pin.h: the deep pin, in the format of its Theorem 3, with uniform phi, D' = D and t coprime to L.
#pragma once
#include "reduce.h"
struct DeepPin {
    const Params &P;
    Relation R;
    Points pt;
    BigField K0;
    KeyFn key;
    explicit DeepPin(const Params &p)
        : P(p), R(p.nu, (size_t)p.r * p.k * p.L), pt(p.k1), K0(p.t), key([&p](int) { return p.key("G", 1); }) {
        assert(Encoder::leaf_bytes(p.r) != 64);
    } // leaves and nodes share a key, and differ in length
    struct Pin {
        vec<u32> xi;
        Table phi;
    };
    Pin pin(BitR &c) const {
        Pin o{c.syms(P.t), Table(P.r, P.t)};
        for (int i = 0; i < P.r; i++)
            for (int j = 0; j < P.t; j++) o.phi.set(i, j, c.sym());
        return o;
    }
    size_t pin_bits() const { return (size_t)(P.r + 1) * P.t * P.L; }
    // psi_i = sum_c B_ic(zeta) theta^(k2-1-c), as D k2 coordinates for each row
    Table psi(const vec<u32> &B, K zeta) const {
        int k1 = P.k1, D = P.D;
        vec<u32> lg((size_t)D * k1);
        u32 s[8];
        Table o(P.r, D * P.k2);
        for (int j = 0; j < k1; j++) {
            fl->coords(fl->eval(&pt.lag[(size_t)j * k1], k1, zeta), s);
            for (int a = 0; a < D; a++) lg[a * k1 + j] = s[a];
        }
        for (int i = 0; i < P.r; i++)
            for (int c = 0; c < P.k2; c++)
                for (int a = 0; a < D; a++)
                    o.set(i, (P.k2 - 1 - c) * D + a, dot(&B[(size_t)i * P.k + c * k1], &lg[a * k1], k1));
        return o;
    }
    vec<K> ring(const Planes &x) const {
        vec<u32> s = x.syms(P.D * P.k2);
        vec<K> o(P.k2);
        for (int c = 0; c < P.k2; c++) o[c] = fl->from_coords(&s[c * P.D]);
        return o;
    }
    vec<u8> prove(const Digest &st, Bits bits, Stats &s) const {
        double t0 = cpu();
        int r = P.r, k = P.k, t = P.t, k1 = P.k1, k2 = P.k2, n1 = P.D * k2;
        Witness W(P, std::move(bits));
        Rows rows(r, k);
        rows_of(rows, pt, k2, W.sym);
        vec<u32> f = rows.syms(k);
        Encoder enc(rows, k, P.H, key);
        double t1 = cpu();
        Digest rt = enc.commit();
        s.tree = cpu() - t1;
        Transcript T(P, st, true);
        BitR c = T.round(rt, pin_bits(), [](BitR &) { return true; });
        Pin pn = pin(c);
        vec<Mat> m, xm;
        mats_of(xm, pn.xi.data(), t);
        vec<vec<u32>> q0(k - 1), q1(k - 1);
        Planes a(t);
        for (int j = k - 1; j >= 0; j--) {
            if (j < k - 1) a = K0.mul(xm, a);
            mats_of(m, &f[j], r, k);
            a.add(pn.phi.mix(m), 0, 0, t);
            if (j) q0[j - 1] = a.syms(t);
        }
        vec<u32> y0 = a.syms(t);
        BitW m2, mid;
        m2.syms(y0);
        vec<K> tau = T.round(m2, P.nu * P.kap).els(P.nu);
        Claim C = reduce(P, R, st, T, tau, &W.w, &W.arr, nullptr, &mid, nullptr);
        vec<u32> B = coords_of(C.B);
        Rows br(r, k);
        rows_of(br, pt, k2, B);
        vec<u32> bt = br.syms(k);
        Planes hp(2 * k1 - 1);
        for (int i = 0; i < r; i++)
            for (int cc = 0; cc < k2; cc++)
                mats_of(m, &bt[(size_t)i * k + cc], k1, k2), convolve(hp, m, Planes(&f[(size_t)i * k + cc], k1, k2));
        vec<u32> h = hp.syms(2 * k1 - 1);
        BitW m6;
        m6.syms(h);
        K zeta = T.round(T.commit(m6), P.kap, [](BitR &x) { return fl->full_degree(x.el()); }).el();
        Table ps = psi(B, zeta);
        vec<K> y(k2);
        for (int j = k - 1; j >= 0; j--) {
            K top = y[k2 - 1] * zeta;
            for (int e = k2 - 1; e; e--) y[e] = y[e - 1];
            y[0] = top;
            mats_of(m, &f[j], r, k);
            vec<K> x = ring(ps.mix(m));
            for (int e = 0; e < k2; e++) y[e] += x[e];
            if (j) q1[j - 1] = coords_of(y);
        }
        BitW m7, m8;
        for (K x : y) m7.el(x);
        BitR g = T.round(m7, (size_t)P.eta * (t + n1) * P.L);
        vec<vec<u32>> z(P.eta);
        for (auto &zl : z) {
            vec<u32> g0 = g.syms(t), g1 = g.syms(n1);
            for (int j = 0; j < k - 1; j++)
                zl.push_back(dot(g0.data(), q0[j].data(), t) ^ dot(g1.data(), q1[j].data(), n1));
            m8.syms(zl);
        }
        BitR c8 = T.round(T.commit(m8), P.q * P.H, [&](BitR &x) { return distinct(positions(x, P)); });
        vec<u32> pos = positions(c8, P), Z = vanishing(pos);
        BitW o;
        for (u32 x : pos) o.put(x, P.H);
        T.write(o);
        write_columns(o, f, P, pos);
        s.sib = enc.open(pos, o);
        o.syms(y0);
        append(o, mid);
        for (int j = 1; j < pt.J; j++) o.el(fl->eval(h.data(), h.size(), pt.zeta[j]));
        o.syms(pdiv(h, pt.M));
        for (int e = 0; e < k2 - 1; e++) o.el(y[e]);
        for (auto &zl : z) o.syms(pdiv(zl, Z));
        s.total = cpu() - t0;
        s.last = T.last_time;
        s.tries = T.last_tries;
        s.bits = o.n;
        return T.ok ? o.b : vec<u8>{};
    }
    bool verify(const Digest &st, const vec<u8> &pf) const {
        int r = P.r, k = P.k, t = P.t, k1 = P.k1, k2 = P.k2, q = P.q, n1 = P.D * k2;
        BitR in(pf);
        vec<u32> pos = positions(in, P);
        if (!distinct(pos)) return false;
        Transcript T(P, st, false);
        T.read(in);
        vec<vec<u32>> col;
        for (int a = 0; a < q; a++) col.push_back(in.syms(r));
        Digest rt = root_from(pos, col, P.H, key, in);
        BitR c = T.round(rt, pin_bits(), [](BitR &) { return true; });
        Pin pn = pin(c);
        if (std::all_of(pn.xi.begin() + 1, pn.xi.end(), [](u32 x) { return !x; })) return false;
        vec<u32> y0 = in.syms(t);
        BitW m2;
        m2.syms(y0);
        vec<K> tau = T.round(m2, P.nu * P.kap).els(P.nu);
        Claim C = reduce(P, R, st, T, tau, nullptr, nullptr, nullptr, nullptr, &in);
        vec<K> v(pt.J);
        v[0] = C.y;
        for (int j = 1; j < pt.J; j++) v[j] = in.el(), v[0] += v[j];
        vec<u32> h = pmul(in.syms(k1 - 1), pt.M);
        padd(h, pt.with_values(v));
        h.resize(2 * k1 - 1);
        BitW m6;
        m6.syms(h);
        K zeta = T.round(m6, P.kap).el();
        if (!fl->full_degree(zeta)) return false;
        Table ps = psi(coords_of(C.B), zeta);
        vec<K> y = in.els(k2 - 1);
        y.push_back(fl->eval(h.data(), h.size(), zeta));
        BitW m7, m8;
        for (K x : y) m7.el(x);
        BitR g = T.round(m7, (size_t)P.eta * (t + n1) * P.L);
        vec<vec<u32>> q0, q1;
        vec<Mat> m;
        for (int a = 0; a < q; a++) {
            mats_of(m, col[a].data(), r);
            Planes n = pn.phi.mix(m), d(pn.xi.data(), t);
            n.add(Planes(y0.data(), t), 0, 0, t);
            d.set(0, pn.xi[0] ^ pos[a]);
            q0.push_back(K0.mul(n, K0.inv(d)).syms(t));
            vec<K> w = ring(ps.mix(m)), o(k2);
            K x = fl->emb(pos[a]), s, xp = fl->one; // solve (x + theta) o = w
            for (int e = 0; e < k2; e++) w[e] += y[e];
            for (int e = 0; e < k2; e++) s += w[e] * xp, xp = xp * x;
            o[k2 - 1] = s * fl->kinv(xp + zeta);
            for (int e = k2 - 1; e; e--) o[e - 1] = w[e] + x * o[e];
            q1.push_back(coords_of(o));
        }
        vec<u32> Z = vanishing(pos);
        for (int l = 0; l < P.eta; l++) {
            vec<u32> g0 = g.syms(t), g1 = g.syms(n1), val(q);
            for (int a = 0; a < q; a++) val[a] = dot(g0.data(), q0[a].data(), t) ^ dot(g1.data(), q1[a].data(), n1);
            vec<u32> z = pmul(in.syms(k - 1 - q), Z);
            padd(z, interpolate(pos, val));
            z.resize(k - 1);
            m8.syms(z);
        }
        BitR c8 = T.round(m8, q * P.H);
        return in.done() && T.ok && positions(c8, P) == pos;
    }
};
