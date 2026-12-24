// The structured stages: all calls share one vector of weights, up to a factor for each call.
#pragma once

namespace lp {
inline void FrontRun::run_structured(const vector<L> &tau) {
    constexpr int P = Circuit::PARTS, S = 64 * SLOT_LANES;
    int n = f.n, v = f.v;
    const L *alpha = tau.data();
    vector<Trace> trace;
    vector<L> d = output_weights(alpha), out(d.size()), r(v), e(1 << v);
    if (array)
        for (int g = 0; g < n; g++) {
            trace.push_back(c.trace(g));
            for (int i = 0; i < P; i++) out[g * P + i] = element(Circuit::output_part(trace[g], i));
        }
    const L *ch = nullptr;
    for (int j = 0; j < v; j++) { // step 0: product rounds over the calls, lowest bit first
        int pairs = 1 << (v - 1 - j);
        L m0, m2;
        for (int i = 0; i < pairs; i++) {
            L *d0 = &d[2 * i * P], *o0 = &out[2 * i * P];
            add_to(d0 + P, d0, P);
            if (array) add_to(o0 + P, o0, P), m0 += dot(d0, o0, P), m2 += dot(d0 + P, o0 + P, P);
        }
        ch = product_round(m0, m2);
        r[j] = ch[0];
        for (auto *x : {&d, &out})
            for (int i = 0; i < pairs * P; i++) {
                L *s = &(*x)[i / P * 2 * P + i % P];
                (*x)[i] = s[0] + r[j] * s[P];
            }
    }
    auto w = std::make_unique<CallWeights>(), next = std::make_unique<CallWeights>();
    top_weights(*w, d.data(), ch + 1, ONE);
    L w_r = ch[27];
    add_term(f.witness + 3 * (LAYERS - 1) + 2, w_r);
    auto present = [&] {
        eq_table(r.data(), v, ONE, e.data());
        L s;
        for (int g = 0; g < n; g++) s += e[g];
        return s;
    };
    L sigma = present();
    static thread_local vector<L> a, b;
    vector<L> glue_alpha, ta(S), tb(S), lin(n + 1);
    vector<u64> bits((n + 1) * SLOT_LANES);
    Stage st;
    for (int l = LAYERS - 1; l >= 0; l--) {
        T += sigma * to_gate_outputs(*w, l);
        if (!l) glue_alpha = scaled(alpha, factors.size());
        int count = n, len = 64 * Front::lanes(l);
        if (array) {
            a.resize((n + 1) * S);
            b.resize((n / 2 + 2) * S);
            for (int g = 0; g < n; g++) lin[g] = split_claim(*w, trace[g].in[l], l, &a[g * S], &bits[g * SLOT_LANES]);
        }
        for (int j = 0; j < v; j++) { // rounds over calls
            int p = next_pad;
            next_pad += 2;
            L m[2];
            if (array) {
                if (count & 1) {
                    std::fill_n(&a[count * S], S, L());
                    lin[count] = L();
                    if (j)
                        std::fill_n(&b[count * S], S, L());
                    else
                        std::fill_n(&bits[count * SLOT_LANES], SLOT_LANES, 0);
                }
                count = (count + 1) / 2;
                eq_table(r.data() + j + 1, v - j - 1, ONE, e.data());
                for (int i = 0; i < count; i++) {
                    L *a0 = &a[2 * i * S], *a1 = a0 + S, *b0 = j ? &b[2 * i * S] : nullptr, *b1 = b0 + S;
                    u64 *c0 = &bits[2 * i * SLOT_LANES], *c1 = c0 + SLOT_LANES;
                    Acc s1, s2;
                    for (int k = 0; k < len; k += 4) {
                        V x0 = load(a0 + k), x1 = load(a1 + k), dx = vxor(x0, x1);
                        if (j) {
                            V y0 = load(b0 + k), y1 = load(b1 + k);
                            s1.add(x0, y1);
                            s1.add(x1, y0);
                            s2.add(dx, vxor(y0, y1));
                        } else {
                            unsigned y0 = c0[k / 64] >> k % 64 & 15, y1 = c1[k / 64] >> k % 64 & 15;
                            s1.lo = vxor(s1.lo, keep(y1, x0), keep(y0, x1));
                            s2.lo = vxor(s2.lo, keep(y0 ^ y1, dx));
                        }
                    }
                    m[0] += e[i] * (s1.sum() + lin[2 * i] + lin[2 * i + 1]);
                    m[1] += e[i] * s2.sum();
                }
                m[0] += array[p];
                m[1] += array[p + 1];
            }
            L x = *exchange(m), k1 = r[j] + x, k2 = r[j] + x * x;
            T += k1 * m[0] + k2 * m[1];
            add_term(p, k1);
            add_term(p + 1, k2);
            r[j] = x;
            if (!array) continue;
            V vx = spread(x), one = spread(ONE);
            for (int i = 0; i < count; i++) {
                L *a0 = &a[2 * i * S], *a1 = a0 + S, *b0 = j ? &b[2 * i * S] : nullptr, *b1 = b0 + S;
                u64 *c0 = &bits[2 * i * SLOT_LANES], *c1 = c0 + SLOT_LANES;
                lin[i] = lin[2 * i] + x * (lin[2 * i] + lin[2 * i + 1]);
                for (int k = 0; k < len; k += 4) {
                    V x0 = load(a0 + k);
                    store(&a[i * S + k], vxor(x0, vmul(vx, vxor(x0, load(a1 + k)))));
                    if (j) {
                        V y0 = load(b0 + k);
                        store(&b[i * S + k], vxor(y0, vmul(vx, vxor(y0, load(b1 + k)))));
                    } else {
                        unsigned y0 = c0[k / 64] >> k % 64 & 15, y1 = c1[k / 64] >> k % 64 & 15;
                        store(&b[i * S + k], vxor(keep(y0, one), keep(y0 ^ y1, vx)));
                    }
                }
            }
        }
        vector<L> sa, sb;
        if (array) {
            sa.assign(a.begin(), a.begin() + len);
            sb.assign(b.begin(), b.begin() + len);
            for (int i = 0; i < f.glue(l); i++)
                sa.push_back(slot_value(c.slots[i], glue_alpha)), sb.push_back(c.value(c.slots[i]) ? ONE : L());
        }
        close_stage(l, sa, sb, w_r, st);
        std::fill(ta.begin() + len, ta.end(), L());
        std::fill(tb.begin() + len, tb.end(), L());
        memcpy((void *)ta.data(), st.e1.data(), 16 * len);
        memcpy((void *)tb.data(), st.e2.data(), 16 * len);
        sigma = present();
        T += sigma * pull_gates(*w, *w, l, st.rest, ta.data(), tb.data(), *next);
        std::swap(w, next);
    }
    for (int i = 0; i < f.glue(0); i++) {
        L fa = st.e1[S + i], fb = st.e2[S + i];
        for (int bit : c.slots[i].bits) add_bit(bit, fb);
        if (c.slots[i].one) T += fb;
        for (auto &x : c.slots[i].terms) {
            L w1 = fa * glue_alpha[x.eq];
            if (x.type == Circuit::WORD)
                B[x.index] += w1;
            else if (x.type == Circuit::BIT)
                add_bit(x.index, w1 * x.value);
            else
                T += w1 * x.value;
        }
    }
    vector<L> bottom;
    bottom_weights(*w, bottom);
    e.resize(n);
    for (int g = 0; g < n; g++) fixed_inputs(c.calls[g], bottom.data(), e[g]);
    finish(alpha, e, bottom);
}
} // namespace lp
