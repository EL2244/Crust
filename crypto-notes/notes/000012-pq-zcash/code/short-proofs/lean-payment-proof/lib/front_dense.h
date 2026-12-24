// The dense stages: every call has weights of its own. A stage packs 128 bits to an element, descends, and runs a
// sumcheck.
#pragma once

namespace lp {
inline void FrontRun::run_dense(const vector<L> &tau) {
    int n = f.n;
    const L *alpha = tau.data(), *meets = alpha + c.equations, *per_call = meets + 26;
    L w_r = tau.back();
    add_term(f.witness + 3 * (LAYERS - 1) + 2, w_r);
    vector<L> d = output_weights(alpha), ta(64 * SLOT_LANES), tb(ta), bottom;
    Stage stage[LAYERS];
    static thread_local vector<CallWeights> w; // all calls for the prover, one for the verifier, and two to work in
    w.resize((array ? n : 1) + 2);
    vector<CallWeights *> now;
    for (auto &x : w) now.push_back(&x);
    CallWeights *&image = now[now.size() - 1], *&spare = now[now.size() - 2];
    auto lift = [&](CallWeights &u, int l) { terms.push_back({-1, -1, to_gate_outputs(u, l), stage[l].before}); };
    auto pull = [&](CallWeights *&u, int g, int l) {
        Stage &st = stage[l];
        int count = Front::lanes(l);
        for (int j = 0; j < SLOT_LANES; j++) {
            int at = g * count + j;
            scale(&ta[64 * j], F.power + 64 * (at & 1), j < count ? st.e1[at / 2] : L(), 64);
            scale(&tb[64 * j], F.dual + 64 * (at & 1), j < count ? st.e2[at / 2] : L(), 64);
        }
        for (int s = 0; s < SEGMENTS; s++)
            st.xi.apply(&u->seg[s][0][0], &image->seg[s][0][0], 320 * gate(kind_of(s, l)).nout);
        terms.push_back({-1, -1, pull_gates(*u, *image, l, st.rest, ta.data(), tb.data(), *spare), st.after});
        std::swap(u, spare);
    };
    auto bottom_out = [&](const CallWeights &u, int g) {
        bottom_weights(u, bottom);
        fixed_inputs(c.calls[g], bottom.data(), ONE);
        for (int j = 0; j < 36; j++)
            if (int e = j < 11 ? c.calls[g].in[j].word : c.calls[g].states + j - 11; e >= 0)
                add_to(weights_of(e), &bottom[128 * j], 128);
    };
    vector<Trace> trace;
    if (array)
        for (int g = 0; g < n; g++) {
            trace.push_back(c.trace(g));
            top_weights(*now[g], &d[g * Circuit::PARTS], meets, per_call[g]);
        }
    vector<L> glue_alpha, powers(F.power, F.power + 128);
    static thread_local vector<L> slots;
    for (int l = LAYERS - 1; l >= 0; l--) {
        Stage &st = stage[l];
        st.before = factors.size();
        if (!l) glue_alpha = scaled(alpha, st.before);
        int blocks = f.products(l), count = Front::lanes(l);
        vector<L> a, b, z(128);
        if (array) {
            slots.resize(128 * (blocks + 2));
            vector<u64> bits(2 * blocks + 4);
            for (int g = 0; g < n; g++) {
                lift(*now[g], l);
                split_claim(*now[g], trace[g].in[l], l, &slots[64 * count * g], &bits[count * g], false);
            }
            std::fill(slots.begin() + 64 * count * n, slots.end(), L());
            std::fill(bits.begin() + count * n, bits.end(), 0);
            for (int i = 0; i < f.glue(l); i++) {
                slots[64 * count * n + i] = slot_value(c.slots[i], glue_alpha);
                bits[count * n + i / 64] |= (u64)c.value(c.slots[i]) << i % 64;
            }
            for (auto &r : c.lookups) {
                if (l) break;
                L *s = &slots[64 * count * n + r.slot];
                for (int j = 0; j < c.side; j++)
                    for (int k = 0; k < c.width && c.bit(r.e2 + j); k++) {
                        vector<L> row = c.entries(j, k);
                        F.to_element.apply(row.data(), row.data(), c.side);
                        add_scaled(s, row.data(), glue_alpha[r.eq + k], c.side);
                    }
                for (int i = 0, odd = 0; i < 2 * c.side; i++) { // an entry times the sum of the earlier ones is zero
                    if (i == c.side) odd = 0;
                    if (odd) s[i] += glue_alpha[r.unit + i / 128] * F.dual[i % 128];
                    odd ^= c.bit(i < c.side ? r.e1 + i : r.e2 + i - c.side);
                }
            }
            b.resize(blocks);
            memcpy((void *)b.data(), bits.data(), 16 * blocks);
            F.to_element.apply(b.data(), b.data(), blocks);
            vector<Acc> acc(32);
            for (int k = 0; k < blocks; k++) {
                transpose(&slots[128 * k], &slots[128 * k]);
                V y = spread(b[k]);
                for (int i = 0; i < 32; i++) acc[i].add(load(&slots[128 * k + 4 * i]), y);
            }
            for (int i = 0; i < 32; i++) store(&z[4 * i], acc[i].lanes());
        }
        st.xi = descend(powers, z, false);
        if (array) {
            st.xi.apply(F.power, z.data(), 128);
            for (int k = 0; k < blocks; k++) a.push_back(dot(&slots[128 * k], z.data(), 128));
        }
        close_stage(l, a, b, w_r, st);
        if (array)
            for (int g = 0; g < n; g++) pull(now[g], g, l);
    }
    for (int g = 0; g < n; g++) {
        if (!array) {
            top_weights(*now[0], &d[g * Circuit::PARTS], meets, per_call[g]);
            for (int l = LAYERS - 1; l >= 0; l--) lift(*now[0], l), pull(now[0], g, l);
        }
        bottom_out(*now[array ? g : 0], g);
    }
    Stage &st = stage[0];
    vector<vector<L>> word_image(c.equations);
    for (int i = 0; i < f.glue(0); i++) {
        int at = 64 * Front::lanes(0) * n + i;
        L fa = st.e1[at / 128] * F.power[at % 128], fb = st.e2[at / 128] * F.dual[at % 128];
        for (int bit : c.slots[i].bits) add_bit(bit, fb);
        if (c.slots[i].one) T += fb;
        for (auto &x : c.slots[i].terms)
            if (x.type == Circuit::WORD) {
                auto &im = word_image[x.eq];
                if (im.empty()) {
                    im.resize(128);
                    scale(im.data(), F.dual, glue_alpha[x.eq], 128);
                    st.xi.apply(im.data(), im.data(), 128);
                }
                add_scaled(weights_of(x.index), im.data(), fa, 128);
            } else {
                L w1 = fa * st.xi(glue_alpha[x.eq] * x.value);
                if (x.type == Circuit::BIT)
                    add_bit(x.index, w1);
                else
                    T += w1;
            }
    }
    vector<L> y(c.lookups.size() * c.width * c.side), im(128);
    for (size_t u = 0; u < c.lookups.size(); u++) {
        auto &r = c.lookups[u];
        int block = (64 * Front::lanes(0) * n + r.slot) / 128;
        if ((64 * Front::lanes(0) * n + r.slot) % 128) abort();
        for (int k = 0; k < c.width; k++) {
            scale(im.data(), F.dual, glue_alpha[r.eq + k], 128);
            st.xi.apply(im.data(), im.data(), 128);
            for (int i = 0; i < c.side; i += 128)
                scale(&y[(u * c.width + k) * c.side + i], im.data(), st.e1[block + i / 128], 128);
        }
        L later;
        for (int i = 2 * c.side; i--;) {
            if (i % 128 == 127)
                scale(im.data(), F.dual, glue_alpha[r.unit + i / 128], 128), st.xi.apply(im.data(), im.data(), 128);
            if (i == c.side - 1) later = L();
            add_bit(i < c.side ? r.e1 + i : r.e2 + i - c.side, later);
            later += st.e1[block + i / 128] * F.power[i % 128] * im[i % 128];
        }
    }
    for (int j = 0; j < c.side; j++) // one pass over the table
        for (size_t u = 0; u < c.lookups.size(); u++)
            add_bit(c.lookups[u].e2 + j, dot(c.line(j, 0), &y[u * c.width * c.side], c.width * c.side));
    finish(alpha, {}, {});
}
} // namespace lp
