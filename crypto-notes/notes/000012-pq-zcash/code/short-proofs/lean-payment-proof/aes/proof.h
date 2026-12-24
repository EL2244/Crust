// The non-interactive proof: rows, samples, the front with one sumcheck, and the opening.
#pragma once
#include "../lib/open.h"
#include "front.h"

namespace lp::aes {
struct System {
    Circuit c;
    Opening o;
    Digest start;                              // the label after round 0, which holds the parameters and the table
    bool (*in_range)(const Bytes &) = nullptr; // the validators' check of the statement
    System(const char *name, Circuit circuit, Shape s, int least_rows = 0)
        : c(std::move(circuit)), o(s, std::max(Layout(c).size, least_rows * s.k1 * s.k2 / 8)) {
        int p[] = {s.k1,           s.k2,         s.q,    s.samples, s.hash_first, s.grind_fold, s.grind_projection,
                   s.grind_points, s.lg_columns, o.rows, c.side,    c.width};
        start = hash(tag_key(name), p, sizeof p);
    }
    void set_table(const Table &f) { start = hash(start, f.words.data(), 16 * f.words.size()); }

    // The randomness comes from the prover's secret key, everything that the prover sees, and a fresh value.
    // 'message' is bound by the transcript only. An empty result means that the prover stopped.
    Bytes prove(const Table &f, const Bytes &statement, const Bytes &message, const Bytes &witness, const Bytes &values,
                const Digest &secret, u64 fresh) const {
        Bytes seen((u8 *)&start, (u8 *)&start + 32);
        u64 sizes[2] = {message.size(), fresh};
        seen.insert(seen.end(), (u8 *)sizes, (u8 *)(sizes + 2));
        for (const Bytes *b : {&message, &statement, &witness}) seen.insert(seen.end(), b->begin(), b->end());
        Tape tape{hash(secret, seen.data(), seen.size())};
        vector<L> array, B;
        L fold_sum = make_array(c, witness, tape, array);
        size_t used = array.size();
        array.resize(o.capacity());
        tape.fill(array.data() + used, 16 * (array.size() - used));
        OpeningProver p(o, array.data(), fold_sum, tape);
        Bytes messages;
        Transcript t{start, &messages};
        t.known(statement.data(), statement.size());
        t.known(message.data(), message.size());
        t.known(&p.root(), 32);
        p.pin(t);
        Secret s{witness, values, array};
        front(c, f, statement, t, &s, B);
        B.resize(o.capacity());
        Bytes proof = p.open(t, B.data());
        if (t.failed) return {};
        proof.insert(proof.end(), messages.begin(), messages.end());
        return proof;
    }
    bool verify(const Table &f, const Bytes &statement, const Bytes &message, const Bytes &proof,
                bool rescan = false) const {
        Transcript t{start, nullptr, proof.data(), proof.data() + proof.size()};
        t.rescan = rescan;
        OpeningVerifier v(o);
        Digest root;
        if ((int)statement.size() != c.publics || (in_range && !in_range(statement)) || !v.read_columns(t, root))
            return false;
        t.known(statement.data(), statement.size());
        t.known(message.data(), message.size());
        t.known(&root, 32);
        v.pin(t);
        if (t.failed) return false;
        vector<L> B;
        L value = front(c, f, statement, t, nullptr, B);
        B.resize(o.capacity());
        v.read_fold(t, value);
        return !t.failed && v.read_response(t, B.data());
    }
};
} // namespace lp::aes
