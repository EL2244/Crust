// The whole proof: positions, columns and paths, then the messages and nonces of the transcript.
#pragma once
#include "front.h"
#include "open.h"

namespace lp {
struct System {
    bool dense;
    Opening opening;
    Digest type; // names the circuit and all parameters
    System(const Circuit &c, bool d, Shape s, Digest t) : dense(d), opening(s, Front(c, d).entries), type(t) {}

    Transcript start(const Bytes &statement, const Digest &root) const {
        Transcript t{type};
        t.known(statement.data(), statement.size());
        t.draw(nullptr, 0);
        t.known(&root, 32);
        return t;
    }
    // One try. Empty if a nonce search runs out or a random product gets weight zero.
    Bytes try_once(const Circuit &c, const Bytes &statement, Tape tape) const {
        Front front(c, dense);
        L fold_sum;
        vector<L> array = front.make_array(tape, opening.capacity(), fold_sum);
        OpeningProver p(opening, array.data(), fold_sum, tape);
        Bytes body;
        Transcript t = start(statement, p.root());
        t.out = &body;
        p.pin(t);
        FrontRun run(front, opening.capacity());
        run.array = array.data();
        run.t = &t;
        run.run();
        Bytes proof = p.open(t, run.B.data());
        if (t.failed || run.masks_vanish) return {};
        proof.insert(proof.end(), body.begin(), body.end());
        return proof;
    }
    // 'key' is secret and fresh for each proof. The tape's key covers it, the type, the statement, the witness and the
    // count of tries.
    Bytes prove(const Circuit &c, const Bytes &statement, const Digest &key) const {
        Bytes all((u8 *)&type, (u8 *)(&type + 1));
        all.insert(all.end(), statement.begin(), statement.end());
        all.insert(all.end(), (u8 *)c.word.data(), (u8 *)(c.word.data() + c.word.size()));
        all.push_back(0);
        for (int tries = 0; tries < 4; tries++, all.back()++)
            if (Bytes proof = try_once(c, statement, {hash(key, all.data(), all.size())}); !proof.empty()) return proof;
        return {};
    }
    // 'statement' must hold every public value that the circuit reads, apart from a table, which 'type' covers.
    bool verify(const Front &front, const Bytes &statement, const Bytes &proof, bool rescan = false) const {
        OpeningVerifier o(opening);
        Transcript head{type, nullptr, proof.data(), proof.data() + proof.size()};
        Digest root;
        if (!o.read_columns(head, root)) return false;
        Transcript t = start(statement, root);
        t.in = head.in;
        t.end = head.end;
        t.rescan = rescan;
        o.pin(t);
        FrontRun run(front, opening.capacity());
        run.script = front.read(t);
        if (t.failed) return false;
        if (opening.s.hash_first) {
            o.read_fold(t, L());
            if (t.failed || !o.read_response(t, nullptr)) return false;
            run.run();
            return o.check(run.B.data(), run.T);
        }
        run.run();
        o.read_fold(t, run.T);
        return !t.failed && o.read_response(t, run.B.data());
    }
    bool verify(const Circuit &c, const Bytes &statement, const Bytes &proof, bool rescan = false) const {
        return verify(Front(c, dense), statement, proof, rescan);
    }
};
} // namespace lp
