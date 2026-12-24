// Tests of the checks that the opening makes on nonces and challenges, with a true witness.
#pragma once
#include <cstdio>
#include "open.h"

namespace lp {
// prove(shape, fresh) runs a prover with another shape under the same label. 'known' counts the statement and the
// front.
template <class Prove, class Verify> void opening_tests(const Opening &o, size_t known, Prove prove, Verify verify) {
    const Fields &f = fields();
    Bytes proof = prove(o.s, 0);
    Transcript::bound = 0;
    int ok = verify(proof), l = o.s.samples;
    printf("  accepted %d, with %zu bytes in the chain, of %zu that the format lists; the proof's digest begins %08x\n",
           ok, (size_t)Transcript::bound, known + 32 + 16 * l + 2 * o.hlen + 16 * (o.s.k2 - 1) + 4 * o.d,
           hash(tag_key("test digest"), proof.data(), proof.size()).w[0]);
    printf("  accepted without grinding:");
    for (int Shape::*g : {&Shape::grind_fold, &Shape::grind_projection, &Shape::grind_points}) {
        Shape s = o.s;
        s.*g = 0;
        printf(" %d", verify(prove(s, 1)));
    }
    auto with = [&](const char *name, int search, std::function<void(void *)> change, int fresh = 0) {
        Transcript::answer = [&](int at, void *c) {
            if (at == search) change(c);
        };
        Bytes p = prove(o.s, fresh);
        printf("%s %d", name, !p.empty() && verify(p));
        Transcript::answer = nullptr;
    };
    auto subfield = [&](void *c) {
        L *a = (L *)c;
        *a += f.up[6](*a);
    }; // the trace to GF(2^64)
    with("\n  accepted when the oracle's answer is rewritten: another sample", 0, [&](void *c) { *(L *)c += ONE; });
    with(", a sample in a subfield", 0, subfield);
    with(", zeta in a subfield", 1, subfield);
    with(", C singular", 2, [&](void *c) {
        u16 *C = (u16 *)((L *)c + 2 * o.width);
        C[2] = C[0];
        C[3] = C[1];
    });
    with(", the point 0", 3, [&](void *c) { *(u16 *)c = 0; });
    with(", a repeated point", 3, [&](void *c) { ((u16 *)c)[0] = ((u16 *)c)[1]; });
    int singular = 0, accepted = -1;
    for (int fresh = 0; accepted < 0;
         fresh++) { // the first point is moved to one where T(x) is singular, if there is one
        Opening::Challenges c;
        Opening one = o;
        one.s.q = 1;
        Transcript::answer = [&](int at, void *a) {
            if (at == 0) {
                c.xi.assign((L *)a, (L *)a + l);
                c.phi.assign(o.groups * l, ONE);
                for (int i = l; i < o.groups * l; i++) c.phi[i] = c.phi[i - l] * ((L *)a)[l + i % l];
            }
            if (at == 1) c.zeta = *(L *)a;
            if (at == 2) c.gamma.assign((L *)a, (L *)a + 2 * o.width), memcpy(c.C, (L *)a + 2 * o.width, 8);
            if (at != 3) return;
            for (int p = 1; p >> o.s.lg_columns == 0 && !singular; p++)
                if (!one.masks_solvable(c, one.pole_inverses(c, {(u16)p}))) singular = p;
            if (singular) *(u16 *)a = singular;
        };
        Bytes p = prove(o.s, fresh);
        if (singular) accepted = !p.empty() && verify(p);
        Transcript::answer = nullptr;
    }
    Transcript::answer = [&](int at, void *a) {
        if (at == 3)
            for (int i = 0; i < o.s.q; i++) ((u16 *)a)[i] = 2 * i + 1;
    };
    proof = prove(o.s, 0);
    Transcript::answer = nullptr;
    vector<u16> column(o.rows, 1);
    printf(
        ", T(x) singular %d\n  accepted with columns at points of the prover's choice: %d\n  one column at two points has one leaf: %d; an empty proof is accepted: %d\n",
        accepted, verify(proof), o.leaf(column.data(), 1) == o.leaf(column.data(), 2), verify({}));
}
} // namespace lp
