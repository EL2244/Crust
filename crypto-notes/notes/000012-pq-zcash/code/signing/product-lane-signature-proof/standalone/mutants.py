# Plants one bug at a time and lists the tests that fail. Prover and verifier share the code, so honest proofs still verify.
# Each entry is a description and one or more edits (file, old text, new text). Arguments: an optional range of entries.
import pathlib, subprocess, sys
M = [
 ("no bug", "lib", "pub mod code;", "pub mod code;"),
 ("no test of check bits", "oracle", "&& self.key[3] & ((1 << grind) - 1) != 0 {", "&& false {"),
 ("long nonces accepted", "oracle", "if b == 0 && s > 0 {", "if false {"),
 ("trailing bytes accepted", "oracle", "if !p.is_empty() =>", "if false && !p.is_empty() =>"),
 ("messages not absorbed", "oracle", "self.absorb(&w); Ok(w)", "Ok(w)"),
 ("spare bits of a message in E accepted", "ring", " && pack(&e) == w", ""),
 ("statement not absorbed", "protocol", "z.ch.absorb(mu);", ""),
 ("no zero claims in step 2", "protocol", "z.zero.push(claim + (b12 + b3.clone()) * m_end);", "z.zero.push((claim + b12 + b3.clone()) * F::ZERO);"),
 ("no zero claims in step 5", "protocol", "z.zero.push(claim + lr);", "z.zero.push((claim + lr) * F::ZERO);"),
 ("no zero claim in step 6", "protocol", "z.zero.push(claim + upsilon(&s));", "z.zero.push((claim + upsilon(&s)) * F::ZERO);", "protocol", "omega_t[kappa - 1] != F::ZERO && ", ""),
 ("step 3 left out of step 6", "protocol", "if n == 16 { beta = c.f(); }", "if n == 16 { beta = c.f() * F::ZERO; }"),
 ("gamma' is zero", "protocol", "let gamma = z.ch.challenge(FIVE_EQUATIONS)?.f();", "let gamma = z.ch.challenge(FIVE_EQUATIONS)?.f() * F::ZERO;"),
 ("gamma is zero", "protocol", "let gamma = z.ch.challenge(DEGREE_2)?.f();", "let gamma = z.ch.challenge(DEGREE_2)?.f() * F::ZERO;"),
 ("s_E is zero", "protocol", "(c.e64(), c.e64())", "(c.e64(), E::ZERO)"),
 ("beta in E is zero", "protocol", "let beta = z.ch.challenge(0)?.e42();", "let beta = z.ch.challenge(0)?.e42().scale(0);"),
 ("no ring switch", "protocol", "(c.f(), c.fs(8))", "(c.f(), vec![F::ZERO; 8])"),
 ("no check of the inner product", "protocol", "if reading && dot(&f, &weight) != target", "if false"),
 ("no check of the pin", "protocol", "passes.and(Err(Reject::Pin))", "passes"),
 ("no check of the fold", "protocol", "passes.and(Err(Reject::Fold))", "passes"),
 ("no check of the root", "protocol", "if reading && chain_roots", "if false && chain_roots"),
 ("no definition of beta_1", "protocol", "(b1 + b2 * gamma", "(b1 * F::ZERO + b2 * gamma", "relation", "= e[64 * moved(i, 4) + z] +", "="),
 ("no definition of beta_2", "protocol", "b2 * gamma +", "b2 * F::ZERO +", "relation", "(g + g2) * e", "g2 * e"),
 ("no definition of beta_3", "protocol", "b3 * gamma.sq()", "b3 * F::ZERO", "relation", "(g.sq(), vec![F::ZERO; 1600]", "(F::ZERO, vec![F::ZERO; 1600]"),
 ("no definition of v_o", "protocol", "mu), v_out, a +", "mu), v_out * F::ZERO, a +", "relation", "times(output.0, g)", "times(output.0, F::ZERO)"),
 ("no definition of A", "protocol", "a + constant[0]", "a * F::ZERO", "relation", "times(&a.0, g2)", "times(&a.0, F::ZERO)"),
 ("no definition of B", "protocol", "b + constant[1]", "b * F::ZERO", "relation", "times(&b.0, g2 * g)", "times(&b.0, F::ZERO)"),
 ("no definition of c", "protocol", "(tau_plus + beta)", "tau_plus", "protocol", "+ beta * c_plus ", "", "relation", "p * beta)", "p * E::ZERO)"),
 ("no definition of tau", "protocol", "(c_plus + beta * beta)", "c_plus", "protocol", " + beta * beta * tau_plus", "", "relation", "beta * beta * si[i]", "E::ZERO"),
 ("one tree of two", "protocol", "let mut point = vec![z.ch.challenge(DEGREE_2)?.f()];", "let mut point = vec![z.ch.challenge(DEGREE_2)?.f() * F::ZERO + F::ONE];"),
 ("no masks", "prover", "p.b.extend(coins.words(128 * st.rows - rel.words));", "p.b.resize(128 * st.rows, 0);"),
 ("no pads in E", "prover", "let e = coins.e();", "let e = coins.e().scale(0);"),
 ("no pads in F", "prover", "let from = if r < st.rows { 128 } else { 0 };", "let from = if r < st.rows { width - 1 } else { 0 };"),
 ("hints not counted", "relation", "for p in &ring.count { q.add(", "for p in &ring.count[..0] { q.add("),
 ("O may have even weight", "instance", "&[Term::parity(o, 4, 0), Term::parity(z, 1, 1)], 3", "&[Term::parity(z, 1, 1)], 2"),
 ("Z may have even weight", "instance", "&[Term::parity(o, 4, 0), Term::parity(z, 1, 1)], 3", "&[Term::parity(o, 4, 0)], 1"),
 ("J not tied to the stream", "instance", "(&[bit(64 * z + u)], 0), (&[Term::packed(j, 8, 0)", "(none, 0), (&[Term::packed(j, 8, 0)"),
 ("context left out of the relation", "instance", "constant(&[&[0, 6], &ctx[..]].concat())", "constant(b\"\\0\\x06spend1\")"),
 ("relation left out of sid", "setup", ", &bytes(&rel.encode())]", "]"),
 ("tip left out of the prover's input", "wallet", "&bytes(witness), tip, fresh,", "&bytes(witness), fresh,"),
 ("build left out of the prover's input", "wallet", "&bytes(&st.sid), build,", "&bytes(&st.sid),"),
 ("place left out of the salt", "wallet", "tip, fresh, &[place]]", "tip, fresh]"),
 ("no check before release", "lib", "if checked { verify(st, mu, &ch.proof)?; }", ""),
 ("unreduced coordinates in E accepted", "ring", "e.iter().all(|x| x.0.iter().all(|&c| c < Q)) && ", ""),
 ("r is zero", "protocol", "(c.fs(8), eq_table(&c.fs(11)), c.fs(15))", "(vec![F::ZERO; 8], eq_table(&c.fs(11)), c.fs(15))"),
 ("m is one coordinate", "protocol", "(c.fs(8), eq_table(&c.fs(11)), c.fs(15))", "(c.fs(8), eq_table(&[F::ZERO; 11]), c.fs(15))"),
 ("one row of (rows)", "protocol", "(c.fs(8), eq_table(&c.fs(11)), c.fs(15))", "(c.fs(8), eq_table(&c.fs(11)), vec![F::ZERO; 15])"),
 ("r_E is zero", "protocol", "(c.e64(), c.e64())", "(E::ZERO, c.e64())"),
 ("alpha is one", "protocol", "(c.f(), c.fs(8))", "(F::ONE, c.fs(8))"),
 ("sampler constraint 1 dropped", "instance", "(&[bit(64 * o + x)], 0), (&[vec!", "(none, 0), (&[vec!"),
 ("sampler constraint 3 dropped", "instance", "r.row([(&factor.0, factor.1), (&[word(o + w)], 0), (&c, 0)]);", "r.row([(&factor.0, factor.1), (none, 0), (none, 0)]);"),
 ("sampler constraint 4 dropped", "instance", "r.row([(none, 0), (none, 0), (&c, (e == 0) as u64)]);", "r.row([(none, 0), (none, 0), (none, 0)]);"),
 ("Z not tied to P and the carry", "instance", "(&[bit(at.carry(e + u, 7))], 1), (&[bit(64 * z + u)], 0)", "(none, 0), (none, 0)"),
 ("sampler constraint 6 dropped", "instance", "(&[&a[..], &sum].concat(), 0), (&[&a[..], &[bit(at.carry(m, k))]].concat(), 0)", "(&sum[..0], 0), (none, 0)"),
]
here = pathlib.Path(__file__).parent
first, last = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (0, len(M))
for what, *edits in M[first:last]:
    files = {f: f.read_text() for f in (here / "src").glob("*.rs")}
    try:
        for name, old, new in zip(edits[::3], edits[1::3], edits[2::3]):
            f = here / "src" / (name + ".rs"); text = f.read_text(); assert text.count(old) == 1, (what, old)
            f.write_text(text.replace(old, new))
        out = subprocess.run(["cargo", "test", "--no-fail-fast"], cwd=here, capture_output=True, text=True)
    finally:
        for f, text in files.items():
            if f.read_text() != text: f.write_text(text)
    assert "test result" in out.stdout, out.stderr
    failed = sorted(l.split()[1] for l in out.stdout.splitlines() if l.startswith("test ") and l.endswith("... FAILED"))
    print(what + ":", ", ".join(failed) or "all tests pass", flush=True)
