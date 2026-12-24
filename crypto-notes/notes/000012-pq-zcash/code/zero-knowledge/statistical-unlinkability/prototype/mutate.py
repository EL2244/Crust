# each mutation removes or weakens one constraint of the circuit (the honest prover's native flag is kept); some test in
# tests/reprove.rs must then fail
# works on a temporary copy of the crate beside this folder
import subprocess, os, re, shutil

H = os.path.dirname(os.path.abspath(__file__))
W = H + '-mutant'
shutil.copytree(H, W, dirs_exist_ok=True)
M = [
    ('verify.rs', 'c.gated(o, &d);', ''),
    ('circuit.rs', 'self.gate(Some(on), s.f());', ''),
    ('verify.rs', 'c.gate(on, &u);', ''),
    ('verify.rs', 'c.gated(&p, &iv[8..]);', ''),
    ('reprove.rs', 'c.enforce(on[1].f(), &n, &z);', ''),
    ('reprove.rs', 'c.gated(&sim, &d);', ''),
    ('reprove.rs', 'c.eq(&u, sim.f());', ''),
    ('reprove.rs', 'c.gated(&real, &d);', ''),
    ('recursion.rs', 'c.enforce(&s, &Fv::pack(&vw), &t);', ''),
    ('reprove.rs', 'tr.wired(c, &tk);', 'tr.wired(c, &tk[..12]);'),
    ('reprove.rs', 'cid.acc_bit(b, 1 << i);', ' '),
    ('reprove.rs', 'for i in 0..4 { c.eqk(&w[i], &key[i]); }', ''),
    ('reprove.rs', 'c.eq(&Fv::pack(&iv), &u); c.eq(iv[3].f(), &v);', ''),
]
for m in M:
    v = 'self' if m[0] == 'circuit.rs' else 'c'
    f = W + '/src/' + m[0]
    s = open(f).read()
    assert s.count(m[1]) == 1, m
    open(f, 'w').write(
        s.replace(
            m[1],
            m[2]
            or '{ let md = V.mode; V.mode = Mode::Native; '.replace('V', v) + m[1] + ' V.mode = md; }'.replace('V', v),
        )
    )
    e = dict(
        os.environ,
        RUSTFLAGS='-C target-cpu=native',
        CARGO_PROFILE_RELEASE_LTO='off',
        CARGO_PROFILE_RELEASE_CODEGEN_UNITS='16',
    )
    o = subprocess.run(
        'cargo test --release --test reprove 2>&1', shell=True, cwd=W, env=e, capture_output=True, text=True
    ).stdout
    open(f, 'w').write(s)
    print(
        m[1],
        '->',
        sorted(re.findall(r'test (\w+) \.\.\. FAILED', o)) or ('SURVIVED' if 'test result: ok' in o else o[-600:]),
        flush=True,
    )
shutil.rmtree(W)
