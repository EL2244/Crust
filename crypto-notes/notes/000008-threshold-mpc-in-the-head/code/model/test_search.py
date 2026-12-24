"""Tests of the parts of the search and of the monitors on which no line of model.out depends.

    python3 test_search.py
"""
from model import PREPROCESSING_SIZES, PROTOCOL_SIZES
from preprocessing import Preprocessing
from protocol import MESSAGES, Protocol
from search import Bad, Model, Refuse, World, const, explore, oracle, replay, step, sym


def raises(error, function, *args):
    try:
        function(*args)
    except error:
        return True
    return False


def test_a_passed_test_shows_the_relation():
    x, w = sym("x"), World()
    assert not w.can(x) and w.test(x, const(x.v)) and w.can(x)


def test_a_refused_move_keeps_what_its_tests_showed():
    y = sym("y")

    def move(w):
        w.test(y, const(y.v))
        raise Refuse

    assert step(Model(), World(), (0, "move", move)).can(y)


def test_an_oracle_is_known_through_any_form_of_its_input():
    z, w = sym("z"), World()
    w.learn(oracle("h", z) + sym("k"))
    assert not w.can(sym("k"))
    oracle("h", const(z.v))
    assert w.can(sym("k"))


def test_the_functionality_needs_known_inputs():
    assert raises(Refuse, World().allow, sym("u") + sym("p", True))


def test_leaks_need_legal_calls():
    p, q = sym("p", True), sym("q", True)

    def calls(w):    # the call that gives p is legal only after the call that gives q
        yield ("p", [p], lambda w2: None) if w.marks("q") else ("q", [q], lambda w2: w2.mark("q"))

    w = World()
    w.learn(p)
    assert raises(Bad, w.copy().explain, lambda w2: ())
    w.explain(calls)
    assert w.marks("q")


def test_free_moves_must_come_to_rest():
    class Loop(Model):
        def start(self):
            w = World()
            w.env["bit"] = 0
            return w

        def moves(self, w, budget, rng):
            yield 0, ("flip",), lambda w2: w2.env.update(bit=1 - w2.env["bit"])

        def done(self, w):
            return False

    assert explore(Loop(), 0, 100).bad == "free moves never come to rest"


def test_an_honest_run_must_not_stop():
    class Stopping(Preprocessing):
        def check_key(self, w, j):
            w.env["runs"][j]["phase"] = "stopped"

    assert explore(Stopping(**PREPROCESSING_SIZES["one run 2/3"][0]), 0, 100).bad == "a run without deviation stops"


def test_the_tag_is_that_of_the_key_check():
    xi, w1, w2 = 3, 5, 7
    assert Preprocessing().tag(const(xi), (const(w1), const(w2))) == xi ** 5 + w2 * xi ** 2 + w1 * xi


def test_no_model_starts_at_its_end():
    for cls, sizes in ((Protocol, PROTOCOL_SIZES), (Preprocessing, PREPROCESSING_SIZES)):
        for parameters, *_ in sizes.values():
            model = cls(**parameters)
            assert not model.done(model.start())


def test_values_divide_and_compare():
    x = sym("x")
    assert x * x.inverse() == 1 and raises(Refuse, const(0).inverse)
    assert x != x + 1 and not x != x


def test_a_path_at_the_depth_limit_is_not_complete():
    class Chain(Model):
        def start(self):
            w = World()
            w.env["at"] = 0
            return w

        def moves(self, w, budget, rng):
            if w.env["at"] < self.depth - self.spare:
                yield 0, ("next",), lambda w2: w2.env.update(at=w2.env["at"] + 1)

        def done(self, w):
            return False

    for Chain.spare, complete in ((1, 0), (0, -1)):
        assert explore(Chain(), 0, 1000).complete == complete


def test_a_trace_is_replayed():
    model = Protocol(("no-masks",), **PROTOCOL_SIZES["game 2/3"][0])
    result = explore(model, 4, 1000)
    lines = replay(model, result.trace).split("\n")
    assert lines[0] == "  %d %s" % result.trace[0][:2] and lines[-1] == "  violation: " + result.bad


def test_each_element_of_the_key_is_secret():
    model = Preprocessing(**PREPROCESSING_SIZES["one run 2/3"][0])
    w = model.start()
    assert w.secrets == (("the key", model.key),)
    w = World()
    w.secret("a pair", sym("first"), sym("second"))
    Model().check(w)
    w.learn(sym("second"))
    assert raises(Bad, Model().check, w)


def test_an_output_is_delivered_once_and_as_named():
    for instead, kept in (("seed only", None), ("another pub", "another pub")):
        model = Protocol(**PROTOCOL_SIZES["steps"][0])
        w = model.start()
        s, i = model.sessions[0], model.honest[0]
        model.join_and_run(w, s)
        model.deliver(w, i, 0, instead)
        assert w.processes[i].disk["stored"][s.sid][2] == kept and raises(Refuse, model.deliver, w, i, 0)


def test_masks_read_both_parts_of_the_digest():
    model = Protocol(**PROTOCOL_SIZES["game 2/3"][0])
    model.start()
    masks = {model.masked([const(0)], 2, model.sessions[0], (2, 3), (const(y1), const(y2)))[0]
             for y1, y2 in ((1, 2), (1, 3), (4, 2))}
    assert len(masks) == 3


def test_the_adversary_solves_for_a():
    model = Protocol(**PROTOCOL_SIZES["game 2/3"][0])
    w = model.start()
    s, i = model.sessions[0], model.honest[0]
    w.learn(model.expected_mac(w, i, s.sid, MESSAGES[0], (const(5),), {}))
    seed = w.processes[i].disk["stored"][s.sid][0]
    assert (const(5),) in [move[1][4] for move in model.round2_moves(w, i, s.sid, seed, s, [], 1)]


if __name__ == "__main__":
    for name, test in list(globals().items()):
        if name.startswith("test_"):
            test()
            print("ok", name)
