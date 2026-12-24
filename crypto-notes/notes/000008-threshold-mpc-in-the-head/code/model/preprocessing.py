"""A symbolic model of the preprocessing for MQOM on an ideal MPC: the stored key with its tag,
the key check and the order of openings.

The key is w = (w1, w2), with pk = F(w) for a quadratic form F and the tag
theta = xi^5 + w2 xi^2 + w1 xi. A run has two trees of two leaves each, whose leaves add up to
the first element of the key. A signature made with the key k shows F(k) and one leaf of each tree.

A run passes through the phases new, opened (salt, commitments and masked key are open),
stored (the answers but for a are open and the outputs are formed) and signed, or it stops.
"""
import itertools

from search import Model, Refuse, World, const, lagrange, oracle, pick, share, subsets, sym

NEXT_PHASE = {"new": "opened", "opened": "stored", "stored": "signed"}
NO_SHIFT = (0, 0, 0, 0)


def public_key(key):
    return key[0] * key[0] + key[1] * key[1] * 3


class Preprocessing(Model):
    """Sizes: n, t, corrupt (holders), runs (at most), parallel (earlier runs that may still be open
    when one begins), recheck (the key check may be repeated), end (the phase that done looks for)."""
    depth = 30

    SWITCHES = {
        "committee-size-untested": "no test that there are 2t - 1 parties",
        "committee-untested": "no test that the parties are those fixed with the key",
        "holder-outside-committee": "a holder inputs to a run of which it is no party",
        "inputs-uncounted": "fewer than t holders may input shares",
        "weights-by-position": "Lagrange weights go by position, not by point",
        "key-degree-low": "the key is shared with degree t - 2",
        "run-degree-low": "values inside a run are shared with degree t - 2",
        "key-input-twice": "the key is input again after the check",
        "tag-unverified": "key generation accepts a wrong tag",
        "tag-first-element": "the tag covers w1 only",
        "no-fifth-power": "the tag lacks xi^5",
        "xi-public": "xi is public",
        "no-key-check": "no key check",
        "check-before-outputs": "the check comes after commitments and masked key are open",
        "check-after-outputs": "the check comes after the outputs",
        "no-stop": "a failed check does not stop the run",
        "no-multiplier": "the difference is opened as it is",
        "multiplier-kept": "all checks use one multiplier",
        "multiplier-public": "the multiplier is public",
        "root-not-uniform": "node 2 of a tree is a constant",
        "roots-equal": "both trees have the same node 2",
        "salt-from-root": "the salt equals node 2 of a tree",
        "tweak-reported": "the keys for commitments are those for streams",
        "challenge-reported": "each party takes the first challenge from the adversary",
        "public-values-differ": "two groups of parties use different public values",
        "hidden-value-open": "one honest party sends its share of a",
    }

    def start(self):
        self.points = tuple(range(1, self.n + 1))
        self.key, self.xi = (sym("w1", True), sym("w2", True)), sym("xi")
        self.theta = self.tag(self.xi, self.key) + (self.xi if self.on("tag-unverified") else 0)
        degree = self.t - 1 - self.on("key-degree-low")
        self.shares = [share(("key", c), value, degree, self.points)
                       for c, value in enumerate(self.key + (self.xi, self.theta))]
        w = World()
        for c in self.corrupt:
            w.learn([sharing[c] for sharing in self.shares])
        if self.on("xi-public"):
            w.learn(self.xi)
        w.learn(public_key(self.key))
        w.allow(public_key(self.key))
        w.env.update(runs=())
        w.secret("the key", *self.key)
        return w

    def tag(self, xi, key):
        result = key[0] * xi
        if not self.on("tag-first-element"):
            result += key[1] * xi ** 2
        if not self.on("no-fifth-power"):
            result += xi ** 5
        return result

    def begin(self, w, inputting, committee, shift):
        """The holders in inputting give their shares to the MPC of the committee. Corrupt shares add
        shift to (w1, w2, xi, theta); the last entry may be "fit", the value that passes the check."""
        if not set(inputting) <= set(committee) and not self.on("holder-outside-committee"):
            raise Refuse
        members = set(committee)
        controlled = [j for j in members if j in self.corrupt or j not in self.points]
        if len(controlled) < len(members):    # some honest party tests the committee
            if len(members) < 2 * self.t - 1 and not self.on("committee-size-untested"):
                raise Refuse
            if not members <= set(self.points) and not self.on("committee-untested"):
                raise Refuse
        if len(inputting) < self.t and not self.on("inputs-uncounted"):
            raise Refuse
        points = range(1, len(inputting) + 1) if self.on("weights-by-position") else inputting
        weights = lagrange(points).values()
        w1, w2, xi, theta = (sum((sharing[i] * weight for i, weight in zip(inputting, weights)), const(0))
                             for sharing in self.shares)
        key, xi = (w1 + shift[0], w2 + shift[1]), xi + shift[2]
        if shift[3] == "fit":
            if not w.can(self.tag(xi, key) - theta):
                raise Refuse
            theta = self.tag(xi, key)
        else:
            theta += shift[3]
        if 2 * len(controlled) >= len(members):    # no honest majority: the MPC hides nothing
            w.learn([sharing[i] for sharing in self.shares for i in inputting])
        w.env["runs"] += ({"key": key, "xi": xi, "theta": theta, "phase": "new", "passed": False},)

    def check_key(self, w, j):
        run = w.env["runs"][j]
        difference = run["theta"] - self.tag(run["xi"], run["key"])
        if self.on("no-multiplier"):
            multiplier = const(1)
        else:
            multiplier = sym("omega") if self.on("multiplier-kept") else w.draw("omega")
        if self.on("multiplier-public"):
            w.learn(multiplier)
        w.learn(difference * multiplier)
        w.never(difference == 0 and run["key"] != self.key, "the check passes on another key")
        run["passed"] = difference == 0 or self.on("no-stop")
        if not run["passed"]:
            run["phase"] = "stopped"
        w.mark("checked", j)

    def input_again(self, w, j):
        run = w.env["runs"][j]
        run["key"] = (run["key"][0] + 1, run["key"][1])
        w.mark("input again", j)

    def advance(self, w, j, deviation=None):
        """Run j goes on to its next phase; deviation is the name of a switch."""
        run = w.env["runs"][j]
        if self.on("no-key-check") or self.on("check-after-outputs"):
            gate = None
        else:
            gate = "opened" if self.on("check-before-outputs") else "new"
        if run["phase"] == gate and not run["passed"]:
            raise Refuse
        if run["phase"] == "new":
            self.open_commitments(w, run, deviation)
        elif run["phase"] == "opened":
            self.open_answers(w, j, run, deviation)
        else:
            w.allow(run["opened leaves"])
            w.learn(public_key(run["key"]), run["opened leaves"])
        run["phase"] = NEXT_PHASE[run["phase"]]

    def open_commitments(self, w, run, deviation):
        first = const(1) if self.on("root-not-uniform") else w.draw("root", 1, protected=True)
        second = first if self.on("roots-equal") else w.draw("root", 2, protected=True)
        w.learn(first if self.on("salt-from-root") else w.draw("salt"))
        w1, w2 = run["key"]
        run["opened leaves"] = (first + w1, second)
        for e, root in enumerate((first, second)):
            seeds = (root, root + w1)
            role = "stream" if deviation == "tweak-reported" else "commitment"
            w.learn([oracle(role, e, seed) for seed in seeds])
            w.learn(w2 - sum(oracle("stream", e, seed) for seed in seeds))

    def open_answers(self, w, j, run, deviation):
        hidden = w.draw("a", protected=True)
        w.secret("the hidden value", hidden)
        if deviation == "hidden-value-open":
            sharing = share(("a", j), hidden, self.t - 1, self.points)
            w.learn([sharing[i] for i in self.corrupt + self.points[-1:]])
        # An answer is a mask plus the first challenge times a quadratic function of the key.
        degree, committee = self.t - 1 - self.on("run-degree-low"), self.points[:2 * self.t - 1]
        mask = share(("mask", j), w.draw("mask"), degree, committee)
        product = share(("product", j), run["key"][0] * run["key"][1], degree, committee)
        for i in committee:
            if i in self.corrupt:
                w.learn(mask[i], product[i])
                continue
            factor = oracle("first challenge", j).v
            if deviation == "challenge-reported":
                factor += i
            if deviation == "public-values-differ":
                factor = oracle("equations", j, i % 2).v
            w.learn(mask[i] + product[i] * factor)

    def moves(self, w, budget, rng):
        runs = w.env["runs"]
        for j, run in enumerate(runs):
            if run["phase"] in ("stopped", "signed"):
                continue
            if j not in w.marks("checked") and not self.on("no-key-check"):
                yield 0, ("check", j), self.check_key, j
            elif self.recheck:
                yield 1, ("check", j), self.check_key, j
            yield 0, ("advance", j), self.advance, j
            for name in ("challenge-reported", "hidden-value-open", "public-values-differ", "tweak-reported"):
                if self.on(name):
                    yield 1, ("advance", j, name), self.advance, j, name
            if self.on("key-input-twice") and j not in w.marks("input again"):
                yield 1, ("input", j), self.input_again, j
        earlier = runs[:max(0, len(runs) - self.parallel)]
        if len(runs) < self.runs and all(run["phase"] in ("stopped", "signed") for run in earlier):
            yield from self.begin_moves(budget, rng)

    def begin_moves(self, budget, rng):
        size, outsider = 2 * self.t - 1, self.n + 1
        usual_inputs, usual_committee = self.points[:self.t], self.points[:size]
        inputs = [(0, usual_inputs)] + [(1, s) for s in subsets(self.points, 1, self.t) if s != usual_inputs]
        committees = ([(0, usual_committee)]
                      + [(1, s) for s in subsets(self.points, 1) if s != usual_committee]
                      + [(1, s + (outsider,)) for s in subsets(self.points, 1, size - 1)]
                      + [(1, self.corrupt[:1] * (size - 1) + self.points[-1:])])
        for cost, (inputting, committee) in pick([inputs, committees], budget, rng):
            yield cost, ("begin", inputting, committee), self.begin, inputting, committee, NO_SHIFT
            if set(inputting) & set(self.corrupt) and cost < budget:
                for shift in itertools.product((0, 1), (0, 1), (0, 1), (0, 1, "fit")):
                    if any(shift):
                        yield (cost + 1, ("shift", inputting, committee, shift),
                               self.begin, inputting, committee, shift)

    def at_rest(self, w):
        runs = w.env["runs"]
        shifted = any((run["key"], run["xi"], run["theta"]) != (self.key, self.xi, self.theta) for run in runs)
        if not shifted and not self.on("tag-unverified"):
            w.never(any(run["phase"] == "stopped" for run in runs), "a run without deviation stops")

    def done(self, w):
        return any(run["phase"] == self.end for run in w.env["runs"])

    def features(self, w):
        return tuple((run["phase"], run["passed"]) for run in w.env["runs"]), len(w.view.rows)
