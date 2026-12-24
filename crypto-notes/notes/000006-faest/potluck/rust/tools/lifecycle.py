#!/usr/bin/env python3
"""Take one key through its whole life, with one tfaest process per party, and measure each step.

The key starts with a single signer and is split, refreshed, repaired after a loss, grown and moved to
strangers. For the first --signing-runs keys, the holders sign after every step, and the Rust and Python
verifiers check the signature under the original public key.

With --crashes, this instead kills a party at each of its disk and network writes during a resharing
(which needs strace), recovers as an operator would, and checks that the key still signs. Unflushed writes
survive a kill, so this does not test a loss of power.
"""
import argparse
import itertools
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import bench
import tables


class Sharing:
    """The directories of one sharing: its holders, and then any guests that take part in making it."""

    def __init__(self, life, backend, threshold, holders, guests=0):
        self.threshold = threshold
        root = Path(tempfile.mkdtemp(dir=life.root))
        self.participants = [root / str(party) for party in range(holders + guests)]
        self.homes = self.participants[:holders]
        addresses = [f"127.0.0.1:{next(life.ports)}" for _ in self.participants]
        self.guests = ",".join(f"guest-{i}@{address}" for i, address in enumerate(addresses[holders:])) or None
        for party, home in enumerate(self.participants):
            home.mkdir()
            settings = dict(party=party, addresses=",".join(addresses[:holders]), backend=backend, network=life.network)
            settings["members"] = ",".join(f"member-{member}" for member in range(holders))
            settings["reuse-rule"] = "allot"  # Each pool here is a single quorum.
            (home / "config").write_text("".join(f"{name} = {value}\n" for name, value in settings.items()))
        for i, j in itertools.combinations(range(holders + guests), 2):
            key = os.urandom(32)
            (self.participants[i] / f"channel-{j}.key").write_bytes(key)
            (self.participants[j] / f"channel-{i}.key").write_bytes(key)


class Life:
    """One key."""

    # Below the range that the kernel gives to outgoing connections.
    ports = itertools.cycle(range(20000, 30000))

    def __init__(self, options, network, root):
        self.options, self.network, self.root = options, network, Path(root)
        self.secret = self.root / "secret.key"
        self.key = dict(params=options.params, variant="prime", public_key=self.root / "public.key")
        self.signed = dict(message=self.root / "message", signature=self.root / "signature")
        self.run("single-keygen", secret_key=self.secret, **self.key)

    def command(self, name, **settings):
        flags = ((f"--{flag.replace('_', '-')}", str(value)) for flag, value in settings.items() if value is not None)
        return [self.options.binary, name, *itertools.chain(*flags)]

    def run(self, name, **settings):
        return subprocess.run(self.command(name, **settings), check=True, stdout=subprocess.PIPE, text=True).stdout

    def together(self, name, parties, **common):
        """Runs a command with each party's settings, on a core each. Returns the highest of each cost."""
        cores, processes, before = sorted(os.sched_getaffinity(0), reverse=True), {}, bench.machine_counters()
        for party, own in enumerate(parties):
            (own["home"] / "report").write_text("")
            processes[party] = subprocess.Popen(
                self.command(name, report=own["home"] / "report", **own, **common), stdout=subprocess.DEVNULL,
                preexec_fn=lambda: os.sched_setaffinity(0, {cores[party % len(cores)]}))
        cpu = bench.await_all(processes, name)
        used = {key: value - before[key] for key, value in bench.machine_counters().items()}
        costs = [party_costs((own["home"] / "report").read_text().splitlines()) for own in parties]
        highest = {field: max(cost[field] for cost in costs) for field in costs[0]}
        return highest | {"foreign_cores": max(0, used["busy"] - sum(cpu)) / used["elapsed"]}

    def split(self, new):
        started = time.monotonic()
        self.run("split", secret_key=self.secret, threshold=new.threshold, homes=",".join(map(str, new.homes)))
        return dict(wall=time.monotonic() - started, sent=0, rounds=0)

    def import_key(self, new):
        parties = [dict(home=home, secret_key=None if party else self.secret) for party, home in enumerate(new.homes)]
        return self.together("import", parties, threshold=new.threshold, owner=0, **self.key)

    def reshare(self, new, old_homes):
        parties = [dict(home=home, old_home=old) for home, old in zip(new.participants, old_homes, strict=True)]
        costs = self.together("reshare", parties, threshold=new.threshold, guests=new.guests, **self.key)
        if not all(map(is_erased, filter(None, old_homes))):
            raise RuntimeError("an old share was not erased")
        return costs

    def sign(self, sharing=None):
        """Signs a new message, as the single signer or as the last holders of a sharing, and verifies it."""
        self.signed["message"].write_bytes(os.urandom(32))
        if sharing is None:
            self.run("single-sign", secret_key=self.secret, **self.signed)
        else:
            for config in (home / "config" for home in sharing.homes):  # Signing is not what is measured here.
                config.write_text(config.read_text().replace(f"network = {self.network}", "network = loopback"))
            homes = [dict(home=home) for home in sharing.homes]
            signers = range(len(homes))[-sharing.threshold:]
            self.together("presign", homes, signers=",".join(map(str, signers)), count=2)  # One is left to erase.
            name = self.run("list", **homes[-1]).split()[0]
            self.together("sign", homes[-sharing.threshold:], presignature=name, **self.signed)
        self.run("verify", **self.key, **self.signed)
        arguments = ["prime", self.options.params, self.key["public_key"].read_bytes().hex(), *self.signed.values()]
        if not self.options.crashes:
            subprocess.run([sys.executable, bench.ROOT / "tools/verify.py", *arguments], check=True, stdout=subprocess.DEVNULL)


def party_costs(lines):
    """A resharing reports its black box and then the session around it, whose time includes the box's.
    The box connects in the middle of the protocol, so the round in which it waits for everyone counts too."""
    *boxes, session = (json.loads(line)["costs"] for line in lines)
    session = list(filter(tables.in_protocol, session))
    everything = list(itertools.chain(session, *boxes))
    return dict(wall=tables.total(session, "wall"), sent=tables.total(everything, "sent"),
                rounds=tables.total(everything, "rounds"))


def is_erased(home):
    if (home / "share.key").exists() or any(home.glob("channel-*.key")):
        return False
    return not any((home / "share.retired").read_bytes() + (home / "store").read_bytes())


def live(life):
    """Yields the name and the costs of each step, and the sharing that it made."""
    rehearsal = Sharing(life, "rep3", 2, 3)
    yield "import through the MPC, 2-of-3", life.import_key(rehearsal), rehearsal
    shutil.rmtree(rehearsal.homes[0].parent)

    first = Sharing(life, "rep3", 2, 3)
    yield "split locally, 2-of-3", life.split(first), first
    life.secret.unlink()

    refreshed = Sharing(life, "rep3", 2, 3)
    yield "refresh 2-of-3", life.reshare(refreshed, first.homes), refreshed

    shutil.rmtree(refreshed.homes[2])
    repaired = Sharing(life, "rep3", 2, 3)
    yield "replace a lost share of 2-of-3", life.reshare(repaired, [*refreshed.homes[:2], None]), repaired

    grown = Sharing(life, "shamir", 3, 5)
    yield "grow to 3-of-5", life.reshare(grown, [*repaired.homes, None, None]), grown

    moved = Sharing(life, "rep3", 2, 3, guests=5)
    yield "move to three strangers, 2-of-3", life.reshare(moved, [None] * 3 + grown.homes), moved


def measure(options):
    records, build = [], bench.provenance(options)
    for network, run in itertools.product(options.network.split(","), range(options.runs)):
        with tempfile.TemporaryDirectory(dir=options.state) as root:
            life, signing = Life(options, network, root), run < options.signing_runs
            if signing:
                life.sign()
            for step, costs, sharing in live(life):
                if signing:
                    life.sign(sharing)
                labels = dict(step=step, network=network, params=options.params, signed=signing, build=build)
                records.append(labels | costs)
    if options.output:
        with options.output.open("a") as output:
            output.writelines(json.dumps(record) + "\n" for record in records)

    groups = {}
    for record in records:
        groups.setdefault((record["step"], record["network"]), []).append(record)
    rows = []
    for labels, group in groups.items():
        wall, sent, rounds = ([record[field] for record in group] for field in ("wall", "sent", "rounds"))
        times = "{:.1f} ({:.1f}-{:.1f})".format(*(1e3 * pick(wall) for pick in (statistics.median, min, max)))
        verified = sum(record["signed"] for record in group)
        rows.append([*labels, times, f"{max(sent) / 1e3:.0f}", str(max(rounds)), str(len(group)), str(verified)])
    columns = ["step", "network", "wall ms", "kB sent", "one-way rounds", "runs", "signatures verified"]
    print(tables.table("Median (minimum-maximum), at the party where each cost is highest", columns, rows))
    print("The latency, bytes and rounds of channel handshakes are left out; see docs/measurements.md. An import\n"
          "connects once and a resharing twice. The erased stores are almost empty. Only the local split includes\n"
          "starting the process.")


def crash_once(life, victim, call, count):
    """Kills the victim at its count-th use of a system call. Returns how the key was recovered, or None if
    the victim never got that far."""
    old, new = Sharing(life, "rep3", 2, 3), Sharing(life, "rep3", 2, 3, guests=1)
    life.split(old)
    old_homes = [*old.homes[:2], None, old.homes[2]]  # Holder 2 is replaced, and leaves as a guest.
    for home in old.homes:
        life.run("list", home=home)  # Creates the store.

    def start(party, name, prefix=(), **settings):
        command = life.command(name, home=new.participants[party], guests=new.guests, **life.key, **settings)
        return subprocess.Popen([*prefix, *command], stderr=subprocess.DEVNULL)

    strace = ["strace", "-qq", "-o", os.devnull, f"--trace={call}", f"--inject={call}:signal=KILL:when={count}"]
    processes = [start(party, "reshare", strace if party == victim else (), threshold=2, old_home=home)
                 for party, home in enumerate(old_homes)]
    status = processes[victim].wait()
    if status not in (0, -9):
        raise RuntimeError(f"the victim ended with status {status} instead of being killed")
    deadline = time.monotonic() + 0.5
    for process in processes:  # Those still waiting for the victim to connect would wait for minutes.
        try:
            process.wait(max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()
    if status == 0:
        return None

    processes = [start(party, "confirm", old_homes=home) for party, home in enumerate(old_homes)]
    if any([process.wait() for process in processes]):
        if not all((home / "share.key").exists() for home in old.homes):
            raise RuntimeError("an old share was erased although the new sharing is incomplete")
        life.sign(old)
        return "kept the old sharing"
    if not all(map(is_erased, old.homes)):
        raise RuntimeError("an old share was not erased")
    life.sign(new)
    return "completed the new sharing"


def crash_everywhere(options):
    calls = ["write", "pwrite64", "fsync", "fdatasync", "rename", "unlink", "sendto"]
    for victim, call in itertools.product([0, 2, 3], calls):
        outcomes = []
        for count in itertools.count(1):
            with tempfile.TemporaryDirectory(dir=options.state) as root:
                outcome = crash_once(Life(options, "loopback", root), victim, call, count)
            if outcome is None:
                break
            outcomes.append(outcome)
        print(f"party {victim}, {call}:", {outcome: outcomes.count(outcome) for outcome in outcomes}, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    add = parser.add_argument
    add("--params", default="EM-128f", help="EM-128f, EM-128s, 128f or 128s")
    add("--network", default="loopback", help="a comma-separated list of loopback, lan and wan")
    add("--runs", type=int, default=1, help="keys per network")
    add("--signing-runs", type=int, default=1, help="how many of them sign after every step")
    add("--crashes", action="store_true", help="test crash recovery instead")
    add("--binary", type=lambda text: Path(text).resolve(), default=bench.ROOT / "target/measure/tfaest", help="tfaest")
    add("--state", type=lambda text: Path(text).resolve(), default=bench.ROOT / "target", help="where parties keep state")
    add("--output", type=Path, help="file to append the records to")
    options = parser.parse_args()
    bench.enter_private_network()
    (crash_everywhere if options.crashes else measure)(options)


if __name__ == "__main__":
    main()
