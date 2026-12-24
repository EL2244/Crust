#!/usr/bin/env python3
"""Measure signing as a service: long-running parties, a separate coordinator, and a client.

Every combination of the comma-separated options is one case. A case generates a key without a
dealer and measures the sustained refill rate, the storage per presignature, and the client's
signing latency in each scenario. Every signature is verified. docs/service.md explains the method.
"""
import argparse
import contextlib
import dataclasses
import itertools
import json
import math
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import bench
import tables

SCENARIOS = "refilling,idle,one-down,most-down,frozen,liar-1,liar-2"
PROTOCOLS = ("two-round", "two-round-overlap", "two-round-allot")


def rule_of(protocol):
    return bench.PROTOCOLS[protocol.removesuffix("+sketch")].rule


def nodes_of(protocol):
    return "sketch" if protocol.endswith("+sketch") else "table"


class Service(bench.Committee):
    """The processes of one case."""

    def __init__(self, case, options, root):
        super().__init__(case, options, root)
        self.everyone, self.processes, self.signatures = range(case.parties), {}, []
        self.rule = rule_of(case.protocol)
        self.quorum = (case.parties + case.threshold + 1) // 2 if self.rule == "overlap" else case.threshold
        self.hub = root / "coordinator"
        self.hub.mkdir()
        for party, home in enumerate(self.homes):
            key = os.urandom(32)
            (home / "channel-coordinator.key").write_bytes(key)
            (self.hub / f"channel-{party}.key").write_bytes(key)
        self.launch(self.everyone, "keygen", params=case.params, variant="prime", threshold=case.threshold)
        (self.hub / "public.key").write_bytes((self.homes[0] / "public.key").read_bytes())
        for home in self.homes:
            (home / "report").write_text("")

    def start(self, number, command, directory=None):
        """Replaces process `number`; the coordinator comes after the parties."""
        self.stop(number)
        count = self.options.cores_per_party
        cores = {self.options.cores[(number * count + k) % len(self.options.cores)] for k in range(count)}
        with (self.root / "log").open("a") as log:
            self.processes[number] = subprocess.Popen(command, stderr=log, cwd=directory,
                                                      preexec_fn=lambda: os.sched_setaffinity(0, cores))

    def stop(self, number):
        if process := self.processes.pop(number, None):
            process.kill()
            process.wait()

    def start_party(self, party, lie_in_round=None):
        home = self.homes[party]
        command = self.command("serve", home=home, policy="sign-everything", capacity=1024, report=home / "report",
                               nodes=nodes_of(self.case.protocol))
        if self.case.round_price != "default":
            command += ["--round-price", self.case.round_price]
        if lie_in_round:
            command[:2] = [self.options.binary.parent / "examples/lying_party", "--round", lie_in_round]
        self.start(party, command)

    def start_coordinator(self, stock, refills):
        case = self.case
        addresses = re.search(r"addresses = (.*)", (self.homes[0] / "config").read_text())[1]
        settings = dict(addresses=addresses, params=case.params, threshold=case.threshold, network=case.network,
                        stock=stock, batch=case.batch, refills=refills) | {"reuse-rule": self.rule}
        (self.hub / "config").write_text("".join(f"{name} = {value}\n" for name, value in settings.items()))
        # A socket's path has at most 107 bytes, so neither side names it in full.
        self.start(case.parties, self.command("coordinate", home="."), self.hub)
        client, hub = socket.socket(socket.AF_UNIX), os.open(self.hub, os.O_RDONLY)
        self.wait_until(lambda: client.connect_ex(f"/proc/self/fd/{hub}/socket") == 0)
        os.close(hub)
        self.client = client.makefile("rw")
        self.wait_until_up(self.everyone)

    def request(self, line):
        print(line, file=self.client, flush=True)
        outcome, _, text = self.client.readline().strip().partition(" ")
        if outcome != "ok":
            raise RuntimeError(f"the coordinator answered: {text}")
        return text

    def status(self):
        return json.loads(self.request("status"))

    def wait_until(self, condition):
        deadline = time.monotonic() + self.options.patience
        while not condition():
            if time.monotonic() > deadline or any(process.poll() is not None for process in self.processes.values()):
                raise RuntimeError("the service is stuck:\n" + (self.root / "log").read_text()[-2000:])
            time.sleep(0.02)

    def wait_until_up(self, parties):
        self.wait_until(lambda: self.status()["up"] == list(parties))

    def sign(self):
        """Returns the time that the client waited."""
        message = os.urandom(32)
        started = time.perf_counter()
        signature = self.request(f"sign {message.hex()}")
        waited = time.perf_counter() - started
        self.signatures.append((message, bytes.fromhex(signature)))
        return waited

    def verify_all(self):
        for index, (message, signature) in enumerate(self.signatures):
            (self.root / "message").write_bytes(message)
            (self.root / "signature").write_bytes(signature)
            self.verify("prime", self.root / "message", self.root / "signature", index == 0)

    def cpu_times(self):
        fields = (Path(f"/proc/{self.processes[party].pid}/stat").read_text().split() for party in self.everyone)
        return [(int(stat[13]) + int(stat[14])) / os.sysconf("SC_CLK_TCK") for stat in fields]


def measure_refill(service, refills, options):
    """Times whole waves of sessions, because concurrent sessions tend to finish together."""
    wave, marks = service.case.batch * refills, []
    service.start_coordinator(stock=1 << 19, refills=refills)
    # The first wave only warms up.
    while len(marks) <= options.waves or marks[-1][0]["elapsed"] - marks[0][0]["elapsed"] < options.seconds:
        service.wait_until(lambda: service.status()["made"] >= wave * (len(marks) + 1))
        marks.append((bench.machine_counters(), service.cpu_times()))
    (first, first_cpu), (last, last_cpu) = marks[0], marks[-1]
    made, elapsed = wave * (len(marks) - 1), last["elapsed"] - first["elapsed"]
    cpu = [after - before for before, after in zip(first_cpu, last_cpu)]
    reports = [json.loads((home / "report").read_text().split("\n")[-2]) for home in service.homes]
    return {
        "per_second": made / elapsed,
        "waves": [wave / (b["elapsed"] - a["elapsed"]) for (a, _), (b, _) in itertools.pairwise(marks)],
        "cpu_each": max(cpu) / made,
        "sent_each": max(tables.total(report["costs"], "sent") for report in reports) / service.case.batch,
        "session_wall": max(tables.total(report["costs"], "wall") for report in reports),
        "memory": max(report["peak_memory"] for report in reports),
        "stored_each": max(path.stat().st_size for path in service.hub.glob("stock/*")),
        "foreign_cores": max(0, last["busy"] - first["busy"] - sum(cpu)) / elapsed,
    }


def signatures_in(scenario, options):
    return options.signatures if scenario in ("refilling", "idle") else options.signatures_after_failure


def measure_signing(service, scenario, options):
    """Returns None if too few parties are left for a quorum."""
    spare = service.case.parties - service.quorum
    affected = range({"refilling": 0, "idle": 0, "most-down": max(spare, 2)}.get(scenario, 1))
    if len(affected) > spare:
        return None
    if scenario != "refilling":
        # Fresh processes, so that no refill is running and the coordinator suspects nobody.
        for party in service.everyone:
            service.start_party(party, scenario[5:] if scenario.startswith("liar-") and party in affected else None)
        service.start_coordinator(stock=0, refills=0)
    for party in affected:
        if scenario.endswith("-down"):
            service.stop(party)
        elif scenario == "frozen":
            service.processes[party].send_signal(signal.SIGSTOP)
    before, latencies = service.status(), []
    for _ in range(signatures_in(scenario, options)):
        latencies.append(service.sign())
        time.sleep(options.pause)
    after = service.status()
    return {"latencies": latencies} | {count: after[count] - before[count] for count in ("taken", "attempts")}


def measure(case, refills, options, root):
    if case.protocol.removesuffix("+sketch") not in PROTOCOLS or case.helpers:
        sys.exit(f"this measures only {', '.join(PROTOCOLS)}, without helpers")
    if unknown := set(options.scenarios.split(",")) - {*SCENARIOS.split(","), "none"}:
        sys.exit(f"unknown scenarios: {', '.join(sorted(unknown))}")
    with contextlib.ExitStack() as cleanup:
        service = Service(case, options, root)
        cleanup.callback(lambda: [service.stop(number) for number in list(service.processes)])
        for party in service.everyone:
            service.start_party(party)
        refill = measure_refill(service, refills, options)
        scenarios = [name for name in SCENARIOS.split(",") if name in options.scenarios.split(",")]
        # With the most parties down, allotment leaves the rest with just one quorum's part of the stock.
        parts = math.comb(case.parties, case.threshold) if service.rule == "allot" and scenarios else 0
        needed = sum(signatures_in(name, options) for name in scenarios) + 5 * parts * options.signatures_after_failure
        service.wait_until(lambda: service.status()["stock"] >= needed)
        signing = {name: measure_signing(service, name, options) for name in scenarios}
    service.verify_all()
    return {"quorum": service.quorum, "refill": refill, "signing": {name: s for name, s in signing.items() if s}}


def labels(record):
    # No log is measured, so under the rule "external" only the coordinator prevents reuse.
    trust = "trusted" if rule_of(record["case"]["protocol"]) == "external" else "untrusted"
    return tables.case_cells(record) + [trust, record["refills"], f"{record['build']['cores_per_party']:.2g}"]


def render(records):
    def percentile(values, fraction):
        return tables.seconds(sorted(values)[-(int((1 - fraction) * len(values) + 1e-9) + 1)])

    header = tables.CASE_COLUMNS + ["coordinator", "refills", "cores"]
    refill = [header + ["per second", "per wave", "session", "CPU each", "sent each", "stored each", "memory",
                        "other busy cores", "binary"]]
    signing = [header + ["scenario", "median", "p99", "max", "signatures", "presignatures", "attempts"]]
    for record in records:
        r = record["refill"]
        refill.append(labels(record) + [
            f"{r['per_second']:.3g}", f"{min(r['waves']):.3g}-{max(r['waves']):.3g}", tables.seconds(r["session_wall"]),
            tables.seconds(r["cpu_each"]), *map(tables.size, (r["sent_each"], r["stored_each"], r["memory"])),
            f"{r['foreign_cores']:.1f}", record["build"]["binary_sha256"][:8]])
        for name, s in record["signing"].items():
            times = [percentile(s["latencies"], fraction) for fraction in (0.5, 0.99, 1)]
            if len(s["latencies"]) < 100:
                times[1] = ""
            signing.append(labels(record) + [name, *times, len(s["latencies"]), s["taken"], s["attempts"]])
    return "\n".join([tables.table("Refill", refill[0], refill[1:]), tables.table("Signing", signing[0], signing[1:]),
                      "A failure that leaves no quorum stops signing, and has no row."])


def parse_options():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    bench.add_case_options(parser)
    parser.set_defaults(network="lan", batch="4")
    add = parser.add_argument
    add("--refills", default="2", help="presigning sessions that run at once")
    add("--waves", type=int, default=2, help="least number of times that every refill is timed")
    add("--seconds", type=float, default=5, help="least time for which refills are timed")
    add("--scenarios", default=SCENARIOS, help="conditions under which to time signing, or none")
    add("--signatures", type=int, default=100, help="when refilling and when idle")
    add("--signatures-after-failure", type=int, default=15, help="in each other scenario")
    add("--pause", type=float, default=0.01, help="seconds between signatures")
    add("--patience", type=float, default=900, help="seconds after which the service counts as stuck")
    add("--show", type=Path, nargs="+", help="print the tables for these records instead of measuring")
    return parser.parse_args()


def main():
    options = parse_options()
    if options.show:
        return print(render([record for path in options.show for record in tables.read(path)]))
    options.private_network = bench.enter_private_network()
    options.state.mkdir(parents=True, exist_ok=True)
    build, records = bench.provenance(options), []
    for case, refills in itertools.product(bench.cases(options), map(int, options.refills.split(","))):
        print(*dataclasses.astuple(case), refills, file=sys.stderr)
        with_coordinator = dataclasses.replace(case, parties=case.parties + 1)
        record = {"case": dataclasses.asdict(case), "refills": refills,
                  "build": build | {"cores_per_party": bench.cores_per_party(with_coordinator, options)}}
        with tempfile.TemporaryDirectory(dir=options.state.resolve()) as root:
            records.append(record | measure(case, refills, options, Path(root)))
        if options.output:
            with options.output.open("a") as output:
                output.write(json.dumps(records[-1], separators=(",", ":")) + "\n")
    print(render(records))


if __name__ == "__main__":
    main()
