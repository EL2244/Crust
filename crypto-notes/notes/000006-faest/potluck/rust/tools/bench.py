#!/usr/bin/env python3
"""Measure threshold signing end to end, with one tfaest process per party.

Every combination of the comma-separated options is one case. A case generates a key without a
dealer, makes presignatures, signs a different message with each, and verifies every signature.
Its records are appended to the output only if all of that succeeds. docs/measurements.md explains
the method, and tools/tables.py summarises the records.
"""
import argparse
import collections
import dataclasses
import fcntl
import hashlib
import itertools
import json
import os
import re
import shlex
import socket
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import tables

ROOT = Path(__file__).resolve().parent.parent

# `shared` says whether presignatures are made for all parties or for one quorum.
Protocol = collections.namedtuple("Protocol", "variant shared rule")
PROTOCOLS = {
    "two-round": Protocol("prime", True, "external"),
    "two-round-overlap": Protocol("prime", True, "overlap"),
    "two-round-allot": Protocol("prime", True, "allot"),  # Only for tools/service.py.
    "two-round-fixed": Protocol("prime", False, "overlap"),
    "v3": Protocol("v3", True, "external"),  # No presignatures, so the rule is not used.
}


@dataclasses.dataclass
class Case:
    backend: str
    threshold: int
    parties: int
    security: str
    params: str
    protocol: str
    network: str
    batch: int
    round_price: str
    helpers: int  # The last of the parties.


def enter_private_network():
    """Gives this process tree a loopback interface of its own, if the system allows it."""
    try:
        os.unshare(os.CLONE_NEWNET)
    except (AttributeError, PermissionError):
        return False
    set_interface_flags, up = 0x8914, 1
    with socket.socket() as handle:
        fcntl.ioctl(handle, set_interface_flags, struct.pack("16sh22x", b"lo", up))
    return True


def machine_counters():
    """The kernel's running totals for the whole machine and for the loopback interface."""
    ticks = [int(field) for field in Path("/proc/stat").read_text().split()[1:9]]
    user, nice, system, _, _, irq, softirq, steal = (t / os.sysconf("SC_CLK_TCK") for t in ticks)
    traffic = re.search(r"\blo:\s*(\d+)\s+(\d+)", Path("/proc/self/net/dev").read_text())
    return {
        "elapsed": time.monotonic(),
        "busy": user + nice + system + irq + softirq,
        "stolen": steal,
        "bytes": int(traffic[1]),
        "packets": int(traffic[2]),
    }


def free_ports(count):
    listeners = [socket.create_server(("127.0.0.1", 0)) for _ in range(count)]
    ports = [listener.getsockname()[1] for listener in listeners]
    for listener in listeners:
        listener.close()
    return ports


class Committee:
    """The directories of all parties of one case."""

    def __init__(self, case, options, root):
        self.case, self.options, self.root = case, options, root
        self.homes = [root / f"party-{party}" for party in range(case.parties)]
        addresses = ",".join(f"127.0.0.1:{port}" for port in free_ports(case.parties))
        for party, home in enumerate(self.homes):
            home.mkdir()
            settings = dict(party=party, addresses=addresses, security=case.security, network=case.network)
            settings["members"] = ",".join(home.name for home in self.homes)
            settings["reuse-rule"] = PROTOCOLS[case.protocol.removesuffix("+sketch")].rule
            if case.backend != "default":
                settings.update(backend=case.backend)
            (home / "config").write_text("".join(f"{name} = {value}\n" for name, value in settings.items()))
        for i, j in itertools.combinations(range(case.parties), 2):
            key = os.urandom(32)
            (self.homes[i] / f"channel-{j}.key").write_bytes(key)
            (self.homes[j] / f"channel-{i}.key").write_bytes(key)

    def command(self, name, **settings):
        flags = ((f"--{flag.replace('_', '-')}", str(value)) for flag, value in settings.items())
        return [self.options.binary, name, *itertools.chain(*flags)]

    def launch(self, parties, name, **settings):
        """Runs a command at each of the parties and returns one record per session."""
        before, processes = machine_counters(), {}
        for party in parties:
            home, count = self.homes[party], self.options.cores_per_party
            cores = {self.options.cores[(party * count + k) % len(self.options.cores)] for k in range(count)}
            (home / "report").write_text("")
            processes[party] = subprocess.Popen(
                self.command(name, home=home, report="report", **settings), cwd=home,
                stdout=subprocess.DEVNULL, preexec_fn=lambda: os.sched_setaffinity(0, cores))
        cpu = await_all(processes, name)
        used = {key: value - before[key] for key, value in machine_counters().items()}
        kernel = {
            "cpu": sum(cpu),
            "elapsed": used["elapsed"],
            "foreign_cores": max(0, used["busy"] - sum(cpu)) / used["elapsed"],
            "stolen_cores": used["stolen"] / used["elapsed"],
        }
        if self.options.private_network:
            kernel.update(bytes=used["bytes"], packets=used["packets"])
        reports = [(self.homes[party] / "report").read_text().splitlines() for party in parties]
        sessions = [[json.loads(line) for line in lines] for lines in zip(*filter(None, reports), strict=True)]
        everything = [cost for session in sessions for party in session for cost in party["costs"]]
        metered = {"bytes": tables.total(everything, "sent"), "cpu": tables.total(everything, "cpu")}
        return [
            {"command": name, "session": index, "launch": {"kernel": kernel, "metered": metered}, "reports": session}
            for index, session in enumerate(sessions)
        ]

    def verify(self, variant, message, signature, independently):
        """Checks a signature with the single-signer verifier and, if asked, the Python one."""
        params, key = self.case.params, self.homes[0] / "public.key"
        rust = self.command("verify", params=params, variant=variant, public_key=key, message=message,
                            signature=signature)
        python = [sys.executable, ROOT / "tools/verify.py", variant, params, key.read_bytes().hex(), message, signature]
        for command in [rust, python] if independently else [rust]:
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL)


def await_all(processes, name):
    """Returns the CPU time that the kernel charged to each process. One failure stops them all."""
    running, cpu = {process.pid: party for party, process in processes.items()}, []
    try:
        while running:
            pid, status, usage = os.wait4(-1, 0)
            party = running.pop(pid)
            processes[party].returncode = os.waitstatus_to_exitcode(status)
            if status != 0:
                raise RuntimeError(f"{name} failed at party {party} with status {processes[party].returncode}")
            cpu.append(usage.ru_utime + usage.ru_stime)
    finally:
        for party in running.values():
            processes[party].kill()
            processes[party].wait()
    return cpu


def measure(case, options, root, independent_checks):
    """One launch: a new key, its presigning sessions, and a signature from each presignature."""
    committee, everyone = Committee(case, options, root), range(case.parties)
    variant, shared, rule = PROTOCOLS[case.protocol.removesuffix("+sketch")]
    holders = everyone[:case.parties - case.helpers]
    pool = holders if shared else holders[-case.threshold:]
    signers = pool[-((len(pool) + case.threshold + 1) // 2 if rule == "overlap" else case.threshold):]
    records = committee.launch(everyone, "keygen", params=case.params, variant=variant, threshold=case.threshold,
                               **({"helpers": case.helpers} if case.helpers else {}))

    settings = {} if case.round_price == "default" else {"round-price": case.round_price}
    if variant == "v3":
        return records + measure_v3(committee, settings, independent_checks)
    settings.update(signers=",".join(map(str, pool)), count=case.batch, sessions=options.sessions)
    if case.protocol.endswith("+sketch"):
        settings.update(nodes="sketch")
    records += committee.launch(everyone, "presign", **settings)

    presignatures = sorted(path.name for path in (committee.homes[signers[0]] / "presignatures").iterdir())
    if len(presignatures) != case.batch * options.sessions:
        raise RuntimeError("some presignatures are missing")
    for index, presignature in enumerate(presignatures):
        message = root / "message"
        message.write_bytes(os.urandom(32))
        stored = (committee.homes[signers[0]] / "presignatures" / presignature).stat().st_size
        [record] = committee.launch(signers, "sign", presignature=presignature, signers=",".join(map(str, signers)),
                                    message=message, signature="signature")
        outputs = [committee.homes[party] / "signature" for party in signers]
        if len({path.read_bytes() for path in outputs}) != 1:
            raise RuntimeError("the signers' outputs differ")
        independently = index < independent_checks
        committee.verify(variant, message, outputs[0], independently)
        records.append(record | {"signature_bytes": outputs[0].stat().st_size, "verified_independently": independently,
                                 "presignature_bytes": stored})
        for path in outputs:
            path.unlink()
    return records


def measure_v3(committee, settings, independent_checks):
    """Under an unmodified v3 key, each session is one whole signature."""
    names = [f"signature-{index}" for index in range(committee.options.sessions)]
    messages = [committee.root / f"message-{index}" for index in range(len(names))]
    for message in messages:
        message.write_bytes(os.urandom(32))
    records = committee.launch(range(committee.case.parties), "sign-v3", message=",".join(map(str, messages)),
                               signature=",".join(names), **settings)
    for index, (record, message, name) in enumerate(zip(records, messages, names, strict=True)):
        signature, independently = committee.homes[0] / name, index < independent_checks
        committee.verify("v3", message, signature, independently)
        record.update(signature_bytes=signature.stat().st_size, verified_independently=independently)
    return records


def cases(options):
    axes = (options.committee, options.security, options.params, options.protocol, options.network, options.batch,
            options.round_price)
    for committee, security, params, protocol, network, batch, price in itertools.product(*(a.split(",") for a in axes)):
        if protocol.startswith("v3") and (protocol, batch) != ("v3", "1"):
            sys.exit("v3 has no presignatures, and so no batches or sketch")
        backend, _, group = committee.rpartition("/")
        numbers = re.fullmatch(r"(\d+)-of-(\d+)(?:\+(\d+))?", group).groups("0")
        threshold, holders, helpers = map(int, numbers)
        if not 1 <= threshold <= holders:
            sys.exit(f"{committee}: the threshold must lie between 1 and the number of holders")
        yield Case(backend or "default", threshold, holders + helpers, security, params, protocol, network,
                   int(batch), price, helpers)


def is_current(binary):
    """Whether cargo built the binary in this place, after the last change to its sources."""
    try:
        _, *sources = shlex.split(binary.with_suffix(".d").read_text())  # Cargo writes this list.
        return all(os.path.getmtime(source) <= os.path.getmtime(binary) for source in sources)
    except OSError:
        return False


def provenance(options):
    if not is_current(options.binary):
        print(f"warning: {options.binary} is a copy or is out of date", file=sys.stderr)
    return {
        "binary_sha256": hashlib.sha256(options.binary.read_bytes()).hexdigest()[:16],
        "processor": re.search(r"model name\s*: (.*)", Path("/proc/cpuinfo").read_text())[1],
    }


def cores_per_party(case, options):
    """Less than was asked for if the parties have to share cores."""
    return min(options.cores_per_party, len(set(options.cores)) / case.parties)


def add_case_options(parser):
    add = parser.add_argument
    add("--committee", default="rep3/2-of-3", help="[BACKEND/]T-of-N[+HELPERS]; 'tfaest help' lists the backends")
    add("--security", default="malicious-128", help="semi-honest needs a --binary built with the "
        "feature comparisons")
    add("--params", default="EM-128f", help="EM-128f, EM-128s, 128f or 128s")
    add("--protocol", default="two-round", help="two-round (one pool, any t sign), two-round-overlap (one pool, "
        "overlapping quorums), two-round-fixed (one quorum), or v3 (unmodified FAEST); "
        "append +sketch for small presignatures")
    add("--network", default="loopback", help="loopback, lan, wan, or for instance 100mbit-80ms")
    add("--batch", default="1", help="presignatures per session")
    add("--round-price", default="default", help="0, low, high or a number of bytes; see 'tfaest help'")
    add("--cores", type=lambda text: [int(core) for core in text.split(",")],
        default=sorted(os.sched_getaffinity(0), reverse=True), help="cores to pin parties to, in order")
    add("--cores-per-party", type=int, default=1, help="shared by all of a party's threads")
    add("--binary", type=lambda text: Path(text).resolve(), default=ROOT / "target/measure/tfaest", help="tfaest")
    add("--state", type=Path, default=ROOT / "target", help="where parties keep state; should be a real disk")
    add("--output", type=Path, help="file to append the records to")


def parse_options():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    add_case_options(parser)
    add = parser.add_argument
    add("--launches", type=int, default=3, help="repetitions, each with a new key and new processes")
    add("--sessions", type=int, default=4, help="presigning sessions per launch; the first is cold")
    add("--independent-checks", type=int, default=1, help="signatures per case that tools/verify.py also checks")
    add("--breakdown", action="store_true", help="also print the costs of each stage")
    return parser.parse_args()


def main():
    options = parse_options()
    options.private_network = enter_private_network()
    options.state.mkdir(parents=True, exist_ok=True)
    build, everything = provenance(options), []
    for case in cases(options):
        print(*dataclasses.astuple(case), file=sys.stderr)
        cores = {"cores_per_party": cores_per_party(case, options)}
        labels = {"case": dataclasses.asdict(case), "build": build | cores}
        records = []
        for launch in range(options.launches):
            checks = options.independent_checks if launch == 0 else 0
            with tempfile.TemporaryDirectory(dir=options.state.resolve()) as root:
                records += (labels | record for record in measure(case, options, Path(root), checks))
        if options.output:
            with options.output.open("a") as output:
                output.writelines(json.dumps(record, separators=(",", ":")) + "\n" for record in records)
        everything += records
    print(tables.render(everything, options.breakdown))


if __name__ == "__main__":
    main()
