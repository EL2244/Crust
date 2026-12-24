#!/usr/bin/env python3
"""Times views of messages on Linux's own TCP, over a link that delays and loses packets, and writes tcp.txt.

    sudo python3 tcp.py [SECONDS]

Two network namespaces are joined by a link of 50 ms each way and 3 Gbit/s (tcp.c), which loses packets in both
directions. On it 75 connections carry the messages of a consensus view both ways, which makes 150 streams. A view opens
with a certificate and a vote on each stream, and one stream in 25 adds a vote and a block. When two thirds of the first
votes are in, each stream sends a certificate, and when two thirds of the blocks are in, a vote. The view ends when two
thirds of these votes and one chosen block are in. The test views_beside_linux in tests/links.rs plays this on the model.
"""
import fcntl
import multiprocessing
import os
import platform
import select
import socket
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
DELAY, RATE, WARM, CONNECTIONS, TURN = 50_000_000, 3000, 60, 75, 25
CONTROLS = {"kept": ("cubic", 0), "linux": ("cubic", 1), "bbr": ("bbr", 1)}
# A certificate and a vote: as under BLS, with announced lists and with whole lists.
MESSAGES = [(200, 200), (100, 3400), (57_000, 3400)]
CELLS = [(control, loss, block, *sizes) for block, controls in ((1200, ("linux", "bbr")), (100_200, ("kept", "linux")))
         for sizes in MESSAGES for control in controls for loss in (0, 1000, 10_000)]


def side(address, decays):
    """Enters a new namespace with one tunnel. It gives the other end of the tunnel, and the namespace."""
    os.unshare(os.CLONE_NEWNET)
    tunnel = os.open("/dev/net/tun", os.O_RDWR | os.O_NONBLOCK)
    fcntl.ioctl(tunnel, 0x400454CA, struct.pack("16sH", b"tun0", 0x1001))
    for words in (f"addr add {address}/24 dev tun0", "link set dev tun0 up mtu 1500 txqueuelen 10000"):
        subprocess.run(["ip", *words.split()], check=True)
    for name, value in (("tcp_slow_start_after_idle", decays), ("tcp_no_metrics_save", 1)):
        Path(f"/proc/sys/net/ipv4/{name}").write_text(str(value))
    return tunnel, os.open("/proc/thread-self/ns/net", os.O_RDONLY)


def connect(space, algorithm):
    """Both directions of each connection, as pairs of the writing and the reading socket."""
    listener = socket.create_server(("10.9.0.2", 9000), backlog=128)
    listener.setsockopt(socket.IPPROTO_TCP, socket.TCP_CONGESTION, algorithm)
    os.setns(space, os.CLONE_NEWNET)
    pairs = []
    for _ in range(CONNECTIONS):
        near = socket.socket()
        near.setsockopt(socket.IPPROTO_TCP, socket.TCP_CONGESTION, algorithm)
        near.connect(("10.9.0.2", 9000))
        pairs.append((near, listener.accept()[0]))
        for end in pairs[-1]:
            end.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            end.setsockopt(socket.SOL_SOCKET, 32, 64 << 20)  # SO_SNDBUFFORCE
            end.setblocking(False)
    return pairs + [(far, near) for near, far in pairs]


def views(streams, block, certificate, vote, seconds):
    """The times in ms of all views that start after the first minute."""
    every, poll, room = range(len(streams)), select.epoll(), bytearray(1 << 20)
    readers = {reader.fileno(): i for i, (_, reader) in enumerate(streams)}
    for reader in readers:
        poll.register(reader, select.EPOLLIN)
    wrote, read, times, view, begin = [0] * len(streams), [0] * len(streams), [], 0, time.monotonic()

    def send(which, *sizes):
        for i in which:
            for size in sizes:
                assert streams[i][0].send(bytes(size)) == size
                wrote[i] += size
        return wrote[:]

    most = lambda which, sent: 3 * sum(read[i] >= sent[i] for i in which) >= 2 * len(which)
    while (start := time.monotonic()) < begin + WARM + seconds:
        view += 1
        leads = [i for i in every if (view + i) % TURN == 0]
        chosen = leads[view // TURN % len(leads)]
        first, blocks, final, voted = send(every, certificate, vote), send(leads, vote, block), None, None
        while not (final and voted and most(every, voted) and read[chosen] >= blocks[chosen]):
            for reader, _ in poll.poll(1):
                try:
                    while count := streams[readers[reader]][1].recv_into(room):
                        read[readers[reader]] += count
                except BlockingIOError:
                    pass
            final = final or most(every, first) and send(every, certificate)
            voted = voted or most(leads, blocks) and send(every, vote)
        times += [1e3 * (time.monotonic() - start)] * (start >= begin + WARM)
    return sorted(times)


def line(job):
    seed, (control, loss, *sizes), seconds, program = job
    algorithm, decays = CONTROLS[control]
    (near, space), (far, _) = side("10.9.0.1", decays), side("10.9.0.2", decays)
    link = subprocess.Popen([program, *map(str, (near, far, loss, seed, DELAY, RATE))], pass_fds=[near, far])
    try:
        times = views(connect(space, algorithm.encode()), *sizes, seconds)
    finally:
        link.kill()
    at = lambda share: times[int(share * len(times))]
    return "%s %d %d %d %d %d %.1f %.1f %.1f" % (control, loss, *sizes, len(times), sum(times) / len(times), at(0.5), at(0.9))


if __name__ == "__main__":
    seconds = int(sys.argv[1]) if sys.argv[1:] else 240
    with tempfile.TemporaryDirectory() as folder:
        subprocess.run(["cc", "-O2", "-o", f"{folder}/link", HERE / "tcp.c"], check=True)
        jobs = [(seed, cell, seconds, f"{folder}/link") for seed, cell in enumerate(CELLS)]
        with multiprocessing.Pool(max(len(os.sched_getaffinity(0)) // 2, 1), maxtasksperchild=1) as pool:
            lines = pool.map(line, jobs, chunksize=1)
    release = ".".join(platform.release().split(".")[:2])
    head = (f"# Linux {release}, {seconds} s a line: control, losses in a million, bytes of a block, a certificate and a vote,"
            " views; mean, median and p90 in ms")
    (HERE / "tcp.txt").write_text("\n".join([head] + lines) + "\n")
