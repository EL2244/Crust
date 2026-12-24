#!/usr/bin/env python3
"""Tests that the tools do not mislabel or miscount a measurement."""
import lzma
import os
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

import bench
import report
import service
import tables


class Labels(unittest.TestCase):
    def test_a_copied_or_stale_binary_is_noticed(self):
        with tempfile.TemporaryDirectory() as directory:
            binary, source = Path(directory, "tfaest"), Path(directory, "main.rs")
            source.touch()
            binary.touch()
            self.assertFalse(bench.is_current(binary))
            binary.with_suffix(".d").write_text(f"{binary}: {source}\n")
            self.assertTrue(bench.is_current(binary))
            os.utime(binary, (0, 0))
            self.assertFalse(bench.is_current(binary))

    def test_records_are_read_plain_or_compressed(self):
        with tempfile.TemporaryDirectory() as directory:
            run = Path(directory)
            (run / "b.jsonl").write_text("1\n2\n")
            (run / "a.jsonl.xz").write_bytes(lzma.compress(b"3\n"))
            (run / "tables.md").write_text("not a record\n")
            self.assertEqual(report.load("*.jsonl", [run]), [1, 2, 3])
            (run / "a.jsonl").write_text("3\n")
            self.assertRaises(SystemExit, report.load, "*.jsonl", [run])

    def test_shared_cores_are_recorded(self):
        options = SimpleNamespace(cores=[0, 1, 2, 3], cores_per_party=1)
        self.assertEqual(bench.cores_per_party(SimpleNamespace(parties=3), options), 1)
        self.assertEqual(bench.cores_per_party(SimpleNamespace(parties=5), options), 0.8)

    def test_no_handshake_time_is_given_for_an_emulated_network(self):
        presign = {"connect_wall": {"median": 0.03}}
        for network, cell in [("loopback", "30.0 ms"), ("wan", "not emulated")]:
            self.assertEqual(tables.channel_setup({"case": {"network": network}, "presign": presign}), cell)

    def test_the_service_names_its_security_and_measures_no_other_protocol(self):
        def case(protocol):
            return bench.Case("rep3", 2, 3, "semi-honest", "128f", protocol, "lan", 1, "default", 0)

        for protocol, trust in [("two-round+sketch", "trusted"), ("two-round-allot", "untrusted")]:
            labels = service.labels({"case": vars(case(protocol)), "refills": 1, "build": {"cores_per_party": 1}})
            self.assertLessEqual({trust, "semi-honest", "128f"}, set(labels))
        self.assertRaises(SystemExit, service.measure, case("v3"), 1, None, None)


if __name__ == "__main__":
    unittest.main(buffer=True)
