#!/usr/bin/env python3
"""Pingo with helpers: a second program for whole runs, written from specs/pingo.md and the three files specs/glaze-helped*.md.

Run: python3 check.py FILE   for runs.txt, ahead.txt, ahead-steps.txt, dealt.txt or far.txt of ../vectors, or engine.txt of ../../shared/vectors.
It forms each line and exits 0 if all agree.
"""
import importlib
import os
import sys

from base import judge

part = os.path.basename(sys.argv[1]).split(".")[0].replace("-", "_")
judge(sys.argv[1], importlib.import_module({"runs": "online"}.get(part, part)).lines())
