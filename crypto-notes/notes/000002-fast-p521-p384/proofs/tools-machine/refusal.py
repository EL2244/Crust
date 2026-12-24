#!/usr/bin/env python3
"""refusal.py LOG: how a failed run of Lean counts in a control.  A fault is refused if Lean reports an error at a place of a file.  If all errors
are Lean's limit on heartbeats, the proof is not accepted either, and the verdict says so.  A run that ends without an error has no verdict."""
import re, sys


def errors(out):
    """(line, message) of every error"""
    return [(int(m[1] or m[3]), (m[2] or m[4]).strip()) for m in re.finditer(r'^\S+\.lean:(\d+):\d+: error[^:\n]*: ?(.*)|^error: \S+\.lean:(\d+):\d+: (.*)', out, re.M)]


def verdict(r, first=0):
    """r: a finished run; errors count from line first on.  Returns the verdict, and the line and message that it rests on."""
    if r.returncode == 0:
        return 'accepted', ''
    seen = [e for e in errors(r.stdout + r.stderr) if e[0] > first]
    firm = [e for e in seen if not e[1].startswith('(deterministic) timeout')]
    if not seen:
        return 'no verdict', 'exit status %d' % r.returncode
    return 'refused' if firm else 'refused at the limit on heartbeats', 'line %d: %s' % ((firm or seen)[0][0], (firm or seen)[0][1][:70])


def expected(v, fault):
    return v.startswith('refused') if fault else v == 'accepted'


if __name__ == '__main__':
    import types
    print(*verdict(types.SimpleNamespace(returncode=1, stdout=open(sys.argv[1]).read(), stderr='')), sep='|')
