#!/usr/bin/env python3
"""Verify a signature with the Python implementation in faest.py.

Prints "valid" and exits with status 0, or prints "invalid" and exits with
status 1. A bad command line or an unreadable file gives status 2.
"""

import argparse
import pathlib
import sys

import faest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=faest.VARIANTS)
    parser.add_argument("set", choices=faest.PARAMETER_SETS)
    parser.add_argument("public_key", type=bytes.fromhex,
                        help="x || y, as 64 hexadecimal digits")
    parser.add_argument("message_file", type=pathlib.Path,
                        help="the message, as raw bytes")
    parser.add_argument("signature_file", type=pathlib.Path,
                        help="the signature, as raw bytes")
    arguments = parser.parse_args()
    try:
        message = arguments.message_file.read_bytes()
        signature = arguments.signature_file.read_bytes()
    except OSError as error:
        parser.error(str(error))

    p = faest.PARAMETER_SETS[arguments.set]
    valid = faest.verify(
        arguments.variant, p, arguments.public_key, message, signature)
    print("valid" if valid else "invalid")
    return 0 if valid else 1


if __name__ == "__main__":
    sys.exit(main())
