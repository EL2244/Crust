"""A transaction validator with shared signatures (Appendix F). Run check.py to test it.

The sighash and the script subset are modeled on BIPs 341 and 342. Signatures are
ideal stand-ins of the right length, since the rule treats the scheme as a black box.
The rule itself is Validator.check_shrincs and Validator.open_record.

A signature argument is one of the following, then an EC signature if the key is hybrid:
    ordinary    type | signature
    record      type+RECORD | key (48) | n (1) | n sighashes | length (2) | signature
    reference   type+REFERENCE | input index (2) | witness element index (2)

Rules.variant is "proposed" for the rule of Appendix F, or one of these weakenings:
    implicit     the signed list is collected while the scripts run
    whole_tx     a shared sighash names neither the input nor its leaf
    free_flags   the sighash omits the two new flags
    any_key      a reference accepts any valid record, whatever its key
"""

from dataclasses import dataclass
from hashlib import sha256, shake_128

ALL, NONE, SINGLE, ANYONECANPAY = 1, 2, 3, 0x80
RECORD, REFERENCE = 0x10, 0x20
FLAGS = RECORD | REFERENCE
TYPES = (0, 1, 2, 3, 0x81, 0x82, 0x83)
PQC, ECC = 0xC2, 0xC4  # leaf versions
SUCCESS, ONE, TWO, DUP2, DROP, DUP, NUMEQUAL = 0x50, 0x51, 0x52, 0x6E, 0x75, 0x76, 0x9C
CODESEP, CHECKSIG, CHECKSIGVERIFY, CHECKSIGADD = 0xAB, 0xAC, 0xAD, 0xBA
EQUALVERIFY, SHA256 = 0x88, 0xA8
NO_CODESEP = 0xFFFFFFFF
KEY_TYPES = {48: 1, 48 + 66: 2, 66: 3}  # by key length, as in ../weights.py: SHRINCS, hybrid, EC
RESERVED = b"\x7f"  # a key type left undefined at first


class Invalid(Exception):
    pass


def need(ok):
    if not ok:
        raise Invalid


def le(n, width):
    return n.to_bytes(width, "little")


def num(b):
    return int.from_bytes(b, "little")


def number(b):
    """A number on the stack: at most four bytes, with the sign in the top bit."""
    need(len(b) <= 4)
    return -(num(b) - (1 << 8 * len(b) - 1)) if b and b[-1] & 0x80 else num(b)


def item(n):
    """The shortest item for a number."""
    b = le(abs(n), (abs(n).bit_length() + 8) // 8) if n else b""
    return b[:-1] + bytes([b[-1] | 0x80]) if n < 0 else b


def true(b):
    return any(b[:-1]) or any(x & 0x7F for x in b[-1:])


def compact(n):
    return le(n, 1) if n < 253 else b"\xfd" + le(n, 2) if n < 2**16 else b"\xfe" + le(n, 4)


def var(b):
    return compact(len(b)) + b


def sha(*parts):
    return sha256(b"".join(parts)).digest()


def tagged(tag, *parts):
    return sha(sha(tag), sha(tag), *parts)


def leaf_hash(version, script):
    return tagged(b"TapLeaf", bytes([version]), var(script))


def branch(a, b):
    return tagged(b"TapBranch", *sorted((a, b)))


def list_hash(key, hashes):
    return tagged(b"SharedSig", key, *hashes)


def typed(key):
    return bytes([KEY_TYPES[len(key)]]) + key


def sign(key, message, size=5777):
    """The one valid signature on a message. The tests' attackers call this only with their own key."""
    return shake_128(b"ideal" + key + message).digest(size)


def script(*items):
    """Assemble a script from opcodes (integers) and data pushes (bytes)."""
    push = lambda b: (b"" if len(b) < 76 else b"\x4c") + bytes([len(b)]) + b
    return b"".join(bytes([x]) if isinstance(x, int) else push(x) for x in items)


def parse(code, last=None):
    """The inverse of script(). It stops after the opcode last."""
    ops, p = [], 0
    while p < len(code) and ops[-1:] != [last]:
        op, p = code[p], p + 1
        if op <= 0x4C:
            if op == 0x4C:
                op, p = num(code[p : p + 1]), p + 1
            need(p + op <= len(code))
            op, p = code[p : p + op], p + op
        ops.append(op)
    return ops


@dataclass
class Input:
    outpoint: bytes
    root: bytes  # the spent output's script tree
    witness: list  # arguments, script, control block, optional annex
    amount: int = 10_000
    sequence: int = 0xFFFFFFFD
    program: int = 0x52  # the opcode for the output's witness version

    def parts(self):
        """Split the witness into (arguments, script, control block, annex or None)."""
        w = list(self.witness)
        annex = w.pop() if len(w) >= 2 and w[-1][:1] == b"\x50" else None
        need(len(w) >= 2 and len(w[-1]) % 32 == 1)
        return w[:-2], w[-2], w[-1], annex

    def spk(self):
        return var(bytes([self.program, 32]) + self.root)

    def witness_bytes(self):
        return compact(len(self.witness)) + b"".join(map(var, self.witness))


@dataclass
class Tx:
    ins: list
    outs: list  # serialized outputs
    locktime: int = 0
    version: int = 2

    def base(self):  # what the txid covers
        ins = b"".join(x.outpoint + b"\0" + le(x.sequence, 4) for x in self.ins)
        return (
            le(self.version, 4)
            + compact(len(self.ins))
            + ins
            + compact(len(self.outs))
            + b"".join(self.outs)
            + le(self.locktime, 4)
        )

    def weight(self):
        return 4 * len(self.base()) + 2 + sum(len(x.witness_bytes()) for x in self.ins)


@dataclass(frozen=True)
class Rules:
    variant: str = "proposed"
    # After a later soft fork, SUCCESS is a no-op and RESERVED is SHRINCS with sharing.
    upgraded: bool = False
    sharing_at_launch: bool = True
    item_limit: int = 14_121  # the longest argument: a full record and an EC signature


def sighash(tx, i, kind, codesep=NO_CODESEP, variant="proposed"):
    """The sighash of input i, where kind is the sighash type with its flags."""
    need(kind & ~FLAGS in TYPES and kind & FLAGS != FLAGS)
    x, outputs = tx.ins[i], kind & 3
    _, code, control, annex = x.parts()
    m = [bytes([0, kind & ~FLAGS if variant == "free_flags" else kind]), le(tx.version, 4), le(tx.locktime, 4)]
    if not kind & ANYONECANPAY:
        for field in (
            lambda y: y.outpoint,
            lambda y: le(y.amount, 8),
            lambda y: y.spk(),
            lambda y: le(y.sequence, 4),
        ):
            m.append(sha(*map(field, tx.ins)))
    if outputs not in (NONE, SINGLE):
        m.append(sha(*tx.outs))
    if variant == "whole_tx" and kind & FLAGS:
        return tagged(b"TapSighash", *m)
    m.append(bytes([2 + (annex is not None)]))
    m.append(x.outpoint + le(x.amount, 8) + x.spk() + le(x.sequence, 4) if kind & ANYONECANPAY else le(i, 4))
    if annex is not None:
        m.append(sha(var(annex)))
    if outputs == SINGLE:
        need(i < len(tx.outs))
        m.append(sha(tx.outs[i]))
    return tagged(b"TapSighash", *m, leaf_hash(control[0], code), b"\0", le(codesep, 4))


class Validator:
    def __init__(self, tx, rules=Rules()):
        self.tx, self.rules = tx, rules
        self.opened = {}  # records already verified; affects time but not the result
        self.lists = {}  # used only by the implicit variant
        self.passed, self.verifications = [], 0  # read by the tests

    def verify(self, key, message, sig):
        self.verifications += 1
        need(sig == sign(key, message))

    def open_record(self, e):
        """Verify the record at the start of a witness element; return (key, sighashes, length)."""
        if e not in self.opened:
            need(len(e) > 50 and e[0] & FLAGS == RECORD and e[0] & ~FLAGS in TYPES)
            key, p = e[1:49], 50 + 32 * e[49]
            hashes, end = [e[q : q + 32] for q in range(50, p, 32)], p + 2 + num(e[p : p + 2])
            need(end <= len(e))
            self.verify(key, list_hash(key, hashes), e[p + 2 : end])
            self.opened[e] = key, set(hashes), end
        return self.opened[e]

    def check_shrincs(self, key, m, arg, length):
        """Check arg[:length], the SHRINCS part of a signature argument, against message m."""
        if not arg[0] & FLAGS:
            return self.verify(key, m, arg[1:length])
        if self.rules.variant == "implicit":
            need((key not in self.lists) == bool(arg[0] & RECORD) == (length > 1))
            return self.lists.setdefault(key, (arg[1:length], []))[1].append(m)
        if arg[0] & RECORD:
            signer, hashes, end = self.open_record(arg)
            need(end == length)
        else:
            j, k = num(arg[1:3]), num(arg[3:5])
            need(length == 5 and j < len(self.tx.ins) and k < len(self.tx.ins[j].witness))
            signer, hashes, _ = self.open_record(self.tx.ins[j].witness[k])
        need((signer == key or self.rules.variant == "any_key") and m in hashes)

    def check(self, i, version, key, arg, codesep):
        """One signature opcode. Returns its charge against the input's budget."""
        reserved = key[:1] == RESERVED
        if reserved and not self.rules.upgraded:
            return 50 * bool(arg)  # an unknown key type, as in BIP 342
        need(
            len(key) - 1 in ((66,) if version == ECC else (48, 48 + 66))
            and (reserved or key == typed(key[1:]))
        )
        key = key[1:]
        if not arg:
            return 0
        m, length = sighash(self.tx, i, arg[0], codesep, self.rules.variant), len(arg)
        if len(key) != 48:
            length -= 132
            need(length >= 1 and arg[length:] == sign(key[-66:], m, 132))
        if version == ECC:
            need(length == 1 and not arg[0] & FLAGS)
        else:
            need(self.rules.sharing_at_launch or reserved or not arg[0] & FLAGS)
            self.check_shrincs(key[:48], m, arg, length)
        self.passed.append((key, i, arg[0], codesep))
        return max(50, len(arg))

    def run(self, i):
        """Check input i's Merkle path and run its script."""
        x = self.tx.ins[i]
        stack, code, control, _ = x.parts()
        version, node = control[0], leaf_hash(control[0], code)
        for p in range(1, len(control), 32):
            node = branch(node, control[p : p + 32])
        need(node == x.root)
        if version not in (PQC, ECC):
            return
        ops = parse(code, None if self.rules.upgraded else SUCCESS)
        if SUCCESS in ops and not self.rules.upgraded:
            return
        need(len(stack) <= 1000 and all(len(e) <= self.rules.item_limit for e in stack))
        budget, codesep = 50 + len(x.witness_bytes()), NO_CODESEP

        def pop():
            need(stack)
            return stack.pop()

        for position, op in enumerate(ops):
            if isinstance(op, bytes):
                stack.append(op)
            elif op in (ONE, TWO):
                stack.append(bytes([op - 0x50]))
            elif op == DROP:
                pop()
            elif op == SHA256:
                stack.append(sha(pop()))
            elif op == EQUALVERIFY:
                need(pop() == pop())
            elif op == DUP:
                stack += [pop()] * 2
            elif op == DUP2:
                stack += [pop(), pop()][::-1] * 2
            elif op == NUMEQUAL:
                stack.append(item(number(pop()) == number(pop())))
            elif op == CODESEP:
                codesep = position
            elif op in (CHECKSIG, CHECKSIGVERIFY, CHECKSIGADD):
                key, count, arg = pop(), number(pop()) if op == CHECKSIGADD else 0, pop()
                budget -= self.check(i, version, key, arg, codesep)
                need(budget >= 0)
                if op == CHECKSIGVERIFY:
                    need(arg)
                else:
                    stack.append(item(count + bool(arg)))
            else:
                need(op == SUCCESS)
            need(len(stack) <= 1000)
        need(len(stack) == 1 and true(stack[0]))

    def valid(self, only=None):
        """Whether the whole transaction is valid, or only the given input."""
        try:
            need(self.tx.ins and len({x.outpoint for x in self.tx.ins}) == len(self.tx.ins))
            for i in range(len(self.tx.ins)) if only is None else [only]:
                self.run(i)
            for key, (sig, hashes) in self.lists.items():
                self.verify(key, list_hash(key, hashes), sig)
            return True
        except Invalid:
            return False
