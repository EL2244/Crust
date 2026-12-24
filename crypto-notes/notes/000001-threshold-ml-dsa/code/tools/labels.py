#!/usr/bin/env python3
"""labels.py [--list] [--self-test]  lists the labels of hashes and signatures, and looks for labels that serve two uses.

A label is a fixed string that reaches a hash or a signature: a customization string, a context string, a prefix of an
input, or a purpose under another label. The script follows each string of a library, outside its tests, through calls,
bindings, fields and results to the place that frames it. It reports four kinds of hit:

  equal    one label, framed one way, serves two functions, or two numbers of one family of purposes are equal
  prefix   a label begins another, and no length, padding or end of input marks where the shorter one stops
  shared   two crates write labels under one prefix, and the table of families does not name them as one design
  differs  a specification prints a label that its crates lack, or the reverse

The same string under cSHAKE, under KMAC, as a part with its length and as a context string gives four independent
functions, so it is no hit. The exit code is 1 on a hit of the first three kinds or on a line of the allow list that
matches nothing, and 2 if the checks did not run.
--list also prints every label. Each run begins with the self-test.

The reading goes by names and signatures and does not compile the code. It can miss a label that is built at run time,
and it does not compare two calls inside one function. A string that only goes into a buffer counts if the buffer is
followed to a hash or a signature, or if the string has the shape of a label (a prefix with a slash, or hyphens). A
common word counts as printed if a specification sets it apart anywhere, so the list of differences can be too short. It does not
read each way in which a specification shortens a label (a star, a leading slash), so the list can hold false lines too.

The script is an aid to a reader, and a clean run does not show that two uses stand apart. labels-planted.py tests it
on copies of the tree, where it renames a label to another that the same function takes. A hit names nearly all such
plants if the function takes further labels, about two in three if it takes these two alone, which then read as one
use, and few if both calls lie in one function. About a quarter of the labels lie outside this test. Outside its table
of families the script does not compare kind bytes, step bytes or domain bytes. Nor does it compare the versions of
crates of one family, contexts that only a verifier uses, or names in macros. A line of the allow list names functions,
and not inputs or offsets, and a line with a star also clears new hits. Experiments, fuzz, prototypes and the plays on the
chain are not read. The run stops if another source file with a string in the shape of a label was not read."""
import argparse
import collections
import fnmatch
import itertools
import os
import re
import sys
import tempfile
import tomllib
from pathlib import Path

# Features that only tests and demonstrations switch on, and types that the reading looks through.
FOR_TESTS = {"testing", "lab", "mocks", "vectors", "insecure-engine", "trial-rows"}
WRAPPERS = {"Option", "Result", "Box", "Arc", "Rc", "Secret", "Zeroizing", "Wiped", "Vec", "Mutex", "RefCell", "Cow"}
# Calls whose strings are for people.
MESSAGES = set(
    """panic assert assert_eq assert_ne debug_assert debug_assert_eq unreachable expect format print println eprintln
    write writeln write_str error warn info debug trace asm cfg env include_str include_bytes""".split()
)
# Methods and calls that hand the same bytes on, and methods that hand each element to a closure.
SAME = set("as_bytes as_ref as_slice as_str to_vec to_owned to_string clone into iter into_iter copied unwrap".split())
AROUND = {"Some", "Ok", "black_box"}
EACH = {"for_each", "map", "fold", "flat_map", "try_for_each"}
# Calls that append bytes as they are, unless the crate has a function of that name that does more.
RAW = set(
    """absorb absorb_all with update chain_update extend extend_from_slice copy_from_slice put_slice hash shake256
    union""".split()
)
# Those of them that only build a buffer, whose bytes count once the buffer reaches a hash or a signature.
BUILDS = set("extend extend_from_slice copy_from_slice put_slice union".split())
# Methods of the standard lists. A method of a crate with such a name counts only where the types show it.
LISTS = {"push", "push_back", "insert"}
# Calls that write a length, calls that take a context string, and the two functions that take a customization string.
LENGTHS = re.compile("push|encode|number|length|put_|u8|u16|u32|u64")
SIGNS = re.compile("sign|verify|namespace|^mu$")
CONTEXTS = {"ctx", "context", "namespace"}
SINKS = {("cshake256", 1): "cshake", ("kmac256", 1): "kmac"}
# Names of parameters that take a label. They settle which of several methods of one name a call means.
NAMES = CONTEXTS | {"label", "name", "purpose", "tag", "usage", "step", "custom"}
# Functions that put a fixed text around an argument, or frame it in a way of their own. (crate, function, argument)
# gives how the whole is framed (None if the caller frames it) and the function that holds the fixed text.
JOINS = {
    ("code/aggregate/circuits", "Sponge::absorb_bytes", 0): ("part", "Sponge::absorb_bytes"),
    ("code/aggregate/hash", "first_block", 0): ("padded", "first_block"),
    ("code/nunatak", "label", 0): (None, "label"),
    ("code/ogive", "hk", 0): ("padded", "hk"),
    ("code/ogive", "h", 1): ("padded", "h"),
    ("code/ogive", "identity_sign", 1): ("context", "identity_sign"),
    ("code/ogive", "identity_verify", 1): ("context", "identity_verify"),
    ("code/rime", "hk", 0): ("padded", "hk"),
    ("code/rime", "h", 1): ("padded", "h"),
    ("code/rime", "identity_sign", 1): ("context", "identity_sign"),
    ("code/rime", "identity_verify", 1): ("context", "identity_verify"),
    ("code/rime-earned", "h", 0): ("cshake", "h"),
    ("code/rime-earned", "hr", 1): ("padded", "hr"),
    ("code/rime-earned", "identity_sign", 1): ("context", "identity_sign"),
    ("code/rime-earned", "identity_verify", 1): ("context", "identity_verify"),
    ("code/moulin/core", "label", 0): (None, "label"),
    ("code/moulin/core", "prf", 1): ("kmac", "label"),
    ("code/moulin/core", "g_under", 1): ("cshake", "label"),
    ("code/moulin/majority-full", "label", 0): (None, "label"),
    ("code/moulin/majority-full", "prf", 1): ("kmac", "label"),
    ("code/moulin/majority-full", "g_under", 1): ("cshake", "label"),
}
# Macros whose strings are labels: how they are framed, and the function that holds the text in front of them.
MACROS = {}
# Crates that are no protocol, and second implementations of a specification, which must repeat its labels.
NO_PROTOCOL = {
    "code/aggregate/vectors", "code/common/harness", "code/common/model-test", "commonware/model-test",
    "commonware/sim",
}
# Folders of crates that measure or attack the others, and so repeat their labels. They are not read.
PLAYS = ("code/experiments/", "code/fuzz/", "code/prototypes/", "commonware/attacks")
SECOND = {
    "code/aggregate/flat-reference", "code/aggregate/reference", "code/aggregate/variants-reference",
    "code/moulin/majority-full", "code/ogive", "code/rime-earned",
}
# Crates with labels that no specification covers.
NO_SPEC = {"code/yardsticks"}
# Crates that make up one design, and so write labels under one prefix. Later ones build on or repeat earlier ones.
FAMILIES = """
code/aggregate/digest code/aggregate/hash code/aggregate/registry code/aggregate/verify code/aggregate/reference \
    code/aggregate/circuits code/aggregate/prove code/aggregate/flat-verify code/aggregate/flat-prove \
    code/aggregate/flat-reference code/aggregate/variants-reference
code/graupel/core code/graupel/keygen code/graupel/reshare
code/moulin/majority code/moulin/helped code/moulin/lines code/moulin/majority-full
code/moulin/mpc code/moulin/unaided
code/freshet commonware/locked
commonware/core commonware/scheme
commonware/handshake commonware/links
code/glaze/core code/glaze/engine code/glaze/proof code/glaze/centred code/glaze/keygen code/glaze/joined \
    code/glaze/groups code/rime-earned code/glaze/lasting code/glaze/lasting-samples code/glaze/lasting-levers
code/glaze/shared code/glaze/helped
code/rime code/ogive code/rime-earned
code/rime-wider code/rime-earned
"""
# Families of numbers that tell purposes apart: crate, file, type and names of the constants.
NUMBERED = {
    "purposes of F": [
        ("code/rime", "frame", "u8", ".*"),
        ("code/rime", "halves", "u8", "RESIDUE|DIGITS"),
        ("code/rime", "math", "u8", "SHAPE|DITHER"),
        ("code/ogive", "frame", "u8", "POOL|GATE|SEAL|LINK"),
    ],
    "kinds of digest": [("code/gyre", "message", "u8", "OF_.*")],
    "domains of the inner hash": [("code/aggregate/reference", "constants", "u64", "DOM_.*")],
    "domains of the prover's inner hash": [("code/aggregate/circuits", "dom", "u64", ".*")],
    "domains of the verifier's inner hash": [
        ("code/aggregate/verify", "dom", "u64", ".*"),
        ("code/aggregate/verify", "domains", "u64", "SHARD|INDEX|KEY"),
        ("code/aggregate/verify", "inner_hash", "u64", "TRANSCRIPT"),
        ("code/aggregate/verify", "messages", "u64", "MESSAGE_DIGEST"),
        ("code/aggregate/verify", "table", "u64", "LIST|WORDS"),
    ],
    "purposes of a source": [("code/moulin/majority", "suite", "u64", "FOR_.*")],
    "purposes of the second source": [("code/moulin/majority-full", "hash", "u64", "FOR_.*")],
    "kinds of statement": [
        ("commonware/core", "vote", "u8", ".*"),
        ("code/freshet", "members", "u8", ".*"),
    ],
    "first bytes of data": [("commonware/epochs", "rules", "u8", ".*_TAG")],
}
# The specifications compared, with their crates. Others have code too. A note names a crate with labels and no row.
SPECS = dict(
    line.split(None, 1)
    for line in """
    aggregate-inner-proof       code/aggregate/verify code/aggregate/hash code/aggregate/reference \
                                code/aggregate/registry code/aggregate/circuits code/aggregate/prove
    aggregate-pinned-values     code/aggregate/verify code/aggregate/prove
    aggregate-proof-system      code/aggregate/verify code/aggregate/hash code/aggregate/reference \
                                code/aggregate/circuits code/aggregate/prove
    all-live                    code/all-live
    gyre                        code/gyre
    gyre-helped                 code/gyre-helped
    certificate-relay           commonware/relay
    extractable-digest          code/aggregate/digest
    moraine-flat                code/aggregate/flat-verify code/aggregate/hash code/aggregate/flat-prove \
                                code/aggregate/flat-reference
    moraine-flat-registered     code/aggregate/flat-verify code/aggregate/hash code/aggregate/flat-prove \
                                code/aggregate/flat-reference
    yedoma                      code/yedoma
    graupel                     code/graupel/core code/graupel/fhe code/graupel/reshare
    graupel-keygen              code/graupel/keygen code/graupel/reshare code/graupel/core
    nunatak                     code/nunatak
    nunatak-cores               code/nunatak-cores
    nunatak-stateless           code/nunatak-stateless
    large-engine                code/large-engine
    own-key-timelock            code/own-key-timelock
    pq-links                    commonware/handshake commonware/links
    serac                       code/serac code/seed-engine
    moulin-on-coverings         code/frazil code/seed-engine
    frazil                      code/frazil
    frazil-robust               code/frazil-robust
    frazil-large                code/frazil-large
    outside-tables              code/outside-tables
    quorum-lock                 code/quorum-lock
    range-keys                  code/range-keys code/nilas-root
    ogive                       code/ogive
    rime                        code/rime
    rime-variants               code/rime
    rime-earned                 code/rime-earned
    rime-wider                  code/rime-wider code/rime-earned
    pingo                       code/glaze/shared
    glaze-helped                code/glaze/helped
    glaze-helped-ahead          code/glaze/helped
    glaze-helped-dealt          code/glaze/helped
    nilas                       code/nilas
    nilas-root                  code/nilas-root
    varve-keys                  code/varve-keys
    varve                       code/varve
    seed-engine                 code/seed-engine
    side-signer                 commonware/side
    signs-on-lines              code/moulin/lines
    simplex-lists               commonware/core commonware/scheme
    simplex-prepared            commonware/prepared
    simplex-seeded              commonware/seeded
    simplex-terms               commonware/epochs
    moulin-unaided              code/moulin/unaided code/moulin/mpc
    moulin-unaided-engine       code/moulin/mpc
    moulin-helped               code/moulin/helped
    moulin-majority             code/moulin/majority code/moulin/majority-full
    moulin-majority-bytes       code/moulin/majority code/moulin/majority-full code/moulin/helped
    moulin-packed               code/moulin/majority code/moulin/majority-full
    moulin-signing              code/moulin/core
    moraine-tree                code/aggregate/verify code/aggregate/hash code/aggregate/variants-reference
    moraine-two-layer           code/aggregate/verify code/aggregate/hash code/aggregate/reference \
                                code/aggregate/registry
    two-layer-variants          code/aggregate/verify code/aggregate/hash code/aggregate/variants-reference
    freshet                     code/freshet commonware/locked
    freshet-bytes               code/freshet commonware/locked
    unregistered-keys           code/aggregate/verify code/aggregate/hash code/aggregate/variants-reference
    """.strip().splitlines()
)
# Hits that are allowed, each for its reason: kind | crates | label | functions | reason. A star matches any text.
# A further function under the same label is a new hit.
ALLOWED = """
equal | code/frazil code/frazil-robust | *pad | Signer::pad pads | the pads of the base, under layer keys and a kid of the robust form
equal | code/frazil-robust | *late | Watch::committed Watch::new | the coordinator's coins, where one byte names the use
equal | code/frazil-robust | *sums | Weights::new bundle_weights | the first byte names the step
shared | code/frazil code/frazil-robust | frazil/ | | the robust form keeps the labels of its base
equal | code/yedoma | *string | holds matched string take | the writer and the readers of one digest
equal | code/yedoma | *kept | keep split test_copy | the writer and the readers of one digest
equal | code/nunatak-cores | *string | holds matched string take | the writer and the reader of one digest
equal | code/nunatak-cores | *owner-key | keep secret_key | the writer and the reader of one digest
equal | code/nunatak-cores | *link-key | keep_link read_link | the writer and the reader of one digest
equal | code/serac | *string | holds matched string take | the writer and the reader of one digest
equal | code/seed-engine | *string | Keys::string taken | the writer and the reader of one digest
differs | * | *nilas-root/freshet | nilas-root | a context that is reserved and not built
equal | code/graupel/keygen | *point | Late::add_stream Late::take_stream | the sender and the receiver
equal | code/graupel/keygen | *encrypt | Late::send_point Late::take_stream | the sender and the receiver
equal | code/glaze/core | toss-commit | Pool::new Pool::toss | one commitment to a party's toss, made at the pool's start and tested when the tosses open
equal | code/glaze/core | check-toss-commit | Pool::check Pool::new | one commitment to a party's toss of the check, made at the pool's start and tested at the check
equal | code/glaze/core code/glaze/joined | rotation | Rotation::expand reflections | one program for public reflections, written again in short words; the joined form reads a seed under a label of its own
equal | code/glaze/joined | points | check_front front | one step of work, which the prover does and the verifier tests
equal | code/glaze/joined | positions | check finish | as for points
equal | code/glaze/joined code/glaze/lasting | * | * | one step of the joined form, written again for pools on a store; the input reads sid, which hashes a task with a design of its own, or the string is one for the key
equal | code/glaze/lasting | store | Store::read Store::write | one tag, made at the write and tested at the load
equal | code/glaze/lasting code/moulin/mpc | draw: * | * | the reading follows calls into functions of the same name, and all crates on a store draw under glaze-lasting/draw
equal | code/glaze/lasting code/glaze/lasting-levers code/moulin/mpc | draw: * | * | the reading follows calls into functions of the same name, and all crates on a store draw under glaze-lasting/draw
equal | code/glaze/lasting-levers | draw: * | * | the reading follows calls into functions of the same name, and all crates on a store draw under glaze-lasting/draw
equal | code/glaze/lasting-levers code/moulin/mpc | draw: * | * | the reading follows calls into functions of the same name, and all crates on a store draw under glaze-lasting/draw
equal | code/glaze/joined code/glaze/lasting code/glaze/lasting-levers | * | * | as for the first crate on a store; the second has a design of its own in its tasks
equal | code/glaze/lasting code/glaze/lasting-levers | * | * | one step in two forms; the input reads sid, a digest or a key of draws that hashes it, and sid hashes a task with a design of its own; files of glaze-lasting-samples count here
equal | code/glaze/joined code/glaze/lasting code/glaze/lasting-levers | engine-crs | * | one string for the key
equal | code/glaze/lasting-levers | block-draws | begin leaves | one leaf, formed at List and again when it opens, in a file of glaze-lasting-samples that both crates read
equal | code/glaze/lasting-levers | matrix | begin read | the prover and the verifier, in a file of glaze-lasting-samples that both crates read
equal | code/glaze/lasting-levers | store | Store::read Store::write | one tag, made at the write and tested at the load, in a file of glaze-lasting-samples that both crates read
equal | code/glaze/helped code/glaze/shared | kappa | kappa_known kappa_known kappa_known kappa_points kappa_points kappa_points | one mask of kappa, which its owner adds and the others take points or terms of; the seeds read kid, which differs between the two designs; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | early | early_known early_known early_known early_known early_masks early_masks early_points early_points early_points early_points | one mask of a leaf, or ahead of the leaves of a series, as for kappa; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | late | Pool::prove Pool::prove check check check late_known late_known late_points | one mask of the later entries, as for kappa; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | bit | Held::of_scores Room::bits bit_label | the same bits enter the engine, the owner's sums and the check, ahead also in the second field; the seeds read kid, which differs between the designs
equal | code/glaze/helped code/glaze/shared | draw | draws draws draws draws pool_draws | one function in both designs and forms, on the signer's own seed and pid, which read kid; parts carry their lengths; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | fresh | Pool::name Pool::name Pool::name Pool::name Pool::name | from bytes that serve once to a public value; the bound form has four parts with their lengths in place of one
equal | code/glaze/helped code/glaze/shared | key-sigma | seed_of seed_of | one function of kid, group and root; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-mask | KeyGen::contribute KeyGen::contribute | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-fraction | KeyGen::contribute KeyGen::contribute | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | enrol-identity | KeyGen::signed KeyGen::signed enrol | one identity key, derived again to sign; a lasting seed serves one description
equal | code/glaze/helped code/glaze/shared | key-coin | KeyGen::begin KeyGen::begin KeyGen::coin_of KeyGen::coin_of | one commitment to a coin, made in round 1 and tested in round 3; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-pad | KeyGen::begin KeyGen::begin KeyGen::unseal KeyGen::unseal | one pad, added by the dealer and removed by the holder; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-tag | KeyGen::begin KeyGen::begin KeyGen::unseal KeyGen::unseal | one tag, made by the dealer and tested by the holder; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-description | Setup::read Setup::read read | one digest of a description, whose first byte is the version
equal | code/glaze/keygen | key-view | Setup::view view | the name of a run; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-commit | KeyGen::commit KeyGen::commit opened record | one commitment to an opening, made in round 3 and tested in round 5; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-list | list_name record record | the digest of the commitments; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-draw | KeyGen::draw KeyGen::draw | the draws of a run; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-run | KeyGen::begin KeyGen::begin | the key of a run; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-coin | KeyGen::begin KeyGen::begin KeyGen::coins_open KeyGen::commit | one commitment to a coin, made in round 1 and tested in round 3; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-pad | KeyGen::seal KeyGen::seal KeyGen::unseal KeyGen::unseal | one pad, added by the dealer and removed by the holder; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-tag | KeyGen::seal KeyGen::seal KeyGen::unseal KeyGen::unseal | one tag, made by the dealer and tested by the holder; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-same | KeyGen::same_of KeyGen::same_of | the comparison of round 2; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-agree | KeyGen::agree KeyGen::agree | the comparison of round 3; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-guard | KeyGen::waiting KeyGen::waiting | a check value that stays in the memory of its run
equal | code/glaze/keygen | key-mask | KeyGen::contribution KeyGen::mask | the mask of a pair; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/keygen | key-pair | KeyGen::certify KeyGen::pair_key | the key of a pair; version 3 repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-draw | KeyGen::draw KeyGen::draw KeyGen::draw_on KeyGen::draw_on | the byte for the kind names the use and fixes the length of the rest; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | fold | begun check check level level opening start | the first byte of the input names the stage; the form ahead repeats the stages on a name that reads pid
equal | code/glaze/helped code/glaze/shared | enrol-kem | KeyGen::compare KeyGen::compare KeyGen::compare enrol | one encapsulation key, derived again to decapsulate; a lasting seed serves one description
equal | code/glaze/shared | key-piece | Ramp::carry Ramp::pieces | one piece, drawn for the contribution and again for the key check
equal | code/glaze/helped code/glaze/shared | key-view | KeyGen::compare KeyGen::compare view | one name of a run in all forms, whose did differs
equal | code/glaze/helped code/glaze/shared | key-list | KeyGen::lst KeyGen::lst Relay::round | the coordinator computes the value of a party again; the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-piece | Laws::piece Ramp::piece | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-noise | Laws::noise Ramp::noise | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | gate | gate gate | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | mask | add_masks respond respond respond | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-store | tag tag | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-commit | sealing sealing | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-run | KeyGen::begin KeyGen::begin | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-same | KeyGen::same_of KeyGen::same_of | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | key-toss | KeyGen::toss KeyGen::toss | the form with helpers repeats the step, and its input reads did, or a name or key that follows from did, which names the version
equal | code/glaze/helped code/glaze/shared | sample | Four::private Samplers::draw | one draw of a nonce in both crates, on 64 new bytes of the draws of Commit, which read pid
equal | code/glaze/helped code/glaze/shared | toss | Pool::toss Seeds::common toss_point | one point of the toss in all forms, on lst, which reads pid; a key serves one form
equal | code/glaze/helped | dealt-fold | close point | one chain of a folding, at the prover and at each checker
equal | code/glaze/helped | dealt-link-fold | Body::fold close | one chain of a folding, at the prover and at each checker
equal | code/glaze/helped | dealt-join | Engine::begin Engine::dealt | one MAC, made by its sender and tested by its receiver
equal | code/glaze/helped | dealt-echo | Engine::echoed Engine::gates Engine::heard Engine::send_level | two echoes, each made and tested, which a byte of the input tells apart
equal | code/glaze/helped | dealt-list | Engine::echoed Engine::gates Engine::heard Engine::last | two lists, each made and tested, which a byte of the input tells apart
equal | code/glaze/helped | dealt-mask | lanes residues | a byte of the input names the field
equal | code/glaze/helped code/glaze/shared | commit | commit commit | one commitment, with cells of the row's width; its input reads pid, which reads kid, and a key serves one form
equal | code/glaze/helped code/glaze/shared | twist | twist twist | the form on dealt masks reads both shifts from the words that the base's call reads or skips, on its own tr
equal | code/glaze/helped | helped-series | Held::of_bits series_start | the same series bits enter the sums modulo P and their twin in the second field
equal | code/glaze/helped | helped-pad-p | Pool::answer Pool::coin Pool::open | the last byte of the input names the step
differs | code/glaze/helped | *key-* | * | the specification takes Hk and its labels from that of pingo
differs | code/glaze/helped | sample | * | the specification takes the step from that of pingo
differs | code/glaze/shared | *key-* | * | the specification prints the prefix once, and each label after it in a call of Hk
equal | code/glaze/helped code/glaze/shared | pad | Pool::answer Pool::answer answer | one pad of a view in all forms; a key serves one form
differs | code/glaze/shared | echo | * | the specification prints it in a call of Stream
differs | code/glaze/shared | veil | * | the specification prints it in a call of Stream
differs | code/glaze/shared | pass | * | the specification prints it in a call of Stream
differs | code/glaze/shared | round | * | the specification prints it in a call of Stream
differs | code/glaze/shared | sample | * | the specification prints it in a call of Stream
differs | code/glaze/shared | twist | * | the specification prints it in a call of Stream
equal | code/gyre-helped | stored | close closed | the writer and the reader of one stored key form the same digest
equal | code/gyre-helped | *kid | Party::handed Party::products | one name of the key, which a helper forms and a holder forms again from the same four parts
equal | code/aggregate/digest code/aggregate/verify | matrix | frame streams | one function, at once and in lanes
equal | code/aggregate/prove code/aggregate/registry code/aggregate/verify | absent-key | KeyRows::absent absent each_index | one value, the key of an empty place
equal | code/aggregate/prove code/aggregate/verify | table-point | list_test point_under | the prover and the verifier draw one point
equal | code/aggregate/reference | outer-tree | tree_node tree_row | the head holds the height, 0 for a row and from 1 for a node
equal | code/graupel/keygen code/moulin/mpc | echo | Channel::tag Late::tag | one function, at the echo named stored, which the channel does not carry in the first design
equal | code/graupel/reshare | reshare-point: pad | OldJoined::deal Run::add_padded | the sender and the receiver
equal | code/graupel/reshare | reshare-point: point | NewJoined::add OldJoined::deal | the sender and the receiver
equal | code/graupel/reshare | reshare-draw: nonce | Run::greet Run::keying | a party draws its value again to test a list
equal | code/graupel/reshare | reshare-draw: weights | NewAdded::weigh NewJoined::add | a party draws its value again to test a list
equal | code/graupel/reshare | echo: joined | Run::joined_tags tags_hold | the sender and the receiver
equal | code/graupel/reshare | echo: dealt | Run::dealt_tags dealt_hold | the sender and the receiver
equal | code/graupel/reshare | echo: weights | NewAdded::weigh tags_hold_new | the sender and the receiver
equal | code/nunatak | mac: sign-close | close open | the sender and the receiver
equal | code/nunatak | mac: sign-skip | skip skipped | the sender and the receiver
equal | code/nunatak | prf: dealer | seal unseal | the sender and the receiver; the two parts take different keys, and equal requests get equal parts
equal | code/nunatak | mac: dealer | seal unseal | the sender and the receiver, under a key that reads sid
equal | code/nunatak | prf: pad-* | Signer::write unframe | the sender and the receiver; the name hashes sid and the transcript, the label names the sender, and a signer runs a sid once
equal | code/nunatak | mac: body-* | Signer::write unframe | the sender and the receiver, under a key that reads sid
equal | code/nunatak | mac: end-* | Signer::read_end Signer::write | the sender and the receiver, under a key that reads sid
equal | code/graupel/keygen code/moulin/unaided | *kem | Early::encapsulate_to Encapsulated::add | the same step in two designs, under a key that each session derives from its own name
equal | code/graupel/keygen code/moulin/block code/moulin/mpc | *view | Landed::digest Late::receive_uploads name | one function, the digest that takes in a reply, on a chain that starts at the name of a session
equal | code/nunatak | prf: keygen-dealt | Keygen::deal Keygen::first_signer | the two holders of a seed
equal | code/nunatak | prf: keygen-piece | Keygen::deal Keygen::first_signer Keygen::second_signer | the two holders of a seed
equal | code/nunatak | prf: proof-dealer | Deal::own_proof open_first open_second | the two holders of a key
equal | code/nunatak | prf: proof-* | Signer::new verifier_one | the two holders of a key
equal | code/nunatak | prf: coins-* | Signer::new verifier_one | the two holders of a key
equal | code/nunatak | prf: coin-keys-* | Signer::new verifier_one | the two holders of a key
equal | code/nunatak-stateless | view: prover | dealer_prover_view evaluator_prover_view | the views of D's proof and of the evaluators' proofs, and the first field is the place of the prover
equal | code/nunatak-stateless | prf: pad | decrypt encrypt | the sender and the receiver
equal | code/nunatak-stateless | prf: proof-v1 | first prove | the two holders of a key
equal | code/nunatak-stateless | prf: proof-v2 | prove second | the two holders of a key
equal | code/nunatak-stateless | prf: deal | Dealing::make judge_deal open_body | the sender, the receiver and whoever judges a complaint
equal | code/nunatak-stateless | prf: forward | judge_forward make_forward open_forward | the sender, the receiver and whoever judges a complaint
equal | code/nunatak-stateless | prf: adder | Adder::key Adder::new | the streams of a new adder are replaced in each round before any draw
equal | code/range-keys | commit | g_mod_q pad_bits | the input holds the lot, whose number fixes how the stream is read
equal | code/rime | mac | Signer::intact close_box open_box | the writer, the reader, and a helper's test of its seeds on the mac of its box
equal | code/rime | box | close_box open_box | the writer and the reader
equal | code/rime | piece/key | piece seed_id | one call, read at bytes 0 to 31 and at bytes 32 to 95
equal | code/rime | commit | commitment_of opened opened | each form has its own prefix and runs one of these
equal | code/rime | handle | Signer::offer handle handle | each form has its own prefix and accepts one of these
equal | code/rime | token | Signer::commit_token Signer::token token token | each form has its own prefix and runs one of these
equal | code/rime | nonce | Frame::nonce ShapedSigner::nonce Signer::draw Signer::nonce nonce | each form has its own prefix and runs one of these
equal | code/rime | coin | ShapedSigner::bit Signer::accept | each form has its own prefix and runs one of these
equal | code/rime | session | Frame::session_id Signer::session_id session_id | each form has its own prefix and runs one of these
equal | code/rime | offer | ClearSigner::offer Signer::open_offer | each form has its own prefix and runs one of these
equal | code/rime | *ack | ClearSigner::acknowledge Signer::acknowledge | one statement on the gid, and a key has one form
equal | code/rime | pad | padded wrap | one function, on secrets that come from the labels pair and wrap
equal | code/rime | keygen/draw: sig | KeyGen::certify KeyGen::second | coins of a signature, and the input holds the view of the round
equal | code/ogive | link | Keeper::commit open_chain | one link key, which the mate sends and both parties of its pair derive again
equal | code/ogive | keygen/draw: sig | KeyGen::certify KeyGen::second | coins of a signature, and the input holds the view of the round
differs | code/ogive | *dkg/* | | the specification takes key generation from Rime's, which prints these labels
equal | code/ogive | mac | close_box open_box | the writer and the reader
equal | code/ogive | box | close_box open_box | the writer and the reader
equal | code/ogive | piece/key | piece seed_id | one call, read at bytes 0 to 31 and at bytes 32 to 95
differs | code/ogive | *root/key | | as for dkg
differs | code/ogive | *piece/key | | the specification takes Piece from Rime's, which prints the label
equal | code/rime-earned | pair | Shares::derive_pairs Store::pair | one key for a pair in two kinds of key; the input holds gid, which names the kind
equal | code/rime-earned | own | Shares::derive own_key | as for pair
equal | code/rime-earned | held | Shares::held Store::held held | as for pair; the value stays in memory
equal | code/rime-earned | paired | Shares::brief brief | as for held
equal | code/rime-earned | guard | KeyGen::waiting KeyGen::waiting | check values that stay in the memory of a run, one for each of two kinds of key
equal | code/rime-earned | filed | Host::request message_name | one part or two, each with its length; both values stay in the memory of the host
equal | code/rime-earned | *box | close_box open_box | the writer and the reader
equal | code/rime-earned | *mac | close_box open_box | the writer and the reader
equal | code/rime-earned | draw: coin | KeyGen::fourth KeyGen::start | a party draws its coin again to open it
equal | code/rime-earned | mark | KeyGen::mark KeyGen::mark | one mark of a round in two kinds of key; the first parts have different lengths
equal | code/rime-earned | deal | Deal::parcel Receiver::start | the signed digests have the labels parcel and ask
equal | code/rime-earned | keygen/draw: sig | KeyGen::certify KeyGen::second | coins of a signature, and the input holds the view of the round
equal | code/rime-wider | draw | draw draw_on | one label of the proof, and the names and lengths of the inputs part the two forms
equal | code/moulin/lines code/moulin/majority | point | Deal::points Deal::rows deal deal dealt dealt | the two ends of a deal, in forms of which a run takes one, under keys of that run
equal | code/moulin/majority | store tag: mark | Kept::marked Kept::marked_again Keying::stored | the test of a mark and its two writers
equal | code/moulin/majority | store tag: share | Kept::read Kept::write | the reader and the writer of one record
equal | code/moulin/majority | store tag: keys | Keys::read Keys::record | the reader and the writer of one record
equal | code/moulin/lines code/moulin/majority | deal | Deal::points Deal::rows covering covers covers | as for point; lines names its covers of round 2 plain and those of round 4 kept
equal | code/moulin/* | echo: * | * | a tag also covers the view, which is new in each run and round
equal | code/moulin/unaided | stored | Share::read Share::write | the writer and the reader
equal | code/moulin/unaided | load | pad_conversion pad_loading | a round takes one of the two pads, whose input holds the digest of the round
equal | code/moulin/block code/moulin/mpc | sid | Task::sid name | the same step in forms whose tasks differ in their kind or first part
equal | code/moulin/helped code/moulin/majority | pad | Channel::mask Channel::pad | one function, on digests that come from the labels view and rid
equal | code/moulin/majority | sealed seed | Layer::wide_seed Prepare::draw_seeds | the key is drawn under the kind of run, a key generation or a batch
equal | code/moulin/majority | view tag | Layer::close expected | the sender and the receiver
equal | code/moulin/majority | view stream | Chain::open Layer::close | the sender and the receiver
equal | code/moulin/majority | failed stream | Chain::open_failed Prepare::disclose | the sender and the receiver
equal | code/moulin/majority code/moulin/lines | show pad | Packed::summed Packed::summed pad | a round has one padded field, and the input holds the round
equal | code/moulin/majority | record | Share::intact Share::write | the writer and the reader
equal | code/outside-tables | pairs-stored | Pairs::encode Pairs::read | the writer and the reader
equal | code/outside-tables | key | Record::admit Share::macs | the two ends of a MAC
equal | code/moulin/majority-full | certified key file | Report::fingerprint Reported::fingerprint hash_encoded | one value, from three forms of the same bytes
equal | code/moulin/majority-full | cohort | Committee::hash Committee::hash_of | one value, from two forms of the same bytes
equal | code/moulin/majority-full | approval | Participant::approve Participant::open_signing Participant::withdraw approval | one value, stored and looked up
equal | code/moulin/majority-full | point | Deal::points Deal::rows dealing take_packed | the two ends of a deal, in forms of which a run takes one
equal | code/moulin/majority-full | deal | Deal::points Deal::rows dealing take_packed | as for point
equal | code/moulin/majority-full | point: * | dealing take_packed | the sender and the receiver
equal | code/moulin/majority-full | deal: plain | dealing take_packed | the sender and the receiver
equal | code/moulin/majority-full | show pad | padded padded_over_s | a round has one padded field, and the input holds the round
equal | code/moulin/majority-full | sign | Base::signing Coordinator::signing | a party and the coordinator
equal | code/moulin/mpc | prep | add_key_pad pad_openings | the input holds the round, 2 for the key and from 4 for openings
equal | *code/moulin/mpc | draw: ?k | Lattice::commit*Lattice::joint_key | the input holds the number of the vector, 0 for the key and 1 or 2 for its mask
equal | code/graupel/keygen code/moulin/mpc | draw | Coins::check Coins::dither_stream Coins::early ErrorKey::stream | the first part names the step, under three keys and a fourth that one of their streams gives
equal | code/moulin/helped | mask | Short::turn deposit_context | links of a chain, each on the digest before it
equal | code/yardsticks | bls | KeyShare::sign Registry::new Signer::registration Signer::sign verify_pairs | two schemes with keys of their own, and the library sets proofs of possession apart
equal | commonware/core commonware/locked | simplex-lists | members message | the same frame of a vote
equal | commonware/core commonware/scheme | data | Shake48::default data | one function, at once and in pieces
equal | commonware/handshake | listener | dial_end listen_start | the signer and the verifier
equal | commonware/handshake | dialer | dial_end listen_end | the signer and the verifier
equal | commonware/locked | file | file read | the writer and the reader
equal | commonware/locked | front | Side::lead Side::member | the sender and the receiver
prefix | code/nunatak | keygen | keygen-* | the byte of the roles, at most 7, follows the shorter, where each longer one has a hyphen
differs | code/aggregate/digest | mat | extractable-digest | the name of a function, whose label stands in full beside it
differs | code/aggregate/hash | flat-*-round | | printed by its ending
differs | code/aggregate/hash | flat-*-key | | printed by its ending
differs | code/aggregate/verify | ab | | the context of a fixed message in a check of the build
differs | code/nunatak | *sign-* | * | the digit is set at run time
differs | code/nunatak-stateless | */vectors/* | nunatak-stateless | seeds of the test vectors, whose number is set at run time
differs | code/moulin/mpc | e? | | printed as the range e0 to e5
"""


# Reading Rust.

TOKEN = re.compile(
    r'''(?P<skip>\s+|//[^\n]*) | (?P<block>/\*) | (?P<raw>[bc]?r(?P<h>\#*)"(?P<rawtext>.*?)"(?P=h))
      | (?P<str>[bc]?"(?P<text>(?:\\.|[^"\\])*)") | (?P<chr>b?'(?:\\(?:x..|u\{[^}]*\}|.)|[^'\\])')
      | (?P<life>'\w+) | (?P<id>[A-Za-z_]\w*) | (?P<num>\d\w*) | (?P<p>::|->|=>|==|!=|<=|>=|\.\.=?|&&|\|\||.)''',
    re.X | re.S,
)
OPEN, CLOSE = "([{", ")]}"
KEYWORDS = set("if while match for return in loop let else move as mut ref fn impl where use mod const static".split())


def lex(text):
    """The tokens of a file as (kind, text, line), without comments and lifetimes."""
    out, at, line = [], 0, 1
    while at < len(text):
        m = TOKEN.match(text, at)
        end = m.end()
        if m["block"]:
            depth = 1
            while depth:
                mark = re.compile(r"/\*|\*/").search(text, end)
                depth, end = depth + (1 if mark[0] == "/*" else -1), mark.end()
        elif m["raw"] or m["str"]:
            out.append(("str", m["rawtext"] if m["raw"] else m["text"], line))
        elif not (m["skip"] or m["life"]):
            out.append((m.lastgroup, m[0], line))
        line += text.count("\n", at, end)
        at = end
    return out


def brackets(tokens):
    """For each token the bracket that encloses it, and for each bracket its partner."""
    outer, partner, stack = [], {}, []
    for i, (kind, text, _) in enumerate(tokens):
        if kind == "p" and text in CLOSE and stack:
            partner[i] = stack.pop()
            partner[partner[i]] = i
        outer.append(stack[-1] if stack else None)
        if kind == "p" and text in OPEN:
            stack.append(i)
    return outer, partner


def split(tokens, partner, lo, hi, angles=False):
    """The spans between the commas of tokens lo to hi - 1."""
    spans, start, i, depth = [], lo, lo, 0
    while i < hi:
        kind, text, _ = tokens[i]
        if kind == "p" and text in OPEN:
            i = partner[i]
        elif text == "|" and kind == "p" and (i == start or tokens[i - 1][1] == "move"):
            i = next(j for j in range(i + 1, hi) if tokens[j][:2] == ("p", "|"))
        elif kind == "p" and text in "<>" and (angles or depth or tokens[i - 1][1] == "::"):
            depth += 1 if text == "<" else -1
        elif kind == "p" and text == "," and not depth:
            spans.append((start, i))
            start = i + 1
        i += 1
    return spans + [(start, hi)] if start < hi else spans


def may_hold(tokens, partner, lo, hi, want=True):
    """Whether a cfg predicate can take the wanted value outside tests."""
    word = tokens[lo][1]
    if word in ("any", "all", "not") and lo + 1 < hi:
        inner = split(tokens, partner, lo + 2, partner[lo + 1])
        if word == "not":
            return may_hold(tokens, partner, *inner[0], not want)
        join = any if (word == "any") == want else all
        return join(may_hold(tokens, partner, *x, want) for x in inner)
    for_tests = word == "test" or (word == "feature" and tokens[hi - 1][1] in FOR_TESTS)
    return not (for_tests and want)


class File:
    """A source file without its attributes and without the items that only tests build."""

    def __init__(self, crate, path, module):
        self.crate, self.path, self.module, self.modules, self.skipped = crate, path, module, [], []
        tokens = lex(path.read_text())
        _, partner = brackets(tokens)
        self.tokens, i, place, folder = [], 0, None, (None, -1)
        while i < len(tokens):
            j = i + 1 + (i + 1 < len(tokens) and tokens[i + 1][1] == "!")
            if tokens[i][:2] == ("p", "#") and j < len(tokens) and tokens[j][1] == "[":
                words, end = [t[1] for t in tokens[j + 1 : partner[j]]], partner[j]
                if words[0] == "path" or (words[0] == "cfg_attr" and "path" in words and words[4] in crate.features):
                    place = words[words.index("path") + 2]
                if words == ["test"] or (words[0] == "cfg" and not may_hold(tokens, partner, j + 3, end - 1)):
                    if j > i + 1 and not self.tokens:
                        break
                    end += 1
                    while tokens[end][:2] not in (("p", ";"), ("p", "{"), ("p", ","), ("p", "}")):
                        end = partner[end] + 1 if tokens[end][0] == "p" and tokens[end][1] in "([" else end + 1
                    if tokens[end - 2][:2] == ("id", "mod"):
                        self.skipped += [tokens[end - 1][1]] + [t[1] for t in tokens[i:end] if t[0] == "str"] + [place or ""]
                    end = partner[end] if tokens[end][1] == "{" else end - (tokens[end][1] == "}")
                i = end + 1
                continue
            if tokens[i][:2] == ("id", "mod") and tokens[i + 2][1] == "{" and place:
                # The path of an inline module names the folder of the modules inside it.
                folder, place = (folder[0] + "/" + place if i < folder[1] else place, partner[i + 2]), None
            if tokens[i][:2] == ("id", "parts") and [t[1] for t in tokens[i + 1 : i + 3]] == ["!", "("]:
                # This macro declares one module for each name.
                self.modules += [(t[1], None) for t in tokens[i + 3 : partner[i + 2]]]
            if tokens[i][:2] == ("id", "mod") and tokens[i + 2][1] == ";":
                if i < folder[1]:
                    place = "%s/%s" % (folder[0], place or tokens[i + 1][1] + ".rs")
                self.modules.append((tokens[i + 1][1], place))
                place = None
            self.tokens.append(tokens[i])
            i += 1
        self.outer, self.partner = brackets(self.tokens)
        self.imports, self.functions = {}, []

    def text(self, i):
        if not -4 < i < len(self.tokens) + 4:
            raise SyntaxError("cannot read %s" % self.path)
        return self.tokens[i][1] if 0 <= i < len(self.tokens) and self.tokens[i][0] != "str" else '"'

    def split(self, lo, hi, angles=False):
        return split(self.tokens, self.partner, lo, hi, angles)

    def where(self, i):
        return "%s:%d" % (os.path.relpath(self.path.resolve(), self.crate.top), self.tokens[i][2])

    def function_at(self, i):
        inside = [f for f in self.functions if f.body and f.body[0] < i < f.body[1]]
        return max(inside, key=lambda f: f.body[0]) if inside else None

    def head(self, lo, hi, owner):
        """The type that a span of tokens names, seen through references and plain wrappers."""
        for i in range(lo, hi):
            text = self.text(i)
            if text[:1].isupper() and text not in WRAPPERS and self.text(i + 1) != "::":
                return owner if text == "Self" else text
        return None

    def read_use(self, lo, hi, path):
        for a, b in self.split(lo, hi):
            words = []
            for i in range(a, b):
                if self.text(i) == "{":
                    self.read_use(i + 1, self.partner[i], path + words)
                    break
                if self.tokens[i][0] == "id":
                    words.append(self.text(i))
            else:
                if len(words) > 2 and words[-2] == "as":
                    self.imports[words[-1]] = path + words[:-2]
                elif words == ["self"]:
                    self.imports[path[-1]] = path
                elif words:
                    self.imports[words[-1]] = path + words

    def read_items(self):
        owners, modules = [], []
        for i, (kind, text, _) in enumerate(self.tokens):
            if kind != "id":
                continue
            after = self.text(i + 1)
            item = i == 0 or self.text(i - 1) in ("}", ";", "{", "pub", ")", "unsafe")
            if text == "use" and item:
                self.read_use(i + 1, next(j for j in range(i, len(self.tokens)) if self.text(j) == ";"), [])
            elif text == "mod" and self.text(i + 2) == "{":
                modules.append((i, self.partner[i + 2], after))
            elif text in ("impl", "trait", "struct") and item:
                j, depth, name = i + 1, 0, None
                while self.text(j) not in ("{", ";", "where") and not (text == "struct" and self.text(j) == "("):
                    depth += (self.text(j) == "<") - (self.text(j) == ">")
                    if depth == 0 and self.tokens[j][0] == "id" and not (text != "impl" and name):
                        name = self.text(j)
                    j += 1
                while self.text(j) not in ("{", ";", "("):
                    j += 1
                if text == "struct" and self.text(j) != ";":
                    for n, (a, b) in enumerate(self.split(j + 1, self.partner[j], True)):
                        colon = next((k for k in range(a, b) if self.text(k) == ":"), None)
                        field = self.text(colon - 1) if colon else str(n)
                        self.crate.fields[name, field] = self.head(colon or a, b, name)
                elif self.text(j) == "{":
                    owners.append((j, self.partner[j], name))
            elif text in ("const", "static") and item and self.text(i + 2) == ":":
                j = i + 3
                while self.text(j) not in ("=", ";"):
                    j = self.partner[j] + 1 if self.text(j) in ("(", "[") else j + 1
                j += 1 + (self.text(j + 1) in "*&")
                string = j < len(self.tokens) and self.tokens[j][0] == "str" and self.text(j + 1) == ";"
                inline = [m[2] for m in modules if m[0] < i < m[1]]
                owner = next((o[2] for o in reversed(owners) if o[0] == self.outer[i]), None)
                item = Item(self, after, owner, inline, at=j if string else None)
                item.body = (j - 1, next(k for k in range(j, len(self.tokens)) if self.text(k) == ";"))
                if self.tokens[j][0] == "num" and self.text(j + 1) == ";":
                    item.number = self.text(i + 3), int(self.text(j).replace("_", ""), 0), self.where(j)
                self.crate.constants.setdefault(after, []).append(item)
            elif text == "fn" and self.tokens[i + 1][0] == "id":
                j, depth = i + 2, 0
                while depth or self.text(j) != "(":
                    depth += (self.text(j) == "<") - (self.text(j) == ">")
                    j += 1
                owner = next((o[2] for o in reversed(owners) if o[0] < i < o[1]), None)
                f = Item(self, after, owner, [m[2] for m in modules if m[0] < i < m[1]])
                for a, b in self.split(j + 1, self.partner[j], True):
                    colon = next((k for k in range(a, b) if self.text(k) == ":"), b)
                    if self.text(colon - 1) == "self":
                        f.method = True
                    else:
                        if self.text(a) == "(":
                            f.tuples[len(f.params)] = [self.text(y - 1) for _, y in self.split(a + 1, colon - 1)]
                        f.params.append(self.text(colon - 1))
                        f.types[self.text(colon - 1)] = self.head(colon, b, owner)
                j = k = self.partner[j] + 1
                while self.text(k) not in ("{", ";"):
                    k = self.partner[k] + 1 if self.text(k) in ("(", "[") else k + 1
                f.result = self.head(j, k, owner)
                f.body = (k, self.partner[k]) if self.text(k) == "{" else None
                self.functions.append(f)
                self.crate.functions.setdefault(after, []).append(f)


class Item:
    """A function, or a constant with the token of its string if it is one."""

    def __init__(self, file, name, owner, inline, at=None):
        self.file, self.name, self.owner, self.at = file, name, owner, at
        self.modules, self.tuples = {file.module, *inline}, {}
        self.params, self.types, self.method, self.result, self.body, self.number = [], {}, False, None, None, None

    def __repr__(self):
        return (self.owner + "::" if self.owner else "") + self.name


class Crate:
    """The library of one Cargo.toml, read from its root module."""

    def __init__(self, top, manifest):
        self.top, self.folder = top, str(manifest.parent.relative_to(top))
        self.toml = tomllib.loads(manifest.read_text())
        build = manifest.parent / "build.rs"
        set_by_build = re.findall(r'rustc-cfg=feature=\\"([\w-]+)', build.read_text()) if build.exists() else []
        self.features = self.toml.get("features", {}).get("default", []) + set_by_build
        self.fields, self.constants, self.functions, self.files = {}, {}, {}, []
        self.uses, self.below, self.for_tests = {}, [], set()
        root = manifest.parent / self.toml.get("lib", {}).get("path", "src/lib.rs")
        self.source = str(root.resolve().parent.parent.relative_to(top.resolve()))
        todo = [(root, "crate")] if root.exists() else []
        while todo:
            path, module = todo.pop()
            file = File(self, path, module)
            self.files.append(file)
            home = path.parent if path.name in ("lib.rs", "mod.rs") else path.with_suffix("")
            for name in filter(None, file.skipped):
                for p in (home / (name + ".rs"), home / name, path.parent / name):
                    self.for_tests |= {x.resolve() for x in [p, *p.with_suffix("").rglob("*.rs")]}
            for name, place in file.modules:
                tries = [path.parent / place] if place else [home / (name + ".rs"), home / name / "mod.rs"]
                todo += [(p, name) for p in tries if p.exists()][:1]
        for file in self.files:
            file.read_items()
        # Every string of the folder, tests included: a specification may print a label that only tests use.
        paths = [p for p in manifest.parent.rglob("*.rs") if "target" not in p.parts]
        self.strings = {t[1] for p in paths for t in lex(p.read_text()) if t[0] == "str"}


def read_crates(top):
    crates, shared = {}, {}
    for space in ("code", "commonware"):
        for manifest in sorted((top / space).rglob("Cargo.toml")):
            toml = tomllib.loads(manifest.read_text())
            if "target" in manifest.parts or str(manifest.relative_to(top)).startswith(PLAYS):
                continue
            if "package" in toml:
                crate = Crate(top, manifest)
                crates[crate.folder] = crate
            else:
                shared[space] = toml["workspace"].get("dependencies", {})
    for crate in crates.values():
        tables = [crate.toml] + list(crate.toml.get("target", {}).values())
        for name, entry in ((n, e) for t in tables for n, e in t.get("dependencies", {}).items()):
            space, home = crate.folder.split("/")[0], crate.folder
            if isinstance(entry, dict) and entry.get("workspace"):
                entry, home = shared.get(space, {}).get(name, {}), space
            if isinstance(entry, dict) and "path" in entry and name != "fastp":  # note 000002's crate hashes nothing
                crate.uses[name.replace("-", "_")] = crates[os.path.normpath(home + "/" + entry["path"])]
    for crate in crates.values():
        todo = list(crate.uses.values())
        while todo:
            other = todo.pop(0)
            if other not in crate.below:
                crate.below.append(other)
                todo += other.uses.values()
    for crate in crates.values():
        crate.above = [c for c in crates.values() if crate in c.below]
    return crates


# Following a string to the hash or signature that takes it.


def pick(table, name, file, path, depth=0):
    """The items of this name that a path in this file can mean."""
    path = [w for w in path if w != "self"]
    own = [x for x in getattr(file.crate, table).get(name, []) if x.file is file and x.owner is None]
    if own and not path:
        return own
    if not path or path[0] not in ("crate", "super"):
        first = path[0] if path else name
        if first in file.imports:
            whole = file.imports[first]
            path, name = (whole + path[1:], name) if path else (whole[:-1], whole[-1])
    crate = file.crate
    named = crate.uses.get(path[0]) if path else None
    order = [named] + named.below if named else [crate] + crate.below
    owned = bool(path) and path[-1][:1].isupper()
    found = [x for c in order for x in getattr(c, table).get(name, []) if owned == (x.owner is not None)]
    module = path[-1] if path and path[-1] not in ("crate", "super") and not (named and len(path) == 1) else None
    near = [x for x in found if module in x.modules and x.file.crate is order[0]]
    for other in order[0].files if not near and depth < 4 else []:
        if other.module == module and name in other.imports and other is not file:
            return pick(table, name, other, [], depth + 1)
    near = near or [x for x in found if module in x.modules] or found
    if path[:1] == ["super"] or not path:
        near = [x for x in near if x.file.path.with_suffix("") in file.path.parents] or near
    return [x for c in order for x in near if x.file.crate is c and c is near[0].file.crate]


def type_of(file, function, end, depth=0):
    """The type of the expression that ends at token end, as far as the signatures show it."""
    text = file.text(end)
    if depth > 12 or end < 0:
        return None
    if text == "?":
        return type_of(file, function, end - 1, depth + 1)
    if text == "]":
        return type_of(file, function, file.partner[end] - 1, depth + 1)
    if text == "}" and file.text(file.partner[end] - 1)[:1].isupper():
        return file.head(file.partner[end] - 1, file.partner[end], function.owner)
    if text == ")":
        name = called(file, file.partner[end])
        if name is None:
            return type_of(file, function, end - 1, depth + 1)
        if file.text(name) in SAME and file.text(name - 1) == ".":
            return type_of(file, function, name - 2, depth + 1)
        if file.text(name - 1) == "::" and file.text(name - 2) in WRAPPERS | {"Some", "Ok"}:
            return type_of(file, function, end - 1, depth + 1)
        found = callees(file, function, name, None, depth + 1)
        if found and len({f.result for f in found}) == 1:
            return found[0].result
        return file.text(name - 2) if file.text(name - 1) == "::" and file.text(name - 2)[:1].isupper() else None
    if file.text(end - 1) == ".":
        owner = type_of(file, function, end - 2, depth + 1)
        kinds = [c.fields[owner, text] for c in [file.crate] + file.crate.below if (owner, text) in c.fields]
        return kinds[0] if kinds else None
    if text == "self":
        return function.owner
    for i in range(end - 1, function.body[0], -1):
        if file.text(i) == text and "let" in (file.text(i - 1), file.text(i - 2)) and file.text(i + 1) in ":=":
            ends = (j for j in range(i, function.body[1] + 1) if file.outer[j] == file.outer[i])
            stop = next((j for j in ends if file.text(j) == ";"), function.body[1])
            if file.text(i + 1) == ":":
                return file.head(i + 2, next(j for j in range(i, stop + 1) if file.text(j) in ("=", ";")), function.owner)
            return type_of(file, function, stop - 1, depth + 1)
    return function.types.get(text)


def called(file, bracket):
    """The token that names the call or macro whose arguments open at this bracket."""
    i = bracket - 1
    if file.text(i) == ">":
        depth, stop = 1, i - 40
        while depth and i > stop:
            i -= 1
            depth += (file.text(i) == ">") - (file.text(i) == "<")
        if depth or file.text(i - 1) != "::":
            return None
        i -= 2
    if file.text(i) == "!":
        i -= 1
    elif file.text(bracket) != "(":
        return None
    return i if i >= 0 and file.tokens[i][0] == "id" and file.text(i) not in KEYWORDS else None


def callees(file, function, name, count, depth=0):
    """The functions that the call named at this token can mean. A call of count arguments fits the same count."""
    text, crates = file.text(name), [file.crate] + file.crate.below
    if file.text(name - 1) == ".":
        found = [f for c in crates for f in c.functions.get(text, []) if f.method]
        found = [f for f in found if count in (None, len(f.params))]
        owner = type_of(file, function, name - 2, depth)
        if owner:
            known = any(owner == f.owner for c in crates for fs in c.functions.values() for f in fs)
            exact = [f for f in found if f.owner == owner]
            if exact or (known and text in RAW):
                return exact
        return [] if text in RAW | LISTS else [f for f in found if f.file.crate is file.crate] or found
    path = path_to(file, name)
    if path and path[-1][:1].isupper():
        owner = function.owner if path[-1] == "Self" else file.imports.get(path[-1], path)[-1]
        found = [f for c in crates for f in c.functions.get(text, []) if f.owner == owner]
        found = [f for f in found if f.file.crate is found[0].file.crate]
        return [f for f in found if f.file is file] or found
    return [f for f in pick("functions", text, file, path) if count in (None, len(f.params))]


def path_to(file, i):
    path = []
    while file.text(i - 1) == "::" and file.tokens[i - 2][0] == "id":
        path, i = [file.text(i - 2)] + path, i - 2
    return path


def strings_in(file, lo, hi, depth=0):
    """The strings that tokens lo to hi - 1 hold or name, as (token, text), apart from messages."""
    out = []
    for i in range(lo, hi):
        name = called(file, file.outer[i]) if file.outer[i] is not None else None
        if name is not None and file.text(name) in MESSAGES - {"format"}:
            continue
        if file.tokens[i][0] == "str":
            out.append((i, file.tokens[i][1].split("{")[0]))
        elif file.text(i).isupper() and file.text(i - 1) != "." and file.tokens[i][0] == "id":
            found = pick("constants", file.text(i), file, path_to(file, i))
            out += [(i, c.file.tokens[c.at][1]) for c in found if c.at]
            for c in (c for c in found if not c.at and depth < 4):
                calls = (called(c.file, j) for j in range(*c.body) if c.file.text(j) == "(")
                if all(name is None or c.file.text(name) == "cfg" for name in calls):
                    out += [(i, text) for _, text in strings_in(c.file, *c.body, depth + 1)]
    return [x for x in out if x[1]]


def around(function, place, giver):
    """The fixed texts that a joining function puts around an argument, with a hole where the argument stands."""
    file, fronts, backs = function.file, [], []
    for g in (g for g in file.functions if repr(g) == giver):
        word = function.params[place] if g is function else None
        first = next((i for i in range(*g.body) if file.text(i) == word), g.body[1])
        for i, text in strings_in(file, *g.body):
            (fronts if i < first else backs).append(text)
    return [a + HOLE + b for a in fronts or [""] for b in backs or [""]]


def whole(stem, text):
    return stem.replace(HOLE, text) if HOLE in stem else stem + text


ARGUMENT, HOLE = "\0", "\1"  # a label that the caller gives, and the place of the string in a fixed text
End = collections.namedtuple("End", "kind stem path trail")
BARE = ("raw", "loose")  # bytes with no frame, in a hash or in a buffer that was not followed to one


class Flow:
    """Follows a value through calls, bindings, fields and results. An End names how the value is framed (kind), the
    fixed text around it (stem), the functions on the way (path) and the tokens at which it moved (trail)."""

    def __init__(self):
        self.known, self.open = {}, set()

    def once(self, key, work):
        if key in self.open:
            return []
        if key not in self.known:
            self.open.add(key)
            self.known[key] = list(dict.fromkeys(work()))
            self.open.discard(key)
        return self.known[key]

    def name(self, file, function, word, start, state, element=None):
        """The ends of each use of a local name after token start."""
        def work():
            out = []
            for i in range(start, function.body[1]):
                if file.text(i) == word and file.text(i - 1) not in (".", "::") and file.text(i + 1) not in ("::", "!"):
                    if file.text(i + 1) != ":" or file.text(i - 1) not in "{,":
                        out += self.step(file, function, i, i, state, element)
            return out
        return self.once((id(function), word, start, state, element), work)

    def field(self, crate, owner, word, state):
        def work():
            out, family = [], [crate] + crate.above
            alone = {k[0] for c in family for d in [c] + c.below for k in d.fields if k[1] == word} == {owner}
            for file in (f for c in family for f in c.files):
                for i, token in enumerate(file.tokens):
                    if token[1] == word and file.text(i - 1) == "." and file.text(i + 1) not in ("(", "="):
                        function = file.function_at(i)
                        if function and type_of(file, function, i - 2) in (owner, None if alone else owner):
                            lo = i - 2
                            while file.text(lo - 1) == "." or file.text(lo) in ")]":
                                lo = file.partner[lo] - 1 if file.text(lo) in ")]" else lo - 2
                            out += self.step(file, function, lo, i, state)
            return out
        return self.once((crate.folder, owner, word, state), work)

    def result(self, function, state, element=None):
        """The ends of what the calls of this function return."""
        def work():
            out, crate = [], function.file.crate
            for file in (f for c in [crate] + crate.above for f in c.files):
                for i, token in enumerate(file.tokens):
                    if token[1] == function.name and file.text(i + 1) == "(" and file.text(i - 1) != "fn":
                        caller = file.function_at(i)
                        count = len(file.split(i + 2, file.partner[i + 1]))
                        if caller and callees(file, caller, i, count) == [function]:
                            out += self.step(file, caller, start_of(file, i), file.partner[i + 1], state, element)
            return out
        return self.once((id(function), "result", state, element), work)

    def enter(self, file, function, name, place, lo, hi, state, element=None):
        """The ends of a value that is argument number place of the call named at token name."""
        text, close = file.text(name), file.partner[file.outer[lo]]
        count = len(file.split(file.outer[lo] + 1, close))
        listed, sized, stem = state
        here, out = ((id(file), file, function, lo),), []
        if text == "push" and file.text(name - 1) == "." and file.text(name - 3) != ".":
            return self.name(file, function, file.text(name - 2), close, (True, False, stem))
        for i in range(function.body[0], name if file.text(name - 1) not in (".", "::") else 0):
            if file.text(i) == text and file.text(i + 1) == "=" and file.text(i + 2) in ("|", "move"):
                bar = i + 2 + (file.text(i + 2) == "move")
                names = file.split(bar + 1, next(j for j in range(bar + 1, name) if file.text(j) == "|"), True)
                ends = self.name(file, function, file.text(names[place][0]), bar + 2, state) if place < len(names) else []
                return [e._replace(trail=here + e.trail) for e in ends]
        found = callees(file, function, name, count) if (text, count) != ("absorb", 1) else []
        found = [f for f in found if repr(f) != "Xof::with"]
        found = [f for f in found if f.params[place : place + 1] and f.params[place] in NAMES] or found
        word = next((i for i in range(lo, hi + 1) if file.tokens[i][0] == "id"), None)
        sized = sized or (word is not None and not listed and has_length(file, function, word))
        for f in found:
            at = place - (f.method and file.text(name - 1) != ".")
            join = JOINS.get((f.file.crate.source, repr(f), at))
            if join:
                for fixed in around(f, at, join[1]):
                    fixed = fixed.replace(HOLE, stem if HOLE in stem else stem + HOLE)
                    if join[0]:
                        out.append(End(join[0], fixed, (f,), here))
                    else:
                        out += self.step(file, function, start_of(file, name), close, (False, False, fixed))
            elif (f.name, at) in SINKS:
                out.append(End(SINKS[f.name, at], stem, (f,), here))
            elif 0 <= at < len(f.params) and f.params[at] in CONTEXTS and SIGNS.search(f.name) and not listed:
                out.append(End("context", stem, (f,), here))
            elif 0 <= at < len(f.params) and f.body:
                names = f.tuples.get(at, [])
                param = names[element] if element is not None and element < len(names) else f.params[at]
                inner = self.name(f.file, f, param, f.body[0], (listed, sized, ""), None if names else element)
                for e in inner:
                    out.append(End(e.kind, e.stem + stem, (f,) + e.path, here + e.trail))
                if not inner and text in RAW:
                    found = []
        if out or found:
            return out
        if SIGNS.search(text) and not listed:
            return [End("context", stem, (text,), here)]
        if text not in RAW or element is not None:
            return []
        if sized:
            return [End("part", stem, (), here)]
        if text == "copy_from_slice" and zeroed(file, function, start_of(file, name)):
            return [End("padded", stem, (), here)]
        closer = close + 2 if file.text(close + 1) == "." else None
        closer = called(file, file.outer[close]) if file.text(close + 1) == ")" else closer
        if closer is not None and re.match("finish|digest|finalize", file.text(closer)):
            return [End("last", stem, (), here)]
        if text in BUILDS:
            first = start_of(file, name)
            if file.text(name - 1) != ".":
                return [End(self.built(file, function, first, close), stem, (), here)]
            if file.text(first) != "self" and file.text(first) not in function.params:
                return [End(self.built(file, function, first, close, True), stem, (), here)]
        return [End("raw", stem, (), here)]

    def built(self, file, function, lo, hi, named=False):
        """How the bytes of a buffer end: raw if the buffer reaches a hash or a signature, and else loose. The buffer
        is the value of tokens lo to hi, or the local name at token lo in its uses after token hi."""
        state = (False, False, "")
        ends = self.name(file, function, file.text(lo), hi, state) if named else self.step(file, function, lo, hi, state)
        return "raw" if any(e.kind != "loose" for e in ends) else "loose"

    def step(self, file, function, lo, hi, state, element=None):
        """The ends of a value that tokens lo to hi hold. A tuple holds it at the place element."""
        listed, sized, stem = state
        while True:
            if file.text(hi + 1) == "?":
                hi += 1
            elif file.text(hi + 1) == "[":
                if file.text(lo - 1) == "=" and file.text(lo - 2) == "]" and ".." not in file.text(hi + 2):
                    kind = "padded" if zeroed(file, function, file.partner[lo - 2] - 1) else "raw"
                    return [End(kind, stem, (), ((id(file), file, function, lo),))]
                listed = listed and any(".." in file.text(i) for i in range(hi, file.partner[hi + 1]))
                hi = file.partner[hi + 1]
            elif file.text(hi + 1) == "." and file.tokens[hi + 2][0] == "num":
                if element is not None and str(element) != file.text(hi + 2):
                    return []
                hi, element = hi + 2, None
            elif file.text(hi + 1) == "." and file.text(hi + 3) in ("(", "::"):
                word = file.text(hi + 2)
                bracket = next(j for j in range(hi + 3, hi + 40) if file.text(j) == "(")
                if word in EACH and file.text(bracket + 1) == "|":
                    bar = next(j for j in range(bracket + 2, file.partner[bracket]) if file.text(j) == "|")
                    last = [j for j in range(bracket + 2, bar) if file.tokens[j][0] == "id"]
                    return self.name(file, function, file.text(last[-1]), bar, (False, sized, stem)) if last else []
                if word == "concat" and listed:
                    kind = "part" if sized else self.built(file, function, lo, file.partner[bracket])
                    return [End(kind, stem, (), ((id(file), file, function, lo),))]
                if word not in SAME:
                    return []
                if word == "to_vec" and file.text(lo - 1) == "=" and file.text(lo - 3) == "mut":
                    kind = self.built(file, function, lo - 2, file.partner[bracket], True)
                    return [End(kind, stem, (), ((id(file), file, function, lo),))]
                hi = file.partner[bracket]
            else:
                break
        while file.text(lo - 1) in ("&", "&&", "*", "mut") or file.text(lo - 1) == "::":
            lo -= 1 + (file.text(lo - 1) == "::")
        outer, before, after = file.outer[lo], file.text(lo - 1), file.text(hi + 1)
        if outer is None or before in ("==", "!=", "..", "+", "-", "<", ">") or after in ("==", "!=", "=>", "=", "|"):
            return []
        state, close = (listed, sized, stem), file.partner[outer]
        if before == "in" and "for" in (file.text(lo - 3), file.text(lo - 4)):
            return self.name(file, function, file.text(lo - 2), hi, (False, sized, stem))
        if before == "return":
            return self.result(function, state, element)
        if before == "=":
            return self.bind(file, function, lo - 1, hi, state, element)
        if file.text(outer) in "([":
            spans = file.split(outer + 1, close)
            place = next((n for n, (a, b) in enumerate(spans) if a <= lo < b), None)
            if place is None or spans[place] != (lo, hi + 1):
                return []
            name = called(file, outer)
            if name is not None and file.text(name) in MESSAGES:
                return []
            if name is not None and file.text(outer) == "(":
                if file.text(name) in AROUND or file.text(name - 2) in WRAPPERS:
                    return self.step(file, function, start_of(file, name), close, state, element)
                return self.enter(file, function, name, place, lo, hi, state, element)
            if file.text(outer) == "(":
                return self.step(file, function, outer, close, state, place if len(spans) > 1 else element)
            if name is None and (file.tokens[outer - 1][0] == "id" or file.text(outer - 1) in ")]"):
                if file.text(outer - 1) not in KEYWORDS:
                    return []
            if element is not None or listed:
                return self.step(file, function, name or outer, close, state, element)
            word = next((file.text(i) for i in range(lo, hi + 1) if file.tokens[i][0] == "id"), None)
            sized = sized or any(
                file.text(i) == word and (file.text(i + 2) == "len" or "len" in file.text(i - 2))
                for i in range(outer, lo)
            )
            front = strings_in(file, *spans[place - 1]) if place else []
            ends = self.step(file, function, name or outer, close, (True, sized, stem))
            if place == 1 and file.tokens[outer + 1][:2] in (("str", ""), ("str", "KMAC")):
                ends = [e._replace(kind="kmac" if front else "cshake") for e in ends]
            elif place == 0 and len(spans) > 1 and strings_in(file, *spans[1]) and spans[1][1] - spans[1][0] == 1:
                ends = [e._replace(kind="front") if e.kind in BARE else e for e in ends]
            elif place == 1 and (front or file.text(outer + 1) in function.params):
                fixed = front[0][1] if front else ARGUMENT
                ends = [e._replace(stem=fixed + e.stem) if e.kind in BARE else e for e in ends]
            return [e._replace(trail=((id(file), file, function, lo),) + e.trail) for e in ends]
        literal = file.text(outer - 1)[:1].isupper() and file.text(outer - 2) not in ("match", "if", "impl", "for")
        if literal and after in ",}" and (before == ":" or (lo == hi and before in "{,")):
            owner = file.head(outer - 1, outer, function.owner)
            return self.field(file.crate, owner, file.text(lo - 2 if before == ":" else lo), state)
        if (before == "=>" and after in ",}") or (after == "}" and before in "{;}"):
            if outer == function.body[0]:
                return self.result(function, state, element)
            lo, hi = outer, close
            while file.text(hi + 1) == "else":
                hi = file.partner[next(j for j in range(hi, function.body[1]) if file.text(j) == "{")]
            while file.text(lo - 1) not in ("=", "=>", "(", "[", "{", ",", ";", "return", "&"):
                if file.text(lo - 1) == "}" and file.text(lo) != "else":
                    break
                lo = file.partner[lo - 1] if file.text(lo - 1) in CLOSE else lo - 1
            return self.step(file, function, lo, hi, state, element)
        return []

    def bind(self, file, function, equals, hi, state, element):
        """The ends of a value that is assigned at the token equals."""
        i = equals - 1
        if equals == function.body[0]:
            return []
        while file.text(i) not in ("let", ";", "{", "}"):
            i = file.partner[i] - 1 if file.text(i) in (")", "]") else i - 1
        if file.text(i) != "let":
            if file.text(equals - 2) == ".":
                return self.field(file.crate, type_of(file, function, equals - 3), file.text(equals - 1), state)
            return self.name(file, function, file.text(equals - 1), hi, state) if i == equals - 2 else []
        i += 1
        if file.text(i) in AROUND:
            i += 2
        if file.text(i) == "(" and element is not None:
            spans = file.split(i + 1, file.partner[i])
            i, element = spans[element][0] if element < len(spans) else None, None
        elif file.text(i) in "([":
            return []
        return self.name(file, function, file.text(i + (file.text(i) == "mut")), hi, state, element) if i else []


def start_of(file, name):
    """The first token of the expression whose last call is named at this token."""
    while file.text(name - 1) in (".", "::"):
        name -= 2
        while file.text(name) in (")", "]", "?"):
            name = name - 1 if file.text(name) == "?" else file.partner[name] - 1
    return name


def has_length(file, function, word):
    """Whether the function also writes the length of the value that the name at token word holds."""

    def written(i):
        outer = file.outer[i]
        while file.text(outer) in "([":
            name = called(file, outer)
            if name is None and file.text(outer) == "[" and file.text(outer - 1) not in "(&,":
                return False
            if name is not None and (file.text(name) in RAW or LENGTHS.search(file.text(name))):
                return True
            outer = file.outer[outer]
        return False

    indexed = file.text(word + 1) == "[" and ".." not in file.text(word + 2)
    for i in range(*function.body):
        end = file.partner[i + 1] if indexed and file.text(i + 1) == "[" else i
        if file.text(i) == file.text(word) and file.text(end + 2) == "len" and indexed == (end > i):
            lo, hi = statement(file, function, i)
            bound = file.text(lo + 1) if file.text(lo) == "let" else None
            if written(i) or any(file.text(j) == bound and written(j) for j in range(hi, function.body[1])):
                return True
    return False


def zeroed(file, function, at):
    """Whether the name at this token is a buffer of fixed size that starts as zeros."""
    return any(
        file.text(i) == file.text(at) and file.text(i + 1) == "=" and re.match("0", file.text(j + 1))
        for i in range(function.body[0], at)
        for j in (i + 2, i + 4)
        if file.text(j) == "["
    )


Use = collections.namedtuple("Use", "crate text short kind parent function where path home name", defaults=[""])
SPACE = re.compile(r"[a-z][a-z0-9-]*/")


def uses_of(crates):
    """Every place at which a fixed string reaches a hash or a signature."""
    flow, found, at, named = Flow(), [], {}, set()
    crates = {k: c for k, c in crates.items() if k not in NO_PROTOCOL}
    # A constant that is computed from a label stands for the label wherever it is named.
    derived = {}
    for c in (c for crate in crates.values() for cs in crate.constants.values() for c in cs if not c.at):
        for i, text in strings_in(c.file, *c.body):
            ends = flow.step(c.file, c, i, i, (False, False, ""))
            derived.setdefault(c, []).extend([(text, ends)] if ends else [])
    for crate in crates.values():
        for file in crate.files:
            for function in (f for f in file.functions if f.body):
                gives = any((k[0], v[1]) == (crate.source, repr(function)) for k, v in JOINS.items())
                for i, text in strings_in(file, *function.body):
                    named.add((crate.folder, text))
                    if file.function_at(i) is function and text != "KMAC" and not gives:
                        ends = flow.step(file, function, i, i, (False, False, ""))
                        found.append((file, function, i, text, ends))
                        at[id(file), i] = [(whole(e.stem, text), e.kind) for e in ends if heads(e, text)]
                for i in (i for i in range(*function.body) if file.text(i).isupper()):
                    for c in pick("constants", file.text(i), file, path_to(file, i)):
                        for text, ends in derived.get(c, []):
                            named.add((crate.folder, text))
                            found.append((file, function, i, text, ends))
    out, given = [], collections.defaultdict(set)
    for _, _, _, text, ends in found:
        for e in ends:
            for f in e.path if heads(e, text) else ():
                given[f].add(text)
    for file, function, i, text, ends in found:
        for e in (e for e in ends if e.kind != "front"):
            for front in given[function] if ARGUMENT in e.stem else [""]:
                stem = e.stem.replace(ARGUMENT, front)
                before, full = stem.split(HOLE)[0], whole(stem, text)
                if e.kind == "loose" and not (SPACE.match(full) or VERSION.fullmatch(full)):
                    continue
                short = full[len(before) :] if before[-1:] == "/" else shorten(full)
                parent = parent_of(e, at, function, i, heads(e, text))
                homes = [c.file.crate for c in pick("constants", file.text(i), file, path_to(file, i))] + [file.crate]
                kind = "raw" if e.kind == "loose" else e.kind
                where = file.where(i)
                out.append(Use(file.crate, full, short, kind, parent, function, where, e.path, homes[0], file.text(i)))
    known = {(u.crate, u.text) for u in out}
    for file, function, i, text, ends in found:
        looks = SPACE.match(text) or (file.text(i).isupper() and VERSION.fullmatch(text))
        if looks and text[-1] != "/" and not ends and (file.crate, text) not in known:
            out.append(Use(file.crate, text, shorten(text), "unknown", "", function, file.where(i), (), file.crate))
    for crate in crates.values():
        for c in (c for cs in crate.constants.values() for c in cs if c.at):
            text = c.file.tokens[c.at][1]
            if SPACE.match(text) and not any((x.folder, text) in named for x in [crate] + crate.above):
                out.append(Use(crate, text, shorten(text), "unknown", "", c, c.file.where(c.at), (), crate))
        for (source, macro), (kind, giver) in MACROS.items():
            for file in crate.files if crate.source == source else []:
                fronts = [s for f in file.functions if repr(f) == giver for _, s in strings_in(file, *f.body)]
                for i, token in enumerate(file.tokens):
                    name = called(file, file.outer[i]) if token[0] == "str" and file.outer[i] else None
                    if name and file.text(name) == macro:
                        text, where = token[1], file.where(i)
                        out += [Use(crate, s + text, text, kind, "", file.text(i - 2), where, (), crate) for s in fronts]
    # A crate that is built from the source of another repeats its uses, apart from the constants that it replaces.
    first = {(u.where, u.text) for u in out if u.crate.source == u.crate.folder}
    return [u for u in dict.fromkeys(out) if u.crate.source == u.crate.folder or (u.where, u.text) not in first]


def shorten(text):
    """A label without the name of its design."""
    return re.sub(r"^[a-z][a-z0-9-]*/(\d+/)?", "", text)


def heads(end, text):
    """Whether a string names a function by itself, and is no purpose under another label."""
    return end.kind in ("cshake", "kmac", "context") or bool(end.stem.strip(HOLE) or SPACE.match(text))


def parent_of(end, at, site, source, head):
    """The label under which a string is read: the nearest one in a statement on the way, or in its function. A string
    that names a function has a parent only if a function that it is handed to starts cSHAKE or KMAC on another."""
    for wide in (False, True) if end.kind not in ("cshake", "kmac", "context") else ():
        for key, file, function, i in reversed(end.trail):
            lo, hi = function.body if wide else statement(file, function, i)
            apart = [j for j, _ in strings_in(file, lo, hi) if j != source and not beside(file, site.file, j, source)]
            near = [x for j in apart for x in at.get((key, j), [])]
            near = [text for text, kind in near if not head or (function is not site and kind in ("cshake", "kmac"))]
            if near:
                return min(near)
    return ""


def beside(file, home, i, source):
    """Whether token i stands in one tuple with the string at token source of the file home."""
    outer = file.outer[i]
    return file is home and outer == file.outer[source] and file.text(outer) == "(" and called(file, outer) is None


def statement(file, function, i):
    while file.outer[i] is not None and file.text(file.outer[i]) != "{":
        i = file.outer[i]
    lo = hi = i
    while file.text(lo - 1) not in ("{", ";", "}", "=>"):
        lo = file.partner[lo - 1] if file.text(lo - 1) in ")]" else lo - 1
    while file.text(hi) not in (";", "}", "{"):
        hi = file.partner[hi] + 1 if file.text(hi) in "([" else hi + 1
    return lo, hi


# The checks.

Hit = collections.namedtuple("Hit", "kind crate label functions places text")
CHECKS = re.compile("verif|signed|false_vouch")
VERSION = re.compile(r"[a-z0-9]+(-[a-z0-9]+)+")


def name_of(use):
    return (shorten(use.parent) + ": " if use.parent else "") + use.short


def equal_labels(uses):
    """One string, framed one way under one parent, that two functions use. The function that a label serves is the
    last one on its way that takes no other label or constant of the crate, or else the one in which it stands."""
    served, common, groups = collections.defaultdict(set), set(), collections.defaultdict(dict)
    for u in uses:
        for f in u.path:
            served[u.crate, f].add((u.short, u.name))
            joins = isinstance(f, str) or any(k[:2] == (f.file.crate.source, repr(f)) for k in JOINS)
            common |= {f} if len(served[u.crate, f]) > 2 or joins else set()
    for u in uses:
        checks = u.kind == "context" and any(CHECKS.search(str(f)) for f in u.path)
        if u.kind != "unknown" and not checks and (u.parent or SPACE.match(u.text) or u.kind != "part"):
            own = [f for f in u.path if len(served[u.crate, f]) == 1 and f not in common]
            edition = u.crate.folder if u.crate.folder in SECOND else ""
            group = groups[edition, u.text, "raw" if u.kind == "last" else u.kind, u.parent]
            group.setdefault(u.where, (own[-1] if own else u.function, u))
    hits = {}
    for (_, text, kind, parent), by in groups.items():
        first = {f: u for f, u in reversed(by.values())}
        if len(first) > 1:
            crates = " ".join(sorted({u.crate.folder for u in first.values()}))
            functions, label = " ".join(sorted(map(str, first))), name_of(next(iter(first.values())))
            under = ' under "%s"' % parent if parent else ""
            line = '"%s" (%s%s) serves %s' % (text, kind, under, functions.replace(" ", ", "))
            places = sorted(u.where for u in first.values())
            hits.setdefault((crates, label, functions), Hit("equal", crates, label, functions, places, line))
    return list(hits.values())


def prefixes(uses):
    """A label that begins another, where nothing marks the end of the shorter one."""
    hits, bare = {}, [u for u in uses if u.kind in ("raw", "last", "unknown")]
    for a, b in itertools.permutations(bare, 2):
        related = a.crate is b.crate or a.crate in b.crate.below or b.crate in a.crate.below
        if a.kind != "last" and a.text != b.text and b.text.startswith(a.text) and a.parent == b.parent and related:
            crates = " ".join(sorted({a.crate.folder, b.crate.folder}))
            line = '"%s" begins "%s", and no length or end mark follows it' % (a.text, b.text)
            hit = Hit("prefix", crates, name_of(a), b.short, [a.where, b.where], line)
            hits.setdefault((crates, a.text, b.text), hit)
    return list(hits.values())


def shared_spaces(uses):
    """A prefix under which two crates of different families write labels of their own."""
    users, hits = collections.defaultdict(dict), []
    for u in uses:
        if SPACE.match(u.text) or VERSION.fullmatch(u.text) or u.kind in ("cshake", "kmac", "context"):
            if SPACE.match(u.text) or not u.parent:
                users[(SPACE.match(u.text) or [u.text])[0]].setdefault(u.home, u)
    for space, by in users.items():
        for a, b in itertools.combinations(sorted(by, key=lambda c: c.folder), 2):
            line = '%s and %s share "%s"' % (a.folder, b.folder, space)
            if not any({a.folder, b.folder} <= set(family.split()) for family in FAMILIES.splitlines()):
                hits.append(Hit("shared", a.folder + " " + b.folder, space, "", [by[a].where, by[b].where], line))
    return hits


def equal_numbers(crates):
    """Two constants of one family with two names and one value."""
    hits = []
    for family, places in NUMBERED.items():
        by = collections.defaultdict(list)
        for folder, module, kind, names in places:
            found = [c for cs in crates[folder].constants.values() for c in cs if c.number and module in c.modules]
            found = [c for c in found if c.number[0] == kind and re.fullmatch(names, c.name)]
            if not found:
                raise LookupError("no constant of the family '%s' in %s" % (family, folder))
            for c in found:
                by[c.number[1]].append(c)
        for value, cs in by.items():
            if len({c.name for c in cs}) > 1:
                names, folders = " ".join(c.name for c in cs), " ".join(sorted({c.file.crate.folder for c in cs}))
                line = "%s share the value %d among the %s" % (names.replace(" ", ", "), value, family)
                hits.append(Hit("equal", folders, family, names, [c.number[2] for c in cs], line))
    return hits


def equal_fronts(crates):
    """A joining function that holds one fixed text twice."""
    hits = []
    for (folder, name, place), (_, giver) in JOINS.items():
        for f in (f for fs in crates[folder].functions.values() for f in fs if repr(f) == name):
            for text, count in collections.Counter(around(f, place, giver)).items():
                if count > 1:
                    text = text.replace(HOLE, "")
                    line = '%s holds "%s" for %d cases' % (giver, text, count)
                    hits.append(Hit("equal", folder, text, giver, [f.file.where(f.body[0])], line))
    return hits


# Reading specifications.

WORD = r"[a-z][a-z0-9]*(?:[-/ ][a-z0-9]+)*"
TYPED = r"\\(?:texttt|mathtt|mathsf|textsf|text)\{(%s)\}" % WORD
QUOTED = r"[\"\x60]{1,2}(%s/?)[\"\x60]" % WORD
CALL = r"\b(?:H|HK|G|D|Hash|PRF|XOF|Mac|KMAC|cSHAKE|Draw|Deal|Pad|zs|Src)\}?(?:_(?:\{[^(]*?\}|\w+))?\("
PLACEHOLDERS = {"label", "name", "purpose", "use", "empty", "stream", "seed", "step", "echo name"}
FOLDERS = re.compile(r"(code|commonware|specs|proofs|lean|ideas|src|tests|vectors|benches|examples|reference|calc)/")


def spec_labels(path):
    """The labels that a specification prints, with their lines: surely (in a call of a hash, in typewriter face, in a
    column of labels, or with a prefix), and possibly (any word that is set apart from the text)."""
    sure, maybe, column = {}, set(), None
    for n, line in enumerate(path.read_text().split("\n"), 1):
        line = re.sub(r"\]\([^)]*\)|<!--.*?-->", "]", line)
        line = re.sub(r"\$\x60(.*?)\x60\$", r"$\1$", line)  # a guarded formula is no span of code
        found = re.findall(r"\\texttt\{(%s)\}" % WORD, line)
        found += re.findall(r"\b[HDG]_\{?" + TYPED, line) + re.findall(r"\bH\.(%s)\(" % WORD, line)
        found += re.findall(r"\b[HDG]_\{?\x60?(%s/%s)" % (WORD, WORD), line)
        for m in re.finditer(CALL, line):
            rest = line[m.end() :]
            first = re.match(r"(?:%s|%s|(%s))[,;]" % (TYPED, QUOTED, r"[a-z][a-z0-9]{2,}(?:[-/][a-z0-9]+)*"), rest)
            keyed = re.match(r"(PRF|Mac|KMAC)\}?\($|[HDG]_\{?\\", m[0])
            loose = rest.startswith("\\mathsf") or (m[0].startswith("Hash") and not rest.startswith(("\\texttt", '"')))
            if first and (keyed or (loose and first[0][-1] != ";")):
                first = None
            later = re.match(r"[^\"()]*(?:\([^()]*\)[^\"()]*)*?\"(%s)\"" % WORD, rest)
            found += [next(filter(None, first.groups()))] if first else [later[1]] if later else []
        found += [x for x in re.findall(QUOTED, line) if "/" in x]
        if re.search("customi[sz]ation|label|context", line, re.I):
            found += re.findall(r"(?<![\w/.$\\-])([a-z][a-z-]{3,}/(?:[a-z0-9][a-z0-9/-]*|LABEL)?)(?![\w/]|\.\w)", line)
        cells = [c.strip() for c in line.strip().strip("|").split("|")] if line.startswith("|") else None
        if cells is None:
            column = None
        elif column is None:
            column = next((i for i, c in enumerate(cells) if c == "Label" or cells[i : i + 2] == ["Use", "Digests"]), -1)
        elif 0 <= column < len(cells):
            found += items(cells[column])
        for x in found:
            x = re.sub(r"/(label|LABEL|name|purpose|use)$", "/", x)
            if x not in PLACEHOLDERS and not FOLDERS.match(x):
                sure.setdefault(x, n)
        maybe |= set(re.findall(TYPED, line) + re.findall(QUOTED, line) + re.findall(r"\*(%s)\*" % WORD, line))
        maybe |= set(re.findall(r"[\"\x60{]([A-Za-z_][\w -]*)[\"\x60}]", line))
        # A star stands for the prefix, which ends in key- under Hk.
        maybe |= {"key-" * (k == "k") + x for k, x in re.findall(r"(k?)\(([a-z][a-z0-9-]*)\\?\*[;,)]", line)}
        maybe |= set(re.findall(r"[a-z][a-z0-9]*(?:[-/][a-z0-9]+)+|\b[a-z]+[0-9]+\b", line))
        for text in (cells or []) + re.findall(r"(?:labels|named|names|purposes|contexts) ([^.:]*)", line):
            maybe |= set(items(text)) | {x.strip() for x in re.split(r"[,;]| and | or ", text)}
    return sure, maybe | set(sure)


def items(text):
    """Each item of a list: whole if it is set apart by quotes, and else its first word."""
    found = (re.match(r"\s*(?:%s|[\x60\"]*([a-z][a-z0-9/-]*))" % QUOTED, x) for x in re.split(r"[,;]| and | or ", text))
    return [m[1] or m[2] for m in found if m]


def differences(top, crates, uses):
    """For each crate, the labels that it has and its specifications lack, and the reverse."""
    printed = {p.stem: spec_labels(p) for p in sorted((top / "specs").glob("*.md"))}
    out, texts = [], collections.defaultdict(set)
    for u in uses:
        texts[u.crate.folder] |= {u.text, u.short}
    for spec, folders in SPECS.items():
        family = {c for f in folders.split() for c in [crates[f]] + crates[f].below}
        family |= {crates[f] for f in NO_PROTOCOL if f in crates}
        have = {t for c in family for t in texts[c.folder] | set(filter(SPACE.match, c.strings))}
        for label, line in printed[spec][0].items():
            if label[-1] == "/":
                held = any(t.startswith(label) for t in have)
            else:
                part = str.startswith if SPACE.match(label) else str.endswith
                held = any(t == label or part("/" + t + "/", "/" + label + "/") for t in have)
            if not held:
                text = 'the specification prints "%s", and the code lacks it' % label
                out.append(Hit("differs", folders.split()[0], label, spec, ["specs/%s.md:%d" % (spec, line)], text))
    seen, spaces = set(), collections.defaultdict(set)
    for u in uses:
        spaces[u.crate].add(space_of(u))
    for u in uses:
        family = {c.folder for c in [u.crate] + u.crate.below if space_of(u) in spaces[c]}
        words = {w for s, folders in SPECS.items() if family & set(folders.split()) for w in printed[s][1]}
        words |= {shorten(w) for w in words}
        if not any(u.crate.folder in folders.split() for folders in SPECS.values()):
            continue
        front, _, last = u.text.rpartition("/")
        held = words & {u.text, u.short} or (last in words and words & {front, front + "/"})
        lacks = [] if held else [(u.short, name_of(u) if u.parent else u.text)]
        if space_of(u) and not any(w.startswith(space_of(u)) for w in words):
            lacks.append((space_of(u), space_of(u)))
        for key, shown in lacks:
            if (u.crate, key) not in seen:
                seen.add((u.crate, key))
                text = 'the code has "%s", and the specification lacks it' % shown
                out.append(Hit("differs", u.crate.folder, key, "", [u.where], text))
    return out


def space_of(use):
    return (SPACE.match(use.parent or use.text) or [""])[0]


# The run.


def check_tables(top, crates):
    """Stops if a table names a crate, a function or a file that is gone."""
    named = [k[0] for k in (*JOINS, *MACROS)] + [*NO_PROTOCOL, *SECOND, *FAMILIES.split()]
    named += " ".join(SPECS.values()).split() + [x[0] for places in NUMBERED.values() for x in places]
    gone = [f for f in named if f not in crates]
    gone += [s for s in SPECS if not (top / "specs" / (s + ".md")).exists()]
    for folder, function in [k[:2] for k in JOINS] + [(k[0], v[1]) for k, v in (*JOINS.items(), *MACROS.items())]:
        if folder in crates and not any(repr(f) == function for fs in crates[folder].functions.values() for f in fs):
            gone.append(folder + " " + function)
    if gone:
        raise LookupError("the tables name what is gone: " + ", ".join(sorted(set(gone))))


def check_read(top, crates):
    """Stops if a source file that holds a string in the shape of a label was not read, unless only tests build it."""
    read = {f.path.resolve() for c in crates.values() for f in c.files} | {p for c in crates.values() for p in c.for_tests}
    files = [p for c in crates.values() for p in (top / c.folder / "src").rglob("*.rs")]
    unread = [p for p in files if p.resolve() not in read and any(t[0] == "str" and SPACE.match(t[1]) for t in lex(p.read_text()))]
    if unread:
        raise LookupError("files that were not read: " + ", ".join(sorted(str(p.relative_to(top)) for p in unread)))


def examine(top):
    """The uses, the hits that stand, the hits that are allowed, and the lines that allow nothing."""
    crates = read_crates(top)
    check_tables(top, crates)
    check_read(top, crates)
    uses = uses_of(crates)
    hits = equal_labels(uses) + equal_numbers(crates) + equal_fronts(crates) + prefixes(uses) + shared_spaces(uses)
    hits += differences(top, crates, uses)
    lines = [[x.strip() for x in line.split("|")] for line in ALLOWED.strip().splitlines()]
    lines = [[kind, " ".join(sorted(folders.split())), *rest] for kind, folders, *rest in lines]
    allows = lambda line, hit: all(fnmatch.fnmatchcase(a, b) for a, b in zip(hit[:4], line))
    allowed = [h for h in hits if any(allows(line, h) for line in lines)]
    idle = [line for line in lines if not any(allows(line, h) for h in allowed)]
    return uses, [h for h in hits if h not in allowed], allowed, idle


def report(top, everything):
    uses, hits, allowed, idle = examine(top)
    if everything:
        for row in dict.fromkeys((u.crate.folder, u.kind, u.text, u.parent) for u in uses):
            print("label\t%s\t%s\t%s\t%s" % row)
        for path in sorted((top / "specs").glob("*.md")):
            for label, line in spec_labels(path)[0].items():
                print("printed\tspecs/%s:%d\t%s" % (path.name, line, label))
    for h in sorted(hits, key=lambda h: (h.kind != "differs", h.kind, h.crate)):
        print("%s\t%s\t%s" % (h.kind, " ".join(h.places), h.text))
    for text, where in {u.text: u.where for u in uses if u.kind == "unknown"}.items():
        print('note\t%s\t"%s" was not followed to a hash, and counts as unframed' % (where, text))
    listed = set(" ".join(SPECS.values()).split()) | NO_SPEC
    for folder in sorted({u.crate.source for u in uses} - listed):
        print("note\t%s has labels and no row in the table of specifications" % folder)
    for line in idle:
        print("note\tthis line of the allow list matches nothing: " + " | ".join(line[:4]))
    faults = [h for h in hits if h.kind != "differs"]
    labels, folders = {(u.crate, u.text, u.parent) for u in uses}, {u.crate for u in uses}
    print(
        "%d labels in %d crates: %d faults, %d differences from the specifications, %d hits allowed"
        % (len(labels), len(folders), len(faults), len(hits) - len(faults), len(allowed))
    )
    return 1 if faults or idle else 0


# The self-test: a small tree with planted faults, and with near misses that must pass.

PLANT = {
    "code/Cargo.toml": '[workspace]\n[workspace.dependencies]\nxof = { path = "xof" }\nalpha = { path = "alpha" }',
    "code/xof/Cargo.toml": '[package]\nname = "xof"',
    "code/xof/src/lib.rs": """
        impl Xof {
            pub fn shake256() -> Self { Self::new() }
            pub fn cshake256(name: &[u8], custom: &[u8]) -> Self { Self::new() }
            pub fn labelled(label: &[u8]) -> Self { Self::cshake256(&[], label) }
            pub fn absorb_string(&mut self, s: &[u8]) { self.absorb_number(8 * s.len() as u64); self.absorb(s); }
            pub fn with(mut self, data: &[u8]) -> Self { self.absorb(data); self }
        }
        pub fn sign(key: &Key, ctx: &[u8], message: &[u8]) {}
        pub fn verify(key: &Key, ctx: &[u8], message: &[u8]) {}""",
    "code/alpha/Cargo.toml": '[package]\nname = "alpha"\n[dependencies]\nxof.workspace = true',
    "code/alpha/src/lib.rs": "mod names; pub mod hash; mod cheats; #[cfg(test)] mod tests;",
    "code/alpha/src/cheats.rs": '#![cfg(test)]\nuse crate::hash::g;\nfn t(x: &[u8]) { g(b"alpha/one", x); }',
    "code/alpha/src/tests.rs": 'fn t(x: &[u8]) { g(b"alpha/one", x); g(b"alpha/tested", x); }',
    "code/alpha/src/names.rs": """
        pub const SAME: &[u8] = b"alpha/same"; pub const VOTE: [u8; 10] = *b"alpha/vote";
        pub const GIVEN: &[u8] = b"alpha/given";
        pub const OF_A: u8 = 1; pub const OF_B: u8 = 2; pub const OF_C: u8 = 1;""",
    "code/alpha/src/hash.rs": """
        use crate::names::{SAME, VOTE};
        pub fn g(label: &[u8], x: &[u8]) -> Xof { Xof::labelled(label).with(x) }
        fn joined(name: &str) -> Xof { Xof::labelled(&[b"alpha/", name.as_bytes()].concat()) }
        fn one(x: &[u8]) { g(b"alpha/one", x); /* g(b"alpha/same", x) */ }
        fn longer(x: &[u8]) { g(b"alpha/one-more", x); }
        fn two(x: &[u8]) { g(b"alpha/same", x); }
        fn four(x: &[u8]) { g(b"alpha/joined", x); }
        fn five() { joined("joined"); }
        fn key(x: &[u8]) { Xof::shake256().with(b"alpha/key").with(x); }
        fn key_id(x: &[u8]) -> Vec<u8> { [b"alpha/key-id", x].concat() }
        fn draw(purpose: &[u8]) { let mut x = Xof::labelled(b"alpha/draw"); x.absorb_string(purpose); }
        fn draws() { draw(b"coin"); draw(b"coins"); }
        fn more_draws() { let again = |p: &[u8]| draw(p); again(b"coin"); }
        fn toss(purpose: &[u8], x: &[u8]) { Xof::labelled(b"alpha/toss").with(purpose).with(x); }
        fn tosses(x: &[u8]) { toss(b"head", x); toss(b"header", x); }
        fn close(purpose: &[u8]) { Xof::labelled(b"alpha/close").with(purpose).finish(); }
        fn closes() { close(b"end"); close(b"ending"); }
        impl Kind { fn word(&self) -> &[u8] { match self { Kind::A => b"alpha/word", _ => b"alpha/else" } } }
        fn worded(kind: &Kind, x: &[u8]) { g(kind.word(), x); }
        fn word_again(x: &[u8]) { g(b"alpha/word", x); }
        fn vote(k: &Key, x: &[u8]) { xof::sign(k, &VOTE, x); xof::sign(k, b"alpha/veto", x); }
        fn count(k: &Key, x: &[u8]) { xof::verify(k, &VOTE, x); g(&VOTE, x); }
        fn veto(k: &Key, x: &[u8]) { xof::sign(k, b"alpha/veto", x); }
        fn side(name: &str, up: bool) -> Vec<u8> { let mut out = b"alpha/".to_vec(); out.extend(name);
            if up { out.extend(b"-up") } else { out.extend(b"-down") } out }
        fn turn(x: &[u8]) { g(&side("turn", true), x); }
        fn turn_again(x: &[u8]) { g(b"alpha/turn-down", x); }
        const START: Xof = Xof::labelled(b"alpha/start");
        const ALIAS: &[u8] = if cfg!(unix) { SAME } else { b"alpha/start" };
        fn start(x: &[u8]) { START.with(x); }
        fn three(x: &[u8]) { g(ALIAS, x); }
        fn form(n: u8, tag: &[u8]) -> Xof { let f = if n == 0 { b"alpha/f/" } else { b"alpha/f/" }; g(&[f, tag].concat(), &[]) }
        fn read(x: &[u8]) { g(b"alpha/file", x); }
        fn write(x: &[u8]) { g(b"alpha/file", x); }
        struct Sites { names: Vec<&'static str> }
        impl Rows { fn push(&mut self, row: &[u8]) { self.bytes.extend_from_slice(row); } }
        impl Sites { fn each(&mut self, site: &'static str) { self.names.push(site); } }
        fn sites(s: &mut Sites) { s.each("row"); s.each("row round"); }
        fn errors() -> Vec<(&str, f64)> { let mut o = Vec::new(); o.extend([("fold", 1.0), ("fold round", 2.0)]); o }
        fn save(x: &[u8]) -> Vec<u8> { let mut o = b"MAGIC".to_vec(); o.extend(x); o }
        fn save_again(x: &[u8]) -> Vec<u8> { [b"MAGIC", x].concat() }
        fn fill(x: &[u8]) { let mut b = Vec::new(); b.extend_from_slice(b"fill"); b.extend(x); Xof::shake256().with(&b); }
        fn filler(x: &[u8]) -> Vec<u8> { [b"filler", x].concat() }
        fn filled(x: &[u8]) { Xof::shake256().with(&filler(x)); }
        fn pair((name, n): (&[u8], u8), x: &[u8]) { g(name, x); }
        fn pairs(x: &[u8]) { let step = (&b"alpha/pair"[..], 1); pair(step, x); pair((b"alpha/mate", 2), x); }
        fn both((purpose, pad): (&[u8], &[u8]), x: &[u8]) { draw(purpose); g(pad, x); }
        fn boths(x: &[u8]) { both((b"coins", b"alpha/pad"), x); }
        fn pair_again(x: &[u8]) { g(b"alpha/pair", x); g(b"alpha/mate", x); }
        const FILE: &[u8] = b"alpha/twin"; const FRONT: &[u8] = b"alpha/twin";
        fn twin(label: &[u8], x: &[u8]) { g(label, x); }
        fn file(x: &[u8]) { twin(FILE, x); }
        fn front(x: &[u8]) { twin(FRONT, x); }
        fn blank(x: &[u8]) { g(b"alpha/two words", x); g(b"alpha/deep/part", x); }
        #[cfg(any(test, feature = "testing"))]
        fn helper(x: &[u8]) { g(b"alpha/one", x); }""",
    "code/beta/Cargo.toml": '[package]\nname = "beta"\n[dependencies]\nxof = { path = "../xof" }',
    "code/beta/src/lib.rs": 'fn b() { Xof::labelled(b"alpha/other"); Xof::labelled(b"beta/one"); }',
    "code/gamma/Cargo.toml": '[package]\nname = "gamma"\n[dependencies]\nalpha.workspace = true',
    "code/gamma/src/lib.rs": """use alpha::hash::g;
        fn c(x: &[u8]) { g(b"alpha/above", x); g(b"alpha/one-more", x); [b"alpha/key-ring", x].concat(); }""",
    "code/delta/Cargo.toml": '[package]\nname = "delta"\n[dependencies]\nalpha.workspace = true',
    "code/delta/src/lib.rs": "fn d(x: &[u8]) { alpha::hash::g(alpha::names::GIVEN, x); }",
    "specs/alpha.md": 'Labels begin with "alpha/". H("one", x), G(gone, x), $H_{\\mathsf{lost}}(x)$, "alpha/tested", '
    '"omega/one".\n\n| Label | Input |\n|-|-|\n| one-more, same, joined; left | x |\n| "two words" | x |\n\n'
    'Under "alpha/deep" stands "part". The labels pad, pair, mate, twin, fill, filler, key, key-id, draw, '
    "toss, close, word, else, vote, veto, start, turn-up, turn-down and file. The purposes coin, coins, head, "
    "header and end.",
}
PLANTED = """equal same, equal joined, equal draw: coin, equal word, equal veto, equal one-more, equal kinds,
    equal start, equal turn-down, equal alpha/f/, prefix key, prefix key, prefix toss: head, prefix fill,
    equal draw: coins, equal pair, equal mate, equal twin, shared alpha/, shared alpha/, differs gone, differs lost, differs omega/one, differs left, differs ending"""


def self_test():
    """Whether the checks see each planted fault and nothing else."""
    kept = {k: globals()[k] for k in "JOINS MACROS NO_PROTOCOL SECOND FAMILIES SPECS NUMBERED ALLOWED".split()}
    globals().update(
        JOINS={
            ("code/alpha", "joined", 0): ("cshake", "joined"),
            ("code/alpha", "side", 0): (None, "side"),
            ("code/alpha", "form", 1): ("cshake", "form"),
        },
        MACROS={},
        NO_PROTOCOL=set(),
        SECOND=set(),
        FAMILIES="code/alpha code/gamma",
        SPECS={"alpha": "code/alpha"},
        NUMBERED={"kinds": [("code/alpha", "names", "u8", "OF_.*")]},
        ALLOWED="equal | code/alpha | file | read write | a test\nequal | code/alpha | same | one two | a test",
    )
    try:
        with tempfile.TemporaryDirectory() as top:
            for name, text in PLANT.items():
                (Path(top) / name).parent.mkdir(parents=True, exist_ok=True)
                (Path(top) / name).write_text(text)
            _, hits, allowed, idle = examine(Path(top))
    finally:
        globals().update(kept)
    seen = collections.Counter(h.kind + " " + h.label for h in hits)
    due = collections.Counter(x.strip() for x in PLANTED.split(","))
    for x in due - seen:
        print("self-test: missed " + x)
    for x in seen - due:
        print("self-test: false hit " + x)
    return seen == due and len(allowed) == 1 and len(idle) == 1


def main():
    parser = argparse.ArgumentParser(usage=__doc__.split("\n")[0])
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    options = parser.parse_args()
    sys.setrecursionlimit(20000)
    if not self_test():
        print("not run: the self-test failed")
        return 2
    if options.self_test:
        print("self-test: pass")
        return 0
    try:
        return report(Path(__file__).resolve().parent.parent.parent, options.list)
    except (LookupError, SyntaxError) as error:
        print("not run: %s" % error)
        return 2


if __name__ == "__main__":
    sys.exit(main())
