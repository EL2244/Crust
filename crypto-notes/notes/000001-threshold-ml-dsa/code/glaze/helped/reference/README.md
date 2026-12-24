# Pingo with helpers: Python reference

This Python program implements the three specifications of Pingo with helpers, [online](../../../../specs/glaze-helped.md), [ahead](../../../../specs/glaze-helped-ahead.md) and [dealt](../../../../specs/glaze-helped-dealt.md), along with the sections of [the base](../../../../specs/pingo.md) and of [Glaze](../../../../specs/glaze.md) that they rely on. The code was written from the text of the specifications, and its messages are compared with the crate's. It also draws on [the program for keys](../../../../specs/reference/glaze_helped.py), [Rime's reference](../../../rime/reference) and [the reference for Nilas](../../../../specs/reference/nilas.py).

## Usage

`python3 check.py FILE` rebuilds every line of FILE from the test seeds. FILE is runs.txt, ahead.txt, ahead-steps.txt, dealt.txt or far.txt in [vectors](../vectors), or [engine.txt](../../shared/vectors/engine.txt). A single file can run for up to seven minutes. With far.txt, four processes are started and roughly 4 GB of memory is needed.

Seeds, sets, dealt keys, the dealt coins of ahead-steps.txt, step order and message digest are all as in the tests. Where the specifications leave the choice to the implementer, namely in the order of the draws a signer makes for itself and in declaring the first passing attempt, the program follows the crates.

## Scope

All parties and the coordinator share a single process, with only honest messages between them. A value that every party would compute identically is computed a single time. No part of the code is constant-time. As a result, most of a party's checks take the form of assertions, and some of them cannot fail in this setting. Approvals are left out in the ahead and the dealt form, and no refusal is ever exercised.

The vectors, like this program, are limited to honest runs; they pin down no refusal behaviour and few edge cases. None of the files above shows a failed key check or draw, a void rotation, an attempt with no pick, a call that gives no signature, approval keys that serve a second block, a carry $`w'`$ other than 1 on masks from seeds, a word at or above $`p`$ or a coin at a node. None meets the edges of the counts of levels, the upper end of the window, the last try of Scan or Rows, the ends $`48b_0`$ and $`23b_0`$ in Rows, or the bounds of (K1) to (K3), (E) and Combine.

The files runs.txt, ahead.txt and dealt.txt hold few attempts and do not tell certain variants apart. None of them fails if Score uses no dither, if the programs of an attempt have other low bits, if Steer breaks ties by other rules, or if dealt masks have one limb of the rank.
