// emit.h: the verifier of an inner wrap, or of Wrap, as a program that reads the record of wrap.h
#pragma once
#include "wrap.h"

namespace wrap {
struct Emitted {
  Program g;
  vector<Export> exports;
  vector<const char *> names; // of the constraints on wires
  int hints;                  // those that stay in the next layer's table
};
// depth is the limit on nested products: 5, or 6 where the next layer allows products in stage 1. skip names a
// check to leave out, for tests.
Emitted emit(const Format &f, int depth, const char *skip = "");
} // namespace wrap
