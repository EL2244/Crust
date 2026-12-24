// The tree game of Section C: a tree of merges and a witness for its root, checked from bytes.
//
// A node is its record, the number of its inputs and, for each input, a byte and a string. The
// byte 0 marks a fresh or cut input, and the string is its encoding. The byte 1 is followed by
// the child node, and the string holds only the late openings: the verifier computes the instance.
// Records and strings begin with their length in four bytes.
#pragma once
#include "merge.h"

static void put_string(Bytes& out, const Bytes& s) { put(out, (u32)s.size()), put(out, s.data(), s.size()); }
static Bytes get_string(Reader& in) {
  u32 length = in.get<u32>();
  const u8* p = in.take(length);
  return p ? Bytes(p, p + length) : Bytes();
}

// children[i] is the node behind input i, or null
static Bytes encode_node(const Table& table, const Bytes& record, const std::vector<Input>& inputs,
                         const std::vector<const Bytes*>& children) {
  Bytes out;
  put_string(out, record);
  put(out, (uint16_t)inputs.size());
  for (size_t i = 0; i < inputs.size(); i++) {
    Bytes rest;
    put(out, (u8)(children[i] != nullptr));
    if (children[i]) put(out, children[i]->data(), children[i]->size());
    else put_instance(rest, table, inputs[i].instance);
    put_late(rest, inputs[i].late);
    put_string(out, rest);
  }
  return out;
}

// Checks a node of level below 'ceiling', and collects the fresh and cut inputs under it.
static const char* verify_node(const Table& table, Reader& in, int ceiling, Instance& out,
                               std::vector<Bytes>& ends) {
  Bytes record = get_string(in);
  size_t index = Reader(record).get<uint16_t>();
  int count = in.get<uint16_t>();
  if (!in.ok) return "encoding";
  if (index >= table.ids.size() || table.ids[index].level >= ceiling) return "identifier";
  if (count > table.ids[index].arity) return "arity";
  std::vector<Bytes> encoded(count);
  for (Bytes& input : encoded) {
    int shown = in.get<u8>();
    if (shown > 1) return "encoding";
    if (shown) {
      Instance child;
      if (const char* refusal = verify_node(table, in, table.ids[index].level, child, ends)) return refusal;
      put_instance(input, table, child);
    }
    Bytes rest = get_string(in);
    if (!in.ok) return "encoding";
    put(input, rest.data(), rest.size());
    if (!shown) ends.push_back(input);
  }
  return verify(table, encoded, record, out);
}

// Returns null and the fresh and cut inputs of the tree, or the reason for refusal.
static const char* verify_tree(const Table& table, const Bytes& tree, const Bytes& witness,
                               std::vector<Bytes>& ends) {
  Reader in(tree), coded(witness);
  Input root;
  if (const char* refusal = verify_node(table, in, INT32_MAX, root.instance, ends)) return refusal;
  Matrix m = get_small<i32>(coded, table.rows * table.columns, 32);
  if (!in.done() || !coded.done()) return "encoding";
  return decide(table, root, m) ? nullptr : "decider";
}
