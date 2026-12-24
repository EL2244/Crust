// Helpers for the tests: leaves from the folder leaves/, and small objects.
#pragma once
#include "object.h"
#include <filesystem>
#include <fstream>
static Object load_leaf(int i) {
  FILE* f = fopen(("leaves/" + std::to_string(i)).c_str(), "rb");
  if (!f) exit(printf("run make_leaves first\n"));
  Bytes chain(1 + XBYTES + 2 * DG, 1), body(LEAF_CAP);
  fread(&chain[1], 1, chain.size() - 1, f);
  body.resize(fread(body.data(), 1, LEAF_CAP, f));
  fclose(f);
  Object o;
  if (!parse_graph(chain, o) || !derive_tops(o)) exit(printf("bad leaf %d\n", i));
  o.bodies = {body};
  return o;
}
static Object merged(const Object& a, const Object& b) {
  Object o;
  MergeStats st;
  if (!merge(a, b, o, st)) exit(printf("merge refused\n"));
  return o;
}
static Object leaves(int lo, int hi) {
  Object o = load_leaf(lo);
  for (int i = lo + 1; i < hi; i++) o = merged(o, load_leaf(i));
  return o;
}
// An object in a folder: the file "graph" has the bytes on chain, and "body0", ... the bodies.
struct Stored {
  Bytes graph;
  vector<Bytes> bodies;
};
static bool read_file(const std::string& name, Bytes& b) {
  std::ifstream f(name, std::ios::binary);
  b.assign(std::istreambuf_iterator<char>(f), {});
  return f.is_open();
}
static Stored read_object(const std::string& dir) {
  Stored s;
  Bytes b;
  if (!read_file(dir + "/graph", s.graph)) printf("no object in %s\n", dir.c_str()), exit(2);
  while (read_file(dir + "/body" + std::to_string(s.bodies.size()), b)) s.bodies.push_back(b);
  return s;
}
// It replaces an object that the folder holds, and leaves other files alone.
static void write_object(const std::string& dir, const Object& o) {
  std::filesystem::create_directories(dir);
  for (int i = 0; std::filesystem::remove(dir + "/body" + std::to_string(i));) i++;
  auto put = [&](const std::string& name, const Bytes& b) {
    if (!std::ofstream(dir + "/" + name, std::ios::binary).write((const char*)b.data(), b.size()).flush())
      printf("cannot write %s/%s\n", dir.c_str(), name.c_str()), exit(2);
  };
  put("graph", encode_graph(o).b);
  for (size_t i = 0; i < o.bodies.size(); i++) put("body" + std::to_string(i), o.bodies[i]);
}
static int verify_object(const Object& o) {
  Object v;
  return verify(encode_graph(o).b, o.bodies, v);
}
