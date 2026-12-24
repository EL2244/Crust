// Objects: the graph and its bytes on chain, Verify, Merge, Seal and Cut.
#pragma once
#include "fold.h"
#include "leaf_code.h"
#include "node_code.h"
#include "sealed.h"
#include <unordered_map>
#include <unordered_set>

const int MAX_NODES = 1024;  // Verify refuses more nodes, and Merge refuses to make more
struct Vertex;
typedef std::shared_ptr<Vertex> Ptr;
struct Vertex {
  bool node = false;
  u8 x[XBYTES], d[3][DG];  // a leaf has x and two digests
  NodeId id;
  u32 ctr = 0;
  Ptr child[8];  // null at a cut or unused position
  K s[2], fp[8];
  u8 tag[8][TG];  // tags and fingerprints are kept at cuts, and derived elsewhere
  u8 name[32];    // the chain block of the last query, once derived
  int uses = 0;
  std::shared_ptr<LeafRecord> leaf;
  std::shared_ptr<NodeRecord> rec;
};
struct Object {
  vector<Ptr> tops;      // at most one node, which comes first
  vector<Bytes> bodies;  // encoded bodies, or one final proof
  bool sealed = false;
  int weight() const {
    int w = 0;
    for (auto& t : tops) w += t->node ? 4 : 1;
    return w;
  }
};

// Copies of one vertex, as two parsed objects have them, get one identity: the same name with
// the same children and cuts.
struct Identities {
  std::unordered_map<Vertex*, int> of;
  std::unordered_map<std::string, int> known;
  int nodes = 0;
  int operator()(Vertex* v) {
    auto it = of.find(v);
    if (it != of.end()) return it->second;
    std::string key((char*)v->name, 32);
    for (int b = 0; b < 8 && v->node; b++) {
      int c = v->child[b] ? (*this)(v->child[b].get()) : -1;
      key.append((char*)&c, 4);
    }
    auto k = known.emplace(key, known.size());
    nodes += k.second && v->node;
    return of[v] = k.first->second;
  }
};

// ---- The bytes on chain. Vertices are written depth first; one met again is written as its number.
struct ChainBytes {
  Bytes b;
  size_t leaves = 0, nodes = 0, height = 0;
  size_t history() const { return b.size() - XBYTES * leaves; }
};
static ChainBytes encode_graph(const Object& o) {
  ChainBytes out;
  Writer w;
  Identities id;
  std::unordered_map<int, std::pair<int, size_t>> seen;  // number and height
  int written = 0;
  std::function<size_t(Vertex*)> put = [&](Vertex* v) -> size_t {
    seen.insert({id(v), {written++, 0}});
    if (!v->node) {
      out.leaves++;
      w.bytes(v->x, XBYTES), w.bytes(v->d, 2 * DG);
      return 0;
    }
    out.nodes++;
    size_t head = w.b.size(), h = 0;
    int cut = 0;
    for (int b = 0; b < 8; b++)
      if (used_position(v->id.shape, b) && !v->child[b]) cut |= 1 << b;
    w.bits(shape_byte(v->id) | (cut ? 16 : 0), 8);
    w.bytes(v->d, 3 * DG), w.bits(v->ctr, 24);
    if (cut) w.bits(cut, 8);
    // a repeat shows only after the earlier positions are written, so its mask goes in afterwards
    size_t at = w.b.size();
    int repeat = 0;
    for (int b = 0; b < 8; b++) {
      if (!used_position(v->id.shape, b)) continue;
      Vertex* c = v->child[b].get();
      if (!c) {
        w.bytes(v->tag[b], TG), w.ext(v->fp[b]);
        continue;
      }
      if (c->node) w.ext(v->s[b / 4]);
      auto it = seen.find(id(c));
      if (it == seen.end()) h = std::max(h, put(c));
      else repeat |= 1 << b, w.bits(it->second.first, 16), h = std::max(h, it->second.second);
    }
    if (repeat) w.b[head] |= 32, w.b.insert(w.b.begin() + at, repeat);
    return seen[id(v)].second = h + 1;
  };
  bool node = o.tops[0]->node;
  w.bits((o.tops.size() - node) | node << 3 | o.sealed << 4, 8);
  for (auto& t : o.tops) out.height = std::max(out.height, put(t.get()));
  out.b = std::move(w.b);
  return out;
}
static bool parse_graph(const Bytes& in, Object& o) {
  Reader r(in.data(), in.size());
  vector<Ptr> all;
  vector<char> open;
  int nodes = 0;
  std::function<Ptr(bool)> get = [&](bool node) -> Ptr {
    Ptr v = std::make_shared<Vertex>();
    int number = all.size();
    all.push_back(v), open.push_back(1);
    if (!(v->node = node)) {
      r.bytes(v->x, XBYTES), r.bytes(v->d, 2 * DG);
      for (u8 c : v->x)
        if (c > 250) r.ok = false;
    } else {
      int s = r.bits(8), k0 = s & 3, k1 = s >> 2 & 3;
      if (++nodes > MAX_NODES || s >> 6 || (k1 && !k0)) r.ok = false;
      v->id.shape = (k0 > 0) + (k1 > 0), v->id.child[0] = k0 ? k0 - 1 : LL, v->id.child[1] = k1 ? k1 - 1 : LL;
      r.bytes(v->d, 3 * DG), v->ctr = r.bits(24);
      int cut = s & 16 ? r.bits(8) : 0, repeat = s & 32 ? r.bits(8) : 0, used = 0;
      for (int b = 0; b < 8; b++) used |= used_position(v->id.shape, b) << b;
      if ((s & 16 && !cut) || (s & 32 && !repeat) || cut & repeat || (cut | repeat) & ~used) r.ok = false;
      for (int b = 0; b < 8 && r.ok; b++) {
        if (!(used >> b & 1)) continue;
        bool nd = node_slot(v->id.shape, b / 4);
        if (cut >> b & 1) {
          r.bytes(v->tag[b], TG), v->fp[b] = r.ext();
          continue;
        }
        if (nd) v->s[b / 4] = r.ext();
        if (repeat >> b & 1) {
          size_t k = r.bits(16);
          if (k >= all.size() || open[k] || all[k]->node != nd) {
            r.ok = false;
            break;
          }
          v->child[b] = all[k];
        } else v->child[b] = get(nd);
        if (nd && v->child[b]->id.shape != v->id.child[b / 4]) r.ok = false;
      }
    }
    open[number] = 0;
    return v;
  };
  int h = r.bits(8), leaves = h & 7, node = h >> 3 & 1;
  o.sealed = h >> 4 & 1;
  if (h >> 5 || leaves + 4 * node > 7 || leaves + node == 0 || (o.sealed && leaves)) return false;
  o.tops.clear();
  for (int i = 0; i < node + leaves && r.ok; i++) o.tops.push_back(get(i < node));
  return r.done();
}

// ---- Records, from the leaves up. A record is dropped when its last parent has used it.
static void count_uses(Vertex* v) {
  if (v->uses++ || v->rec || v->leaf) return;
  for (auto& c : v->child)
    if (c) count_uses(c.get());
}
static bool derive(Vertex* v) {
  if (v->rec || v->leaf) return true;
  if (!v->node) {
    LeafRecord& r = *(v->leaf = std::make_shared<LeafRecord>());
    memcpy(r.x, v->x, XBYTES), memcpy(r.d, v->d, 2 * DG);
    leaf_query1(r), leaf_query2(r), leaf_link(r);
    memcpy(v->name, r.chain[1], 32);
    return !r.degenerate();
  }
  for (auto& c : v->child)
    if (c && !derive(c.get())) return false;
  auto rec = std::make_shared<NodeRecord>();
  NodeRecord& n = *rec;
  n.id = v->id, n.ctr = v->ctr;
  memcpy(n.d, v->d, 3 * DG), memset(n.tag_in, 0, sizeof n.tag_in);
  K u[2];
  for (int b = 0; b < 8; b++) {
    Vertex* c = v->child[b].get();
    if (c && c->node) node_link(*c->rec, v->s[b / 4]), u[b / 4] = c->rec->u;
    if (c) memcpy(v->tag[b], c->node ? c->rec->tag : c->leaf->tag, TG);
    if (used_position(n.id.shape, b)) memcpy(n.tag_in[b], v->tag[b], TG);
  }
  node_query1(n), node_query2(n);
  if (n.degenerate) return false;
  Powers p(n.c, tau_count(n.id));
  Point x(p, n.r);
  Halves Lnu(lagrange(p.c.nu, M));
  for (int b = 0; b < 8; b++) {
    if (Vertex* c = v->child[b].get()) {
      if (c->node) {
        c->rec->I[free_place(bU)] = u[b / 4], c->rec->I[free_place(I_SYM)] = v->s[b / 4];
        v->fp[b] = fingerprint_node(n, p, x.L, Lnu, *c->rec);
      } else {
        K X[27];
        leaf_scalars(*c->leaf, X);
        v->fp[b] = fingerprint_leaf(n, p, Lnu, b, *c->leaf, X);
      }
    }
    if (used_position(n.id.shape, b)) n.fp[b] = v->fp[b];
  }
  for (auto& c : v->child)
    if (c && --c->uses <= 0) c->uses = 0, c->rec.reset(), c->leaf.reset();
  node_query3(n);
  if (!n.work_ok || n.degenerate) return false;
  own_values(n, p, x);
  memcpy(v->name, n.chain[2], 32);
  v->rec = rec;
  return true;
}
static bool derive_tops(Object& o) {
  for (auto& t : o.tops) count_uses(t.get());
  for (auto& t : o.tops)
    if (!derive(t.get())) return false;
  return true;
}
// Verify, given the records of the tops. It returns 0, one of these, or a decider's mask.
enum { V_COUNT = -1, V_SEAL = -2, V_BODY = -3, V_GRAPH = -4, V_RECORD = -5 };
static int check_tops(const Object& o) {
  if (o.bodies.size() != o.tops.size()) return V_COUNT;
  if (o.sealed) return check_seal(*o.tops[0]->rec, o.bodies[0]) ? 0 : V_SEAL;
  static NodeBody nb;
  static LeafBody lb;
  for (size_t i = 0; i < o.tops.size(); i++) {
    Vertex& t = *o.tops[i];
    const Bytes& e = o.bodies[i];
    if (t.node ? !parse_node(t.id.shape, e.data(), e.size(), nb)
               : !parse_leaf<Wide>(*t.leaf, e.data(), e.size(), lb))
      return V_BODY;
    if (int bad = t.node ? decide_node(*t.rec, nb) : decide_leaf(*t.leaf, lb)) return bad;
  }
  return 0;
}
static int verify(const Bytes& chain, const vector<Bytes>& bodies, Object& o) {
  if (!parse_graph(chain, o)) return V_GRAPH;
  if (!derive_tops(o)) return V_RECORD;
  o.bodies = bodies;
  return check_tops(o);
}
static int count_nodes(const Object& o) {
  Identities id;
  for (auto& t : o.tops) id(t.get());
  return id.nodes;
}
struct MergeStats {
  int folds = 0;
  FoldStats fold;
};
// Folds the tops with the given numbers: one for each slot's node, four for each slot's leaves.
static bool fold_tops(Object& o, const vector<int>& pick, MergeStats& st, FoldHooks* hook = 0) {
  static NodeBody nb[2], out;
  static LeafBody lb[8];
  SlotInput in[2];
  Ptr v = std::make_shared<Vertex>();
  v->node = true;
  for (size_t i = 0, b = 0; i < pick.size(); i++) {
    Vertex& t = *(v->child[b] = o.tops[pick[i]]);
    const Bytes& e = o.bodies[pick[i]];
    if (t.node) {
      if (!parse_node(t.id.shape, e.data(), e.size(), nb[b / 4])) return false;
      in[b / 4].node = t.rec.get(), in[b / 4].body = &nb[b / 4], b += 4;
    } else {
      if (!parse_leaf(*t.leaf, e.data(), e.size(), lb[b])) return false;
      in[b / 4].leaf[b % 4] = t.leaf.get(), in[b / 4].leaf_body[b % 4] = &lb[b], b++;
    }
  }
  v->rec = std::make_shared<NodeRecord>();
  NodeRecord second;
  if (in[1].node && in[0].node == in[1].node) second = *in[0].node, in[1].node = &second;
  fold_slots(in, *v->rec, out, st.fold, hook);
  st.folds++;
  NodeRecord& n = *v->rec;
  v->id = n.id, v->ctr = n.ctr;
  memcpy(v->d, n.d, 3 * DG), memcpy(v->tag, n.tag_in, sizeof v->tag), memcpy(v->name, n.chain[2], 32);
  std::copy(n.fp, n.fp + 8, v->fp);
  for (int z = 0; z < 2; z++)
    if (in[z].node) v->s[z] = in[z].node->s;
  Object r;
  r.tops = {v}, r.bodies.resize(1);
  bool ok = encode_node(n.id.shape, out, r.bodies[0]);
  for (size_t i = 0; i < o.tops.size(); i++)
    if (std::find(pick.begin(), pick.end(), (int)i) == pick.end())
      r.tops.push_back(o.tops[i]), r.bodies.push_back(std::move(o.bodies[i]));
  o = std::move(r);
  return hook || (ok && !st.fold.inputs_bad && !st.fold.self_check);
}
// Merge unites the tops and folds while they weigh 8 or more. A top that the other graph
// has absorbed is no longer a top.
static bool merge(const Object& a, const Object& b, Object& o, MergeStats& st) {
  if (a.sealed || b.sealed) return false;
  Identities inner;
  for (auto* x : {&a, &b})
    for (auto& t : x->tops)
      for (auto& c : t->child)
        if (c) inner(c.get());
  std::unordered_set<std::string> names;
  for (auto& v : inner.known) names.insert(v.first.substr(0, 32));
  int nodes = inner.nodes;
  o = Object();
  for (int pass = 0; pass < 2; pass++)
    for (auto* x : {&a, &b})
      for (size_t i = 0; i < x->tops.size(); i++)
        if (x->tops[i]->node == !pass && names.insert(std::string((char*)x->tops[i]->name, 32)).second)
          o.tops.push_back(x->tops[i]), o.bodies.push_back(x->bodies[i]), nodes += !pass;
  if (nodes + std::max(0, o.weight() / 4 - 1) > MAX_NODES) return false;
  while (o.weight() >= 8) {
    int nodes_on_top = o.tops[0]->node + o.tops[1]->node;
    vector<int> pick;
    for (int i = 0; i < 8 - 3 * nodes_on_top; i++) pick.push_back(i);
    if (!fold_tops(o, pick, st)) return false;
  }
  return true;
}
// Seal folds to one top, repeating leaves where it must, and replaces its body by the final proof.
static bool seal(Object& o, MergeStats& st) {
  if (o.tops.size() > 1 || !o.tops[0]->node) {
    int node = o.tops[0]->node, leaves = o.tops.size() - node;
    vector<int> pick;
    if (node) pick.push_back(0);
    for (int i = 0; i < 8 - 4 * node; i++) pick.push_back(node + std::min(i, leaves - 1));
    if (count_nodes(o) >= MAX_NODES || !fold_tops(o, pick, st)) return false;
  }
  static NodeBody b;
  if (!parse_node(o.tops[0]->id.shape, o.bodies[0].data(), o.bodies[0].size(), b)) return false;
  o.bodies[0] = seal_node(*o.tops[0]->rec, b);
  return o.sealed = true;
}
// Cut: a copy of v without every edge to the vertex "gone".
static Ptr cut(const Ptr& v, Vertex* gone, std::map<Vertex*, Ptr>& memo) {
  if (!v->node) return v;
  if (memo.count(v.get())) return memo[v.get()];
  Ptr c[8];
  bool changed = false;
  for (int b = 0; b < 8; b++) {
    c[b] = !v->child[b] || v->child[b].get() == gone ? nullptr : cut(v->child[b], gone, memo);
    changed |= c[b] != v->child[b];
  }
  if (!changed) return memo[v.get()] = v;
  Ptr r = std::make_shared<Vertex>(*v);
  std::copy(c, c + 8, r->child);
  return memo[v.get()] = r;
}
static Object cut(const Object& o, Vertex* gone) {
  Object r = o;
  std::map<Vertex*, Ptr> memo;
  for (auto& t : r.tops) t = cut(t, gone, memo);
  return r;
}
