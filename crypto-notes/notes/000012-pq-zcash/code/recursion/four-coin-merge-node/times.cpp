// Times of a merge and of its parts, in milliseconds on one core: median, and the range from the
// 10th to the 90th percentile.
#include <algorithm>
#include <chrono>

#include "samples.h"

double now() {
  return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch())
      .count();
}
struct Series {
  std::vector<double> t;
  template <class F>
  void time(F f) {
    double start = now();
    f();
    t.push_back(now() - start);
  }
  double at(double share) { return std::sort(t.begin(), t.end()), t[share * (t.size() - 1)]; }
  double print(const char* name) {
    return printf("  %-52s %7.3f  (%.3f to %.3f)\n", name, at(0.5), at(0.1), at(0.9)), at(0.5);
  }
};

// An input as a merger receives it: the encoded body and the record of the top node. The
// instances of the nodes below it are cached.
struct Received {
  Bytes body;
  std::unique_ptr<Header> header{new Header};
  std::shared_ptr<Instance> below[2];
  Proof proof;
  Admitted admitted;
  explicit Received(const Proof& p) {
    encode_body(body, p.body);
    proof.records = {p.records.back()};
    std::copy(p.d, p.d + 4, proof.d);
    Verifier().expand(p, p.records.size() - 1, *header, below);
    admitted.proof = &proof, admitted.instance = std::make_shared<Instance>();
  }
  void decode() {
    Reader in{body.data(), body.data() + body.size()};
    if (!decode_body(in, proof.body)) abort();
  }
  void validate() {
    const Instance* c[2] = {below[0].get(), below[1].get()};
    validate_node(*admitted.instance, *header, proof.d, c);
  }
  void check() {
    if (check_body(proof.body, *admitted.instance, admitted.open)) abort();
  }
};

int main() {
  printf("Symbols: %s\n", SYMBOLS ? "yes" : "no");
  const int runs = 200;
  std::vector<NodePtr> level;
  level.push_back(make(no_child(), no_child()));
  for (int d = 0; d < 4; d++) level.push_back(make(level.back()->expanded(), level.back()->expanded()));
  Series whole, decode, validate, check, columns, prepare, rounds, response, encode, derive;
  auto out = std::make_unique<Proof>();
  auto h = std::make_unique<Header>();
  auto x = std::make_unique<Instance>();
  Prover& p = prover();
  for (int i = 0; i < runs; i++) {
    NodePtr a = make(level[4]->expanded(), level[3]->expanded()),
            b = make(level[4]->expanded(), level[4]->expanded());
    Received in[2] = {Received(a->proof), Received(b->proof)};
    Child child[2] = {{&in[0].admitted, Record::EXPANDED}, {&in[1].admitted, Record::EXPANDED}};
    Payload y = random_payload();
    Input input = y.input();
    Bytes bytes;
    whole.time([&] {
      for (auto& r : in)
        decode.time([&] { r.decode(); }), validate.time([&] { r.validate(); }),
            check.time([&] { r.check(); });
      const Instance* c[2] = {in[0].admitted.instance.get(), in[1].admitted.instance.get()};
      columns.time([&] { write_header(*h, *out, child, input), write_columns(p.w, child, y); });
      prepare.time([&] { p.prepare(); });
      h->retry = 0;
      rounds.time([&] {
        while (!p.messages(*h, c, *x, out->body, {})) h->retry++;
      });
      response.time([&] {
        if (!p.respond(*x, out->body, {})) abort();
      });
      encode.time([&] { encode_body(bytes, out->body); });
    });
    derive.time([&] { x->derive(); });
    // The result is checked from its bytes, outside the times.
    const Instance* c[2] = {in[0].admitted.instance.get(), in[1].admitted.instance.get()};
    Reader result{bytes.data(), bytes.data() + bytes.size()};
    std::copy(x->tok.d, x->tok.d + 4, out->d);
    validate_node(*x, *h, out->d, c);
    if (!decode_body(result, out->body) || check_body(out->body, *x, in[0].admitted.open)) abort();
  }
  puts("A merge of two received proofs");
  double merge_time = whole.print("in all");
  decode.print("decoding an input");
  validate.print("validating the node of an input");
  check.print("checking that a body is tight");
  double prove =
      columns.print("header and columns") + prepare.print("commitments, norm forms and other fixed work");
  double restart = rounds.print("the four messages (repeated on a restart)");
  double nonce = response.print("last digest and response (repeated for a nonce)");
  encode.print("encoding the result");
  printf("  %-52s %7.3f\n", "proving alone", prove + restart + nonce);
  derive.print("challenges of a cut token");
  printf("  %-52s %7.3f\n", "retries at the rates of Lemma 11", 0.42 / 0.58 * restart + 4 * nonce);

  puts("Validating a history of 128 merges");
  NodePtr chain = make(no_child(), no_child());
  for (int d = 1; d < 128; d += 2)
    chain = make(chain->expanded(), (d < 127 ? level[0]->expanded() : no_child()));
  Series history;
  for (int i = 0; i < 20; i++) {
    Verifier v;
    history.time([&] { v.node(chain->proof, chain->proof.records.size() - 1, chain->proof.d); });
    history.t.back() /= v.validated;
  }
  double node_time = history.print("per merge");
  printf("  %-52s %7.0f\n", "merges of history that fit in 300 ms", (300 - merge_time) / node_time);

  puts("Proving over tight children at their caps, with retries");
  for (Shape shape : {ONE_ROW, ONE_EMBEDDING}) {
    NodePtr a = hostile(shape, 0.97), b = hostile(shape, 0.97);
    Series s, admission;
    Bytes body;
    encode_body(body, a->proof.body);
    for (int i = 0; i < runs; i++) {
      Payload y = random_payload();
      Input input = y.input();
      s.time([&] { merge(*out, a->cut(), b->cut(), y, input); });
      admission.time([&] {
        Reader in{body.data(), body.data() + body.size()};
        if (!decode_body(in, out->body) || check_body(out->body, *a->admitted.instance, a->admitted.open))
          abort();
      });
    }
    s.print(shape == ONE_ROW ? "norm in one row" : "norm at one embedding");
    admission.print("  decoding and checking such a child");
  }
}
