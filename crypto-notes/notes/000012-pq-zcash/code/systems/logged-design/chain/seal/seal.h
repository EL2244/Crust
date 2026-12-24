// seal.h: how the parts of the block proof meet.
#pragma once
#include <functional>
#include <memory>
#include "oracle.h"
#include "program.h"
#include "shapes.h"
namespace seal {
/// What steps 1 to 3 leave: the value, the point (lg J coins), the weights on In and on Out (64 lane + bit).
struct Front { F v; Vec r, UB, UF; };

/// Steps 0 (from the root on), 4 and 5. front(l) runs steps 1 to 3 on 2^l sites. In holds the inputs of the calls at the J sites of the shape.
void proveBack(Writer&, const Shape&, const State* In, const std::function<Front(int)>& front);
void verifyBack(Reader&, const Shape&, const std::function<Front(int)>& front);

/// The public words of one record, by key mod 4: words, late words, and the same for the part of the program from wire fw on.
using Words = std::array<Vec, 4>;
/// One record of a list. Its methods may be called from several threads, on different records.
struct Item {
  virtual ~Item() {}
  /// All words; nu holds the weights of the program's rows.
  virtual void words(const F* nu, Words&) const = 0;
  /// The inputs of the program's ncall calls (the prover's side).
  virtual void calls(State* In) const = 0;
  /// A verifier's shortcut for a thin record whose last row holds views times late words. The verifier runs the program with that row left empty
  /// (apart() says so). wordsBeside gives the other words, and foldApart adds the row's weights to UB and UF when call i weighs E[i].
  virtual bool apart() const { return false; }
  virtual void wordsBeside(const F* nu, Words& w) const { words(nu, w); }
  virtual void foldApart(const F* nu, const F* E, F* UB, F* UF) const {}
  /// The records of closed epochs that a full item reads, joined, and a digest that names them (nr); none for other items.
  virtual const Bytes* table(Digest& name) const { return nullptr; }
  /// What step 0 hashes of the record; table is the number of its table in the list.
  virtual Digest digest(u64 table) const = 0;
};
/// The weights that the records of a stacked class share. w[j][k] weighs word k of kind j. A word that Program::places puts at place p, and that
/// stands in no other term, weighs c times the product of y[b] over the bits b of p.
struct Weights { Words w; F c; Vec y; };
struct Fold { virtual ~Fold() {} virtual F operator()(const Item&) const = 0; };
/// What a type adds to its program at run time.
struct ItemType {
  virtual ~ItemType() {}
  /// The sum of weight times word, for each record of a class. A type may give none; the front then sums over words().
  virtual std::unique_ptr<Fold> fold(const F* nu, const Weights&) const { return nullptr; }
};
}
