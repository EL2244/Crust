// slot_sample one|many STEM n links rows [seed] : n groups of a two-of-three account, each with its link and two signed rows
// STEM names the link's files in ../link/work. Every third group has one signer and a dummy.
#include <fstream>
#include "../link/prover.h"
#include "../link/sample.h"
using namespace link_proof;
using Word32 = link_proof::Word;

int main(int c, char** v) {
  if (c < 6) return puts("slot_sample one|many STEM n links rows [seed]"), 2;
  Scheme s(*v[1] == 'm');
  std::string stem = v[2];
  Link link(File::parse(read_words(stem + ".link")));
  wc_program* program = wc_load((stem + ".wit").c_str());
  link_proof::Prover prover(link);
  u64 seed = c > 6 ? atol(v[6]) : 1;
  Sample two(s, 2 * seed, 3, 2), one(s, 2 * seed + 1, 1, 1);
  std::ofstream links(v[4], std::ios::binary), rows(v[5], std::ios::binary);
  std::vector<u8> proof(link.proof_bytes());
  for (long i = 0; i < atol(v[3]); i++) {
    Sample& a = i % 3 == 2 ? one : two;
    Relation x = a.relation(0, 0, 1, 0, i % 3 == 2 ? -1 : 1 + i % 3);
    Word32 item = x.item(s), token = a.word(), message = s.hash(197, {item, a.word()}), build{};
    if (s.many) rows.write((char*)token.data(), 32), rows.write((char*)message.data(), 32);
    for (int n = 0; n < 2; n++) {  // a fresh draw, whose request is kept for the signer
      Sample::Key k = !n ? a.keys[0] : i % 3 == 2 ? a.key() : a.keys[1 + i % 3];
      Word32 theta[2] = {a.word(), a.word()}, name = s.hash(ITEM, {x.group, {}, {x.index, 0, 0, 0}, x.previous});
      u8 request[164] = {u8(s.many ? 4 : 1)}, reply[SKM_REPLY];
      Row& r = x.row[n];
      r.upgrade = k.upgrade;
      if (s.many) {
        while (!draw_many(s, k.exported.data(), (u8*)theta, name, n, r)) theta[0] = a.word();
        memcpy(request + 1, theta, 64), memcpy(request + 65, name.data(), 32), request[97] = n, memcpy(request + 98, r.kd.data(), 32), memcpy(request + 130, message.data(), 32);
        if (skm_reply(s.many_params, (u8*)k.seed.data(), (u8*)build.data(), (u8*)a.word().data(), request, reply) != SKM_REPLY) return puts("no reply"), 1;
      } else {
        memcpy(request + 33, theta, 64), request[99] = n, memcpy(request + 132, item.data(), 32);
        if (!draw_one(s, k.exported.data(), request, r) || sk_reply(s.one_params, (u8*)k.seed.data(), (u8*)build.data(), request, 164, reply) != SK_SIG) return puts("no reply"), 1;
      }
      rows.write((char*)r.wire.data(), r.wire.size()), rows.write((char*)reply, s.many ? SKM_SIG : SK_SIG);
    }
    Witness w = fill(link, program, x);
    if (!w.failed.empty() || prover.prove(w.words.data(), w.bits, w.keys.data(), a.word(), a.word(), proof.data()) != Outcome::PROVED) return puts("no link"), 1;
    links.write((char*)item.data(), 32), links.write((char*)proof.data(), proof.size());
  }
}
