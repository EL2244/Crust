// hashsig.cpp with SLH-DSA-SHA2-128s's parameters and keys from the input, for acvp.py. Each line is one of
//   k SK.seed PK.seed                  prints PK.root
//   s SK.seed PK.seed PK.root hash R   prints the signature
//   v PK.seed PK.root hash signature   prints 1 or 0
// where hash is SHA-256(R, PK.seed, PK.root, message).
#define ACVP
#define main timed_main
#include "hashsig.cpp"
#undef main
#include <iostream>

Words read() {
  string hex;
  cin >> hex;
  Words x;
  for (size_t i = 0; i < hex.size(); i += 8) x.push_back(stoul(hex.substr(i, 8), nullptr, 16));
  return x;
}
void read(Node &x) { copy_n(read().data(), 4, x.data()); }

int main() {
  H = 63, D = 7, W = 16, L = 35, K = 14, T_LEAVES = 14 << 12, LOGW = 4;
  for (char mode; cin >> mode; puts("")) {
    if (mode != 'v') read(sk_seed);
    read(pk_seed);
    u32 block[16] = {pk_seed[0], pk_seed[1], pk_seed[2], pk_seed[3]};
    copy_n(IV, 8, seeded), compress(seeded, block);
    Words out;
    if (mode == 'k') {
      Words unused;
      append(out, xmss(unused, {u32(D - 1), 0}, 0));
    } else {
      read(pk_root);
      Words msg = read(), last = read();
      if (mode == 'v') printf("%d", verify(msg.data(), last));
      else msg.insert(msg.end(), last.begin(), last.end()), out = sign(msg.data());
    }
    for (u32 y : out) printf("%08x", y);
  }
}
