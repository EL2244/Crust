// What the firmware around the signer tells it about the account.
#pragma once
#include "device.h"
struct account {
  u32 prefix[16];   // the first block of the tagged hash H, with tag 0: "pq-hash", 0, tag, network, then chainid
  u32 kind, label[8];
  u32 test;         // 1: signer_key also derives the key a second time, signs the word 0 and verifies
};
extern struct account signer_account;
extern const u32 signer_leaf_word;   // which word of the leaf signer_key writes
