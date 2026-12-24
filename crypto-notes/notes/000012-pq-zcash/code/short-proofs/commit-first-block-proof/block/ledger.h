// ledger.h: what a validator computes for itself.
#pragma once
#include <stdint.h>
#include <vector>
enum { ACC_BYTES = 1320 }; // a point of 54 elements and a value, of 24 bytes each
bool ledger_open(const uint8_t *tables, const uint8_t *end, const uint8_t *key_and_tag, uint64_t network);
bool ledger_root(const std::vector<uint8_t> &list, uint64_t *root);
void ledger_header(uint64_t id, uint64_t rank, const uint64_t *root, const void *acc, uint64_t *h);
bool ledger_decide(const void *acc);
