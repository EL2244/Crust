// The shape, the layout and the bounds of Section F. layout.py solves for the bounds.
#pragma once
#include "ring.h"

#ifndef SYMBOLS
#define SYMBOLS 0
#endif

constexpr int COLS = 10, N1 = 15, N2 = 26, ROWS = N1 * N2;    // k, n1, n2, n
constexpr int NODES1 = N1 + 4, NODES2 = N2 + 1;               // sizes of the two node sets
constexpr int PSI1 = 3 * (N1 + 3) + 1, PSI2 = 3 * N2 + 1;     // values sent for psi_1 and psi_2
constexpr int PLANES = 8, BASE = 32, DIGIT = 21, SLACK = 24;  // P, B, b, l
constexpr int RANK = 6, RANK1 = 2, RANK2 = 9, BITROWS = 80;
constexpr int D1 = 213, D2 = 134, OUTPUTS = D1 + D2 - 2 + 8;
constexpr int WEIGHT = 36, OMEGA = 14, BLOCKS = 12;
constexpr int HEIGHT_CAP = 1024;      // L
constexpr u64 SIZE_CAP = 1ULL << 62;  // nu

// Columns, for the child slots I = 0, 1.
constexpr int col_low(int I) { return 2 * I; }
constexpr int col_high(int I) { return 2 * I + 1; }
constexpr int col_first(int I) { return 4 + I; }   // j_I: 382 masked cells and the copy
constexpr int col_second(int I) { return 6 + I; }  // 298 masked cells and the low cells
constexpr int COL_MIXED = 8, COL_BITS = 9;

// Blocks 0 to 7 are columns 0 to 7. The rest are the payload, top planes, bits and bits.
constexpr int PAYLOAD = 8, TOP = 9, PAYLOAD_ROWS = 3 * N2;
struct Block {
  int col, slice, slices;
  bool bits;
  u64 bound2;  // S_f^2, or N_f for a bit block
};
constexpr u64 S0 = 4992000, S1 = 4668677, SA = 4685575, SB = 6242426, ST = 87632;
constexpr Block BLOCK[BLOCKS] = {{0, 0, 15, false, S0}, {1, 0, 15, false, S1},   {2, 0, 15, false, S0},
                                 {3, 0, 15, false, S1}, {4, 0, 15, false, SA},   {5, 0, 15, false, SA},
                                 {6, 0, 15, false, SB}, {7, 0, 15, false, SB},   {8, 0, 3, true, 9984},
                                 {8, 3, 2, false, ST},  {8, 5, 10, true, 33280}, {9, 0, 15, true, 49920}};
constexpr int block_of(int col, int slice) {
  return col < 8 ? col : col == 9 ? 11 : slice < 3 ? 8 : slice < 5 ? 9 : 10;
}

// Bounds of (N), rounded up, and the caps of a tight body.
constexpr u64 ENERGY = 2 * (S0 + S1 + SA + SB) + ST + 9984 + 33280 + 49920;
constexpr u64 BETA2 = 2266639123, SC2 = SA + SB + ST, H_BOUND = 394918081, ETA = 24682224;
constexpr u64 BETA_TIGHT2 = 45 * ENERGY, FIRST_CAP = 4389638, SECOND_CAP = 3424377, LOW_CAP = 16;

// The ring elements that the messages carry, in order.
constexpr int Y_ELEMS = 12, PSI1_ELEMS = 2, PSI2_ELEMS = 3;
constexpr int AT_U = 0, AT_H = AT_U + COLS * RANK, AT_NONCE1 = AT_H + BLOCKS;
constexpr int AT_Y = AT_NONCE1 + 1, AT_PSI1 = AT_Y + Y_ELEMS, AT_PSI2 = AT_PSI1 + PSI1_ELEMS;
constexpr int AT_V = AT_PSI2 + PSI2_ELEMS, AT_VP = AT_V + COLS, AT_NONCE4 = AT_VP + COLS;
constexpr int VALUES = AT_NONCE4 + 1, CELLS = 790, ELL = ROWS + CELLS;

enum Group { FIRST, SECOND, LOW, TOPS };  // the two groups of masked cells, low cells, top planes
struct Value {
  int message, planes, cell;  // message 0 to 3, number of planes, index of the first
  bool masked;
};
struct Cell {
  int value, plane;
  Group group;
  int row[2];  // its row in a parent, for each slot
  int col(int I) const { return group == FIRST ? col_first(I) : group == TOPS ? COL_MIXED : col_second(I); }
};
constexpr int COPY_ROW = PLANES;  // the copy is at rows (0, 8), ..., (0, 15) of column j_I

struct Layout {
  Value value[VALUES];
  Cell cell[CELLS];
  int message_end[4];  // cells of message i end here
  Layout() {
    int n = 0, free_first = 0, second = 0, tops = 0;
    auto taken = [](int row) {
      return (row / N2 < COLS && row % N2 < PLANES) || (row >= COPY_ROW && row < COPY_ROW + PLANES);
    };
    for (int v = 0; v < VALUES; v++) {
      bool h = v >= AT_H && v < AT_NONCE1, y = v >= AT_Y && v < AT_PSI1,
           nonce = v == AT_NONCE1 || v == AT_NONCE4;
      int message = v < AT_Y ? 0 : v < AT_PSI2 ? 1 : v < AT_V ? 2 : 3;
      value[v] = {message, h ? 5 : y ? 4 : nonce ? 1 : PLANES, n, !(h || y || nonce)};
      for (int i = 0; i < value[v].planes; i++, n++) {
        Cell& c = cell[n];
        c.value = v, c.plane = i;
        while (free_first < ROWS && taken(free_first)) free_first++;
        if (v >= AT_V && v < AT_VP) {
          c.group = FIRST, c.row[0] = c.row[1] = (v - AT_V) * N2 + i;
        } else if (value[v].masked && free_first < ROWS) {
          c.group = FIRST, c.row[0] = c.row[1] = free_first++;
        } else if ((h || y) && i == value[v].planes - 1) {
          c.group = TOPS, c.row[0] = 3 * N2 + tops, c.row[1] = c.row[0] + BLOCKS + Y_ELEMS, tops++;
        } else {
          c.group = value[v].masked ? SECOND : LOW, c.row[0] = c.row[1] = second++;
        }
      }
      message_end[message] = n;
    }
  }
  int message_begin(int i) const { return i ? message_end[i - 1] : 0; }
};
inline const Layout LAYOUT;

// Rows in the 25 slices of bits. The first 78 bit planes of each of the 8 digests fill three
// slices, so that a validator contracts A_2 once for all of them. The rest share the last slice.
struct Place {
  int col, row;
};
constexpr Place bit_slice(int s, int t) {
  return s < 10 ? Place{COL_MIXED, (5 + s) * N2 + t} : Place{COL_BITS, (s - 10) * N2 + t};
}
constexpr Place bit_place(int I, int i, int plane) {
  int d = 4 * I + i;
  return plane < 3 * N2 ? bit_slice(3 * d + plane / N2, plane % N2) : bit_slice(24, 2 * d + plane - 3 * N2);
}
// The slack bits of digit block f: five blocks share a row.
constexpr int slack_index(int f) { return f < 8 ? f : 8; }
constexpr Place slack_place(int I, int f) { return bit_slice(24, 16 + 2 * I + slack_index(f) / 5); }
constexpr int slack_offset(int f) { return SLACK * (slack_index(f) % 5); }
