/* ECDH of the C implementation under FASTP_MUL_SEVEN (six-bit windows over one table), with the table of 32 odd
 * multiples made by a list of lists.h. It goes before curve.c, which then takes these two functions for its own. */
#include "comb.h"
#include "lists.h"
enum { LISTS = sizeof lists / sizeof *lists };
static int list = -1; /* the list that fastp_init_with writes; -1: the table of the code */
static int broken;    /* the control: the first difference of the list changes its sign */

/* The point goes over the factor λ of the random scale, on the curve with a = −3λ⁴, and the table over F = Z·λ. */
static int listed_tables(program *p) {
  if (list < 0) return fastp_window_tables(p);
  frame f = {p, POINTS};
  vec room = take(&f, lists[list].room), factor = take(&f, 1), Z = elem(room, 64), a = elem(room, 67);
  fastp_factor(f);
  fastp_set(f, factor, T2);
  fastp_set(f, elem(room, 65), T0);
  fastp_set(f, elem(room, 66), T1);
  mul(f, slice(room, 65, 67), slice(room, 65, 67), scale);
  sqr(f, Z, elem(scale, 0));
  add(f, a, Z, Z);
  add(f, a, a, Z);
  sub(f, a, zero, a);
  int first = 0;
  while (lists[list].steps[first][0] != SUB) first++;
  for (int i = 0; i < lists[list].length; i++) {
    const uint16_t *s = lists[list].steps[i];
    int turned = broken && i == first, x = s[2 + turned], y = s[3 - turned];
    fastp_linear(f, s[0], elem(room, s[1]), x == NOUGHT ? zero : elem(room, x), y == NOUGHT ? zero : elem(room, y));
  }
  mul(f, elem(scale, 1), Z, factor);
  sqr(f, elem(scale, 0), elem(scale, 1));
  mul(f, elem(scale, 1), elem(scale, 1), elem(scale, 0));
  return -room.at; /* the sign tells write that the entries stand in order */
}

static void listed_write(const curve *c, uint64_t *memory, uint64_t *tables) {
  int made = -(int)c->windows_made;
  if (made < 0) fastp_write_windows(c, memory, tables);
  for (int k = 0; k < 32 && made > 0; k++) {
    int i = from_ends(k, 32);
    field_of(c)->table(memory, (vec){made + i, 1}, (vec){made + 32 + i, 1}, tables, i, 32, 1);
  }
}
#define fastp_window_tables listed_tables
#define fastp_write_windows listed_write
