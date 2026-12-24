/* replay.h: the C forms of the functions of Replay/Prim.lean. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define WR static inline __attribute__((always_inline))
lean_object* wr_stop(b_lean_obj_arg msg);
uint8_t wr_never(lean_obj_arg u);
/* A large number of Lean's runtime: a header and a number of GMP, whose limbs lie here in the same cell. GMP frees no
   limbs of a number whose count of allocated limbs is 0. */
typedef struct { lean_object h; int alloc; int size; uint64_t* d; uint64_t limb[2]; } wr_big;
WR lean_object* wr_big2(int size, uint64_t l, uint64_t h) {
  wr_big* o = (wr_big*)lean_alloc_small_object(sizeof(wr_big));
  lean_set_st_header((lean_object*)o, LeanMPZ, 0);
  o->alloc = 0; o->size = size; o->d = o->limb; o->limb[0] = l; o->limb[1] = h; return (lean_object*)o;
}
WR lean_object* wr_up(uint64_t x) { return LEAN_LIKELY(x <= LEAN_MAX_SMALL_NAT) ? lean_box(x) : wr_big2(1, x, 0); }
WR lean_object* wr_up2(uint64_t h, uint64_t l) { return h == 0 ? wr_up(l) : wr_big2(2, l, h); }
WR uint64_t wr_lo(b_lean_obj_arg n) { return LEAN_LIKELY(lean_is_scalar(n)) ? lean_unbox(n) : ((wr_big*)n)->d[0]; }
WR uint64_t wr_hi(b_lean_obj_arg n) { return lean_is_scalar(n) || ((wr_big*)n)->size < 2 ? 0 : ((wr_big*)n)->d[1]; }
WR uint64_t wr_mulhi(uint64_t a, uint64_t b) { return (uint64_t)(((unsigned __int128)a * b) >> 64); }
/* A list of length n is an array of size n, or a window: a cell with an array and the place at which the list starts. */
WR int wr_whole(b_lean_obj_arg l) { return lean_ptr_tag(l) == LeanArray; }
WR lean_object** wr_at(b_lean_obj_arg l) {
  return LEAN_LIKELY(wr_whole(l)) ? lean_array_cptr(l) : lean_array_cptr(lean_ctor_get(l, 0)) + lean_unbox(lean_ctor_get(l, 1));
}
lean_object* wr_fresh(lean_object** from, size_t n, size_t room);
lean_object* wr_own_slow(size_t n, lean_obj_arg l, size_t room);
WR lean_object* wr_own(b_lean_obj_arg n, lean_obj_arg l) {
  return LEAN_LIKELY(wr_whole(l) && lean_is_exclusive(l)) ? l : wr_own_slow(lean_unbox(n), l, lean_unbox(n));
}
WR lean_object* wr_get(b_lean_obj_arg n, b_lean_obj_arg l, uint64_t i) { lean_object* x = wr_at(l)[i]; lean_inc(x); return x; }
WR lean_object* wr_set(b_lean_obj_arg n, lean_obj_arg l, uint64_t i, lean_obj_arg x) {
  return lean_array_uset(wr_own(n, l), i, x);
}
WR lean_object* wr_lend(b_lean_obj_arg n, lean_obj_arg l, uint64_t i) {
  lean_object* r = lean_alloc_ctor(0, 2, 0); lean_object** p = wr_at(l) + i; lean_object* x = *p;
  if (wr_whole(l) && lean_is_exclusive(l)) *p = lean_box(0); else lean_inc(x);
  lean_ctor_set(r, 0, x); lean_ctor_set(r, 1, l); return r;
}
WR lean_object* wr_push(b_lean_obj_arg n, lean_obj_arg l, lean_obj_arg x) {
  size_t k = lean_unbox(n);
  if (!LEAN_LIKELY(wr_whole(l) && lean_is_exclusive(l) && k < lean_array_capacity(l))) l = wr_own_slow(k, l, 2 * k + 4);
  lean_array_cptr(l)[k] = x; lean_to_array(l)->m_size = k + 1; return l;
}
WR lean_object* wr_settle(b_lean_obj_arg n, lean_obj_arg l) { return wr_whole(l) ? l : wr_own_slow(lean_unbox(n), l, lean_unbox(n)); }
lean_object* wr_to_list(b_lean_obj_arg n, b_lean_obj_arg l);
lean_object* wr_from_list(b_lean_obj_arg l);
lean_object* wr_append(b_lean_obj_arg n, b_lean_obj_arg m, lean_obj_arg l, b_lean_obj_arg r);
lean_object* wr_window(b_lean_obj_arg n, b_lean_obj_arg l, b_lean_obj_arg a, b_lean_obj_arg k);
lean_object* wr_copy(b_lean_obj_arg n, b_lean_obj_arg l, b_lean_obj_arg a, b_lean_obj_arg k);
lean_object* wr_shrink(b_lean_obj_arg n, lean_obj_arg l, b_lean_obj_arg k);
lean_object* wr_blit(b_lean_obj_arg n, b_lean_obj_arg k, lean_obj_arg l, b_lean_obj_arg a, b_lean_obj_arg r);
lean_object* wr_captured(b_lean_obj_arg f, b_lean_obj_arg probe);
extern int wr_noting;
void wr_note_slow(uint8_t kind, b_lean_obj_arg key, b_lean_obj_arg label, b_lean_obj_arg y);
WR lean_object* wr_note(uint8_t kind, b_lean_obj_arg key, b_lean_obj_arg label, lean_obj_arg y) {
  if (wr_noting) wr_note_slow(kind, key, label, y);
  return y;
}
lean_object* wr_replicate(b_lean_obj_arg n, lean_obj_arg x);
