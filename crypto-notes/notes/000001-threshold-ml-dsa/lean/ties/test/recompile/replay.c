/* replay.c: the C forms of the functions of Replay/Prim.lean that are not inline. */
#include "replay.h"
lean_object* wr_stop(b_lean_obj_arg msg) { fprintf(stderr, "stopped: %s\n", lean_string_cstr(msg)); abort(); }
uint8_t wr_never(lean_obj_arg u) { fprintf(stderr, "stopped: a case that the fast forms leave out\n"); abort(); }
lean_object* wr_fresh(lean_object** from, size_t n, size_t room) {
  lean_object* a = lean_alloc_array(n, room); lean_object** p = lean_array_cptr(a);
  for (size_t i = 0; i < n; i++) { lean_inc(from[i]); p[i] = from[i]; }
  return a;
}
lean_object* wr_own_slow(size_t n, lean_obj_arg l, size_t room) {
  if (wr_whole(l) && lean_is_exclusive(l)) {
    if (room <= lean_array_capacity(l)) return l;
    lean_object* a = lean_alloc_array(n, room);
    memcpy(lean_array_cptr(a), lean_array_cptr(l), n * sizeof(void*));
    lean_to_array(l)->m_size = 0; lean_dec_ref(l); return a;
  }
  lean_object* a = wr_fresh(wr_at(l), n, room); lean_dec_ref(l); return a;
}
lean_object* wr_to_list(b_lean_obj_arg n, b_lean_obj_arg l) {
  lean_object** p = wr_at(l); lean_object* r = lean_box(0);
  for (size_t i = lean_unbox(n); i-- > 0;) {
    lean_object* c = lean_alloc_ctor(1, 2, 0); lean_inc(p[i]); lean_ctor_set(c, 0, p[i]); lean_ctor_set(c, 1, r); r = c;
  }
  return r;
}
lean_object* wr_from_list(b_lean_obj_arg l) {
  size_t n = 0;
  for (lean_object* p = l; !lean_is_scalar(p); p = lean_ctor_get(p, 1)) n++;
  lean_object* a = lean_alloc_array(n, n); lean_object** q = lean_array_cptr(a);
  for (lean_object* p = l; !lean_is_scalar(p); p = lean_ctor_get(p, 1)) { lean_object* x = lean_ctor_get(p, 0); lean_inc(x); *q++ = x; }
  return a;
}
lean_object* wr_append(b_lean_obj_arg n, b_lean_obj_arg m, lean_obj_arg l, b_lean_obj_arg r) {
  size_t a = lean_unbox(n), b = lean_unbox(m);
  if (!(wr_whole(l) && lean_is_exclusive(l) && a + b <= lean_array_capacity(l))) l = wr_own_slow(a, l, a ? 2 * (a + b) : b);
  lean_object** p = lean_array_cptr(l) + a; lean_object** q = wr_at(r);
  for (size_t i = 0; i < b; i++) { lean_inc(q[i]); p[i] = q[i]; }
  lean_to_array(l)->m_size = a + b; return l;
}
lean_object* wr_copy(b_lean_obj_arg n, b_lean_obj_arg l, b_lean_obj_arg a, b_lean_obj_arg k) {
  return wr_fresh(wr_at(l) + lean_unbox(a), lean_unbox(k), lean_unbox(k));
}
lean_object* wr_window(b_lean_obj_arg n, b_lean_obj_arg l, b_lean_obj_arg a, b_lean_obj_arg k) {
  if (n == k) { lean_inc_ref(l); return l; }
  if (lean_unbox(k) <= 8) return wr_copy(n, l, a, k);
  lean_object* base = wr_whole(l) ? l : lean_ctor_get(l, 0);
  size_t off = (wr_whole(l) ? 0 : lean_unbox(lean_ctor_get(l, 1))) + lean_unbox(a);
  lean_object* w = lean_alloc_ctor(0, 2, 0); lean_inc_ref(base); lean_ctor_set(w, 0, base); lean_ctor_set(w, 1, lean_box(off)); return w;
}
lean_object* wr_shrink(b_lean_obj_arg n, lean_obj_arg l, b_lean_obj_arg k) {
  size_t a = lean_unbox(n), b = lean_unbox(k);
  if (!(wr_whole(l) && lean_is_exclusive(l))) { lean_object* r = wr_fresh(wr_at(l), b, b); lean_dec_ref(l); return r; }
  for (size_t i = b; i < a; i++) lean_dec(lean_array_cptr(l)[i]);
  lean_to_array(l)->m_size = b; return l;
}
lean_object* wr_blit(b_lean_obj_arg n, b_lean_obj_arg k, lean_obj_arg l, b_lean_obj_arg a, b_lean_obj_arg r) {
  if (n == k && wr_whole(r)) { lean_inc_ref(r); lean_dec_ref(l); return r; }
  l = wr_own(n, l);
  lean_object** p = lean_array_cptr(l) + lean_unbox(a); lean_object** q = wr_at(r);
  for (size_t i = 0, m = lean_unbox(k); i < m; i++) { lean_inc(q[i]); lean_dec(p[i]); p[i] = q[i]; }
  return l;
}
/* The one value that a closure holds, if it is a closure of the same function as the probe. */
lean_object* wr_captured(b_lean_obj_arg f, b_lean_obj_arg probe) {
  if (lean_is_scalar(f) || lean_ptr_tag(f) != LeanClosure || lean_closure_fun(f) != lean_closure_fun(probe) || lean_closure_num_fixed(f) != 1) return lean_box(0);
  lean_object* x = lean_closure_get(f, 0); lean_inc(x);
  lean_object* r = lean_alloc_ctor(1, 1, 0); lean_ctor_set(r, 0, x); return r;
}
/* If REPLAY_POINTS names a file, each distinct point is written there once: the kind, and the key, the label and the input,
   each after its length in four bytes. Points are kept whole, so that two points count as one only if all bytes agree. */
#include <pthread.h>
int wr_noting;
static FILE* wr_points;
static pthread_mutex_t wr_lock = PTHREAD_MUTEX_INITIALIZER;
typedef struct wr_seen { struct wr_seen* next; size_t n; unsigned char b[]; } wr_seen;
static wr_seen* wr_table[1 << 20];
static unsigned wr_noted;
static void wr_note_end(void) {
  unsigned char e[5] = {9, wr_noted, wr_noted >> 8, wr_noted >> 16, wr_noted >> 24};
  if (fwrite(e, 1, 5, wr_points) != 5 || fflush(wr_points)) abort();
}
__attribute__((constructor)) static void wr_note_start(void) {
  const char* p = getenv("REPLAY_POINTS");
  if (p && *p) { wr_points = fopen(p, "wb"); if (!wr_points) abort(); wr_noting = 1; atexit(wr_note_end); }
}
static size_t wr_count(b_lean_obj_arg l) { size_t n = 0; for (; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) n++; return n; }
static unsigned char* wr_part(unsigned char* q, b_lean_obj_arg l, size_t n) {
  for (int i = 0; i < 4; i++) *q++ = n >> (8 * i);
  for (; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) *q++ = lean_unbox(lean_ctor_get(l, 0));
  return q;
}
void wr_note_slow(uint8_t kind, b_lean_obj_arg key, b_lean_obj_arg label, b_lean_obj_arg y) {
  size_t a = wr_count(key), b = wr_count(label), c = wr_count(y), n = 13 + a + b + c;
  wr_seen* s = malloc(sizeof(wr_seen) + n); if (!s || c >> 32) abort();
  s->n = n; s->b[0] = kind; wr_part(wr_part(wr_part(s->b + 1, key, a), label, b), y, c);
  uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < n; i++) h = (h ^ s->b[i]) * 1099511628211ULL;
  wr_seen** at = &wr_table[(h ^ h >> 32) & ((1 << 20) - 1)];
  pthread_mutex_lock(&wr_lock);
  for (wr_seen* p = *at; p; p = p->next)
    if (p->n == n && !memcmp(p->b, s->b, n)) { pthread_mutex_unlock(&wr_lock); free(s); return; }
  s->next = *at; *at = s; wr_noted++;
  if (fwrite(s->b, 1, n, wr_points) != n || fflush(wr_points)) abort();
  pthread_mutex_unlock(&wr_lock);
}
lean_object* wr_replicate(b_lean_obj_arg n, lean_obj_arg x) { return lean_mk_array(n, x); }
