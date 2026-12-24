/* Optional C versions of the inner functions of search.py, which runs without them.  Build with
   cc -O2 -shared -fPIC $(python3 -c "import sysconfig as s;print('-I'+s.get_paths()['include'])") fast.c -o fast.so */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <structmember.h>
typedef unsigned long long u64; typedef long long i64; typedef unsigned __int128 u128;
#define PP ((1ULL << 61) - 1)
typedef struct { PyObject_HEAD PyObject *v, *g, *m; u64 cv, cm; } VO;
static PyTypeObject VBase, *VT;
static PyObject *EMPTY, *NEEDS, *MERR, *pyleaves, *PM;
#define ISV(o) (Py_TYPE(o) == VT)
static inline u64 mul(u64 a, u64 b, u64 m) {
  u128 t = (u128)a * b;
  if (m == PP) { u64 r = (u64)(t & PP) + (u64)(t >> 61); r = (r & PP) + (r >> 61); return r >= PP ? r - PP : r; }
  return (u64)(t % m);
}
static inline u64 U(PyObject *o) { return PyLong_AsUnsignedLongLong(o); }
static int red(PyObject *b, VO *a, u64 *out) {          /* b mod m for any int b */
  int ov; i64 x = PyLong_AsLongLongAndOverflow(b, &ov);
  if (!ov) { if (x == -1 && PyErr_Occurred()) return -1; i64 r = x % (i64)a->cm; *out = r < 0 ? r + a->cm : r; return 0; }
  PyObject *r = PyNumber_Remainder(b, a->m); if (!r) return -1; *out = U(r); Py_DECREF(r); return 0;
}
static PyObject *mk(u64 v, PyObject *g, VO *like) {     /* steals g */
  if (!g) return NULL;
  VO *r = (VO *)VT->tp_alloc(VT, 0); if (!r) { Py_DECREF(g); return NULL; }
  r->v = NULL; r->g = g; r->m = Py_NewRef(like->m); r->cv = v; r->cm = like->cm; return (PyObject *)r;
}
static int put(PyObject *g, PyObject *k, u64 t) { PyObject *o = PyLong_FromUnsignedLongLong(t); if (!o) return -1; int r = PyDict_SetItem(g, k, o); Py_DECREF(o); return r; }
static int acc(PyObject *g, u64 b, PyObject *y, u64 m) {   /* g += b*y */
  Py_ssize_t p = 0; PyObject *k, *c;
  while (PyDict_Next(y, &p, &k, &c)) {
    u64 t = b == 1 ? U(c) : mul(U(c), b, m); PyObject *o = PyDict_GetItemWithError(g, k);
    if (o) { t += U(o); if (t >= m) t -= m; if (t ? put(g, k, t) : PyDict_DelItem(g, k)) return -1; }
    else if (t && (b == 1 ? PyDict_SetItem(g, k, c) : put(g, k, t))) return -1;
  }
  return 0;
}
static PyObject *lin(u64 a, PyObject *x, u64 b, PyObject *y, u64 m) {
  PyObject *g = a == 1 ? PyDict_Copy(x) : PyDict_New(); if (!g) return NULL;
  if ((a > 1 && acc(g, a, x, m)) || (b && y && acc(g, b, y, m))) { Py_DECREF(g); return NULL; }
  return g;
}
#define NZ(d) (PyDict_GET_SIZE(d) != 0)
static PyObject *addsub(PyObject *x, PyObject *y, int sub) {
  if (ISV(x) && ISV(y)) {
    VO *a = (VO *)x, *b = (VO *)y; u64 m = a->cm;
    if (m != b->cm) { PyErr_SetString(MERR, "two moduli"); return NULL; }
    if (m == 2) sub = 0;
    u64 bv = b->cv, v = m == 2 ? a->cv ^ bv : sub ? (a->cv + m - bv) % m : (a->cv + bv) % m;
    PyObject *g = !NZ(b->g) ? Py_NewRef(a->g) : (!sub && !NZ(a->g)) ? Py_NewRef(b->g) : lin(1, a->g, sub ? m - 1 : 1, b->g, m);
    return mk(v, g, a);
  }
  if (!ISV(x) || sub || !PyLong_Check(y)) Py_RETURN_NOTIMPLEMENTED;
  VO *a = (VO *)x; u64 b;
  if (a->cm == 2) { b = U(y); if (b == (u64)-1 && PyErr_Occurred()) return NULL; return mk(a->cv ^ b, Py_NewRef(a->g), a); }
  return red(y, a, &b) ? NULL : mk((a->cv + b) % a->cm, Py_NewRef(a->g), a);
}
static PyObject *v_add(PyObject *x, PyObject *y) { return addsub(x, y, 0); }
static PyObject *v_sub(PyObject *x, PyObject *y) { return addsub(x, y, 1); }
static PyObject *scale(VO *a, u64 b) {
  if (b == 0) return mk(0, Py_NewRef(EMPTY), a);
  if (b == 1) return Py_NewRef((PyObject *)a);
  return mk(mul(a->cv, b, a->cm), lin(b, a->g, 0, NULL, a->cm), a);
}
static PyObject *v_mul(PyObject *x, PyObject *y) {
  if (!ISV(x)) Py_RETURN_NOTIMPLEMENTED;
  VO *a = (VO *)x; u64 m = a->cm, c;
  if (m == 2) { PyErr_SetString(MERR, "no products of bit strings"); return NULL; }
  if (ISV(y)) {
    VO *b = (VO *)y;
    if (b->cm == 2) { PyErr_SetString(MERR, "no products of bit strings"); return NULL; }
    if (!NZ(b->g)) return scale(a, b->cv);
    if (!NZ(a->g)) return scale(b, a->cv);
    return mk(mul(a->cv, b->cv, m), lin(b->cv, a->g, a->cv, b->g, m), a);
  }
  if (!PyLong_Check(y)) Py_RETURN_NOTIMPLEMENTED;
  return red(y, a, &c) ? NULL : scale(a, c);
}
static PyObject *getv(VO *a, void *c) { if (!a->v) a->v = PyLong_FromUnsignedLongLong(a->cv); return Py_XNewRef(a->v); }
static PyObject *v_cmp(PyObject *x, PyObject *y, int op) {
  VO *a = (VO *)x;
  if (op == Py_EQ || op == Py_NE) {
    int e = 0;
    if (ISV(y)) e = a->cv == ((VO *)y)->cv;
    else if (PyLong_Check(y)) {
      if (a->cm == 2) { u64 t = U(y); if (PyErr_Occurred()) PyErr_Clear(); else e = t == a->cv; }
      else { u64 b; if (red(y, a, &b)) return NULL; e = b == a->cv; }
    }
    return PyBool_FromLong(op == Py_EQ ? e : !e);
  }
  Py_RETURN_NOTIMPLEMENTED;
}
static Py_hash_t v_hash(PyObject *x) { return (Py_hash_t)(((VO *)x)->cv % PP); }
static PyObject *v_new(PyTypeObject *t, PyObject *a, PyObject *k) {
  static char *kw[] = {"v", "g", "m", NULL}; PyObject *v, *g = EMPTY, *m = PM;
  if (!PyArg_ParseTupleAndKeywords(a, k, "O|O!O", kw, &v, &PyDict_Type, &g, &m)) return NULL;
  VO *r = (VO *)t->tp_alloc(t, 0); if (!r) return NULL;
  r->g = Py_NewRef(g); r->m = Py_NewRef(m); r->cm = U(m);
  if (r->cm == 2) r->cv = U(v); else if (!PyErr_Occurred()) red(v, r, &r->cv);
  if (PyErr_Occurred()) { Py_DECREF(r); return NULL; }
  return (PyObject *)r;
}
static void v_free(VO *a) { Py_XDECREF(a->v); Py_XDECREF(a->g); Py_XDECREF(a->m); Py_TYPE(a)->tp_free((PyObject *)a); }
static PyMemberDef v_mem[] = {{"g", T_OBJECT, offsetof(VO, g), READONLY}, {"m", T_OBJECT, offsetof(VO, m), READONLY}, {NULL}};
static PyGetSetDef v_gs[] = {{"v", (getter)getv, NULL}, {NULL}};
static PyNumberMethods v_num = {.nb_add = v_add, .nb_subtract = v_sub, .nb_multiply = v_mul};
static PyTypeObject VBase = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "fast.VBase", .tp_basicsize = sizeof(VO), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
  .tp_new = v_new, .tp_dealloc = (destructor)v_free, .tp_hash = v_hash, .tp_richcompare = v_cmp, .tp_as_number = &v_num, .tp_members = v_mem, .tp_getset = v_gs};

/* sorted sparse rows */
typedef struct { i64 k; u64 c; PyObject *o; } En;
typedef struct { En *e; int lo, n, cap; En buf[48]; } Row;
static void rinit(Row *r) { r->e = r->buf; r->lo = r->n = 0; r->cap = 48; }
static void rfree(Row *r) { if (r->e != r->buf) PyMem_Free(r->e); }
static int radd(Row *r, PyObject *o, u64 c, u64 m) {
  i64 k = PyLong_AsLongLong(o); int a = r->lo, b = r->n;
  while (a < b) { int h = (a + b) / 2; if (r->e[h].k < k) a = h + 1; else b = h; }
  if (a < r->n && r->e[a].k == k) { c += r->e[a].c; r->e[a].c = c >= m ? c - m : c; return 0; }
  if (r->n == r->cap) { En *e = PyMem_Malloc(2 * r->cap * sizeof(En)); if (!e) { PyErr_NoMemory(); return -1; } memcpy(e, r->e, r->n * sizeof(En)); rfree(r); r->e = e; r->cap *= 2; }
  memmove(r->e + a + 1, r->e + a, (r->n - a) * sizeof(En)); r->e[a] = (En){k, c, o}; r->n++; return 0;
}
static int elim(Row *r, PyObject *rows, u64 m) {        /* reduces r by rows; 1: r is zero, 0: the rest is in r, -1: error */
  for (;;) {
    while (r->lo < r->n && !r->e[r->lo].c) r->lo++;
    if (r->lo == r->n) return 1;
    PyObject *q = PyDict_GetItemWithError(rows, r->e[r->lo].o);
    if (!q) return PyErr_Occurred() ? -1 : 0;
    u64 a = m - r->e[r->lo].c; i64 p0 = r->e[r->lo].k; r->lo++;
    if (PyDict_GET_SIZE(q) == 1) continue;
    Py_ssize_t p = 0; PyObject *k, *c;
    while (PyDict_Next(q, &p, &k, &c)) if (PyLong_AsLongLong(k) != p0 && radd(r, k, mul(U(c), a, m), m)) return -1;
  }
}
static PyObject *f_reduce(PyObject *self, PyObject *const *a, Py_ssize_t n) {   /* rows, g, m */
  Row r; rinit(&r); u64 m = U(a[2]); Py_ssize_t p = 0; PyObject *k, *c, *out = NULL;
  while (PyDict_Next(a[1], &p, &k, &c)) if (radd(&r, k, U(c), m)) goto end;
  int z = elim(&r, a[0], m);
  if (z == 1) out = Py_NewRef(EMPTY);
  else if (z == 0 && r.lo == 0) out = Py_NewRef(a[1]);
  else if (z == 0 && (out = PyDict_New())) for (int i = r.lo; i < r.n; i++) if (r.e[i].c && put(out, r.e[i].o, r.e[i].c)) { Py_CLEAR(out); break; }
end: rfree(&r); return out;
}
static int knows(PyObject *rows, PyObject *reg, PyObject *y) {
  if (!ISV(y)) { PyErr_SetString(MERR, "not a value"); return -1; }
  if (Py_EnterRecursiveCall(" in knows")) return -1;
  VO *v = (VO *)y; Row r; rinit(&r); Py_ssize_t p = 0; PyObject *k, *c; int res = -1;
  while (PyDict_Next(v->g, &p, &k, &c)) {
    PyObject *nd = PyDict_GetItemWithError(NEEDS, k);
    if (nd && !PySet_Contains(reg, k)) {
      int t = 1;
      for (Py_ssize_t i = 0; t > 0 && i < PyTuple_GET_SIZE(nd); i++) t = knows(rows, reg, PyTuple_GET_ITEM(nd, i));
      if (t <= 0) { res = t; goto end; }
      continue;
    }
    if (radd(&r, k, U(c), v->cm)) goto end;
  }
  res = elim(&r, rows, v->cm);
end: Py_LeaveRecursiveCall(); rfree(&r); return res;
}
static PyObject *f_knows(PyObject *self, PyObject *const *a, Py_ssize_t n) { int t = knows(a[0], a[1], a[2]); return t < 0 ? NULL : PyBool_FromLong(t); }

static PyObject *f_comb(PyObject *self, PyObject *const *a, Py_ssize_t n) {     /* pairs, w: the sum of w[i]*pairs[i] */
  Py_ssize_t p = 0; PyObject *k, *y, *g = NULL; VO *f = NULL; u64 v = 0;
  while (PyDict_Next(a[0], &p, &k, &y)) { if (!ISV(y) || ((VO *)y)->cm == 2) { f = NULL; break; } f = (VO *)y; }
  if (!f) { PyErr_SetString(MERR, "not field values"); return NULL; }
  if (!(g = PyDict_New())) return NULL;
  for (p = 0; PyDict_Next(a[0], &p, &k, &y);) {
    PyObject *w = PyDict_GetItemWithError(a[1], k); if (!w) { Py_DECREF(g); if (!PyErr_Occurred()) PyErr_SetObject(PyExc_KeyError, k); return NULL; }
    u64 c = U(w); if (!c) continue;
    v = (v + mul(((VO *)y)->cv, c, f->cm)) % f->cm;
    if (acc(g, c, ((VO *)y)->g, f->cm)) { Py_DECREF(g); return NULL; }
  }
  return mk(v, g, f);
}
static PyObject *clone_(PyObject *x) {
  PyTypeObject *t = Py_TYPE(x);
  if (t == &PyDict_Type) {
    PyObject *r = PyDict_Copy(x), *k, *v; Py_ssize_t p = 0; if (!r) return NULL;
    while (PyDict_Next(x, &p, &k, &v)) {
      PyTypeObject *u = Py_TYPE(v); if (u != &PyDict_Type && u != &PyTuple_Type) continue;
      PyObject *c = clone_(v); if (!c || (c != v && PyDict_SetItem(r, k, c))) { Py_XDECREF(c); Py_DECREF(r); return NULL; } Py_DECREF(c);
    }
    return r;
  }
  if (t == &PyTuple_Type) {
    Py_ssize_t n = PyTuple_GET_SIZE(x); PyObject *r = NULL;
    for (Py_ssize_t i = 0; i < n; i++) {
      PyObject *v = PyTuple_GET_ITEM(x, i), *c = clone_(v); if (!c) { Py_XDECREF(r); return NULL; }
      if (c != v && !r) { if (!(r = PyTuple_New(n))) { Py_DECREF(c); return NULL; } for (Py_ssize_t j = 0; j < i; j++) PyTuple_SET_ITEM(r, j, Py_NewRef(PyTuple_GET_ITEM(x, j))); }
      if (r) PyTuple_SET_ITEM(r, i, c); else Py_DECREF(c);
    }
    return r ? r : Py_NewRef(x);
  }
  return Py_NewRef(x);
}
static PyObject *f_clone(PyObject *self, PyObject *x) { return clone_(x); }
static inline u64 mix(u64 x) { x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL; x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31); }
static int hz(PyObject *x, u64 *out) {
  PyTypeObject *t = Py_TYPE(x); u64 h, a, b;
  if (t == VT) h = mix(((VO *)x)->cv);
  else if (t == &PyUnicode_Type) h = mix((u64)PyObject_Hash(x) ^ 0x5151515151515151ULL);
  else if (t == &PyLong_Type || t == &PyBool_Type) {
    int ov; i64 i = PyLong_AsLongLongAndOverflow(x, &ov); h = ov ? mix(mix((u64)PyObject_Hash(x)) + 3) : mix((u64)i);
  } else if (t == &PyTuple_Type || t == &PyList_Type) {
    Py_ssize_t n = PySequence_Fast_GET_SIZE(x); PyObject **e = PySequence_Fast_ITEMS(x); h = mix(n + 0x7000000000000001ULL);
    for (Py_ssize_t i = 0; i < n; i++) { if (hz(e[i], &a)) return -1; h = mix(h ^ a) + i; }
  } else if (t == &PyDict_Type) {
    Py_ssize_t p = 0; PyObject *k, *v; h = 0;
    while (PyDict_Next(x, &p, &k, &v)) { if (hz(k, &a) || hz(v, &b)) return -1; h += mix(mix(a) ^ b); }
    h = mix(h ^ 0x6464646464646464ULL);
  } else if (t == &PyFrozenSet_Type) {
    PyObject *it = PyObject_GetIter(x), *k; if (!it) return -1; h = 0;
    while ((k = PyIter_Next(it))) { int e = hz(k, &a); Py_DECREF(k); if (e) { Py_DECREF(it); return -1; } h += mix(a); }
    Py_DECREF(it); h = mix(h ^ 0x7373737373737373ULL);
  } else { Py_hash_t q = PyObject_Hash(x); if (q == -1) return -1; h = mix((u64)q ^ 0x6f6f6f6f6f6f6f6fULL); }
  *out = h; return 0;
}
static PyObject *f_hz(PyObject *self, PyObject *x) { u64 h; return hz(x, &h) ? NULL : PyLong_FromUnsignedLongLong(h >> 3); }
static int leaves(PyObject *x, PyObject *out) {
  PyTypeObject *t = Py_TYPE(x);
  if (t == VT) return PyList_Append(out, x);
  if (t == &PyUnicode_Type || t == &PyLong_Type || x == Py_None || t == &PyBool_Type) return 0;
  if (t == &PyTuple_Type || t == &PyList_Type) {
    for (Py_ssize_t i = 0; i < PySequence_Fast_GET_SIZE(x); i++) if (leaves(PySequence_Fast_ITEMS(x)[i], out)) return -1;
    return 0;
  }
  PyObject *r = PyObject_CallFunctionObjArgs(pyleaves, x, out, NULL); if (!r) return -1; Py_DECREF(r); return 0;
}
static PyObject *f_leaves(PyObject *self, PyObject *const *a, Py_ssize_t n) {
  PyObject *out = n > 1 && a[1] != Py_None ? Py_NewRef(a[1]) : PyList_New(0);
  if (!out || leaves(a[0], out)) { Py_XDECREF(out); return NULL; }
  return out;
}
static PyObject *f_init(PyObject *self, PyObject *a) {
  if (!PyArg_ParseTuple(a, "OOOOOO", &VT, &EMPTY, &NEEDS, &MERR, &pyleaves, &PM)) return NULL;
  Py_INCREF(a); Py_RETURN_NONE;
}
static PyMethodDef M[] = {{"init", f_init, METH_VARARGS}, {"reduce", (PyCFunction)f_reduce, METH_FASTCALL},
  {"knows", (PyCFunction)f_knows, METH_FASTCALL}, {"comb", (PyCFunction)f_comb, METH_FASTCALL}, {"clone", f_clone, METH_O}, {"hz", f_hz, METH_O},
  {"leaves", (PyCFunction)f_leaves, METH_FASTCALL}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "fast", NULL, -1, M};
PyMODINIT_FUNC PyInit_fast(void) {
  if (PyType_Ready(&VBase)) return NULL;
  PyObject *m = PyModule_Create(&D); if (!m) return NULL;
  PyModule_AddObjectRef(m, "VBase", (PyObject *)&VBase); return m;
}
